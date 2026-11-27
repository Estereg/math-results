"""Mutation tests of the referee's checker (checker.py): corrupted certificates
must be rejected.  usage: python3 mutation_test.py [n_per_kind] [seed]"""
import json, os, random, sys, copy, tempfile
import checker as C

def accepted(data, tmp):
    json.dump(data, open(tmp, 'w'))
    stats = dict(goal=0, go=0, cases=0, contradictory=0, moves=0, unused_children=0)
    try:
        C.check_file(tmp, stats)
        return True
    except (SystemExit, AssertionError):
        return False

def main():
    per = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
    files = [f for f in sorted(os.listdir('certs_json')) if os.path.getsize(os.path.join('certs_json', f)) < 700000]
    tmp = os.path.join(tempfile.mkdtemp(), 'mut.json')
    res = {}
    def record(kind, acc):
        a, r = res.get(kind, (0, 0)); res[kind] = (a + acc, r + (not acc))
    kinds = ['delete_child', 'delete_chain_step', 'swap_c_c2', 'spurious_edge_in_child', 'delete_edge_in_goal', 'perturb_Xp_in_goal', 'perturb_Y']
    for kind in kinds:
        done = 0; tries = 0
        while done < per and tries < 50 * per:
            tries += 1
            data = json.load(open(os.path.join('certs_json', rng.choice(files))))
            nodes = data['nodes']
            gos = [i for i, nd in enumerate(nodes) if nd['t'] == 'go']
            goals = [i for i, nd in enumerate(nodes) if nd['t'] == 'goal']
            if kind == 'delete_child':
                if not gos: continue
                nd = nodes[rng.choice(gos)]
                nd['ch'].pop(rng.randrange(len(nd['ch'])))
            elif kind == 'delete_chain_step':
                cand = [(i, key) for i in goals for key in ('cx', 'cxp') if len(nodes[i][key]) >= 3]
                if not cand: continue
                i, key = rng.choice(cand)
                nodes[i][key].pop(rng.randrange(1, len(nodes[i][key]) - 1))
            elif kind == 'swap_c_c2':
                cand = [i for i in gos if isinstance(nodes[i]['c'], int) and isinstance(nodes[i]['c2'], int) and nodes[i]['c'] != nodes[i]['c2']]
                if not cand: continue
                nd = nodes[rng.choice(cand)]
                nd['c'], nd['c2'] = nd['c2'], nd['c']
            elif kind == 'spurious_edge_in_child':
                if not gos: continue
                nd = nodes[rng.choice(gos)]
                j = rng.choice(nd['ch'])[1]
                w = C.load_world(nodes[j]['w'])
                pts = [t for t in range(len(w.kinds)) if w.kinds[t] == 'v']
                free = [(a, b) for a in pts for b in pts if a < b and (a, b) not in w.K and (a, b) not in w.NE]
                if not free: continue
                # only the world as seen from the parent is altered (a copy), so the mutation is
                # "the parent's case analysis is claimed to produce an edge it does not produce"
                new = copy.deepcopy(nodes[j]); new['w']['E'].append(list(rng.choice(free)))
                nodes.append(new)   # appended after the parent -> must be rejected as not well-founded too
                # so instead: mutate in place (the child's own proof may then still be valid)
                nodes.pop()
                nodes[j]['w']['E'].append(list(new['w']['E'][-1]))
            elif kind == 'delete_edge_in_goal':
                i = rng.choice(goals)
                w = C.load_world(nodes[i]['w'])
                cons = C.known_edges(w.kinds, w.X, w.Xp, [])
                removable = [e for e in nodes[i]['w']['E'] if tuple(e) not in cons]
                if not removable or len(nodes[i]['cx']) + len(nodes[i]['cxp']) < 4: continue
                nodes[i]['w']['E'].remove(rng.choice(removable))
            elif kind == 'perturb_Xp_in_goal':
                i = rng.choice(goals)
                xp = nodes[i]['w']['Xp']
                a, b = rng.sample(range(len(xp)), 2)
                xp[a], xp[b] = xp[b], xp[a]
            elif kind == 'perturb_Y':
                if not gos: continue
                nd = nodes[rng.choice(gos)]
                a, b = rng.sample(range(len(nd['Y'])), 2)
                nd['Y'][a], nd['Y'][b] = nd['Y'][b], nd['Y'][a]
            record(kind, accepted(data, tmp))
            done += 1
    for kind in kinds:
        a, r = res.get(kind, (0, 0))
        print('%-24s rejected %d / %d   (accepted %d)' % (kind, r, a + r, a))

if __name__ == '__main__':
    main()
