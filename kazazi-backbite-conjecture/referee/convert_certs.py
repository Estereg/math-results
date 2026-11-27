"""Convert the author's certificate pickles (untrusted) to plain JSON.
Run ONLY as:  python3 -I convert_certs.py SRC_DIR DST_DIR   (under ulimit).
Uses a restricted Unpickler: no global may be loaded except a few builtin
container types, so no code from the pickle (or from the author) is executed."""
import sys, os, gzip, json, pickle, io

class Restricted(pickle.Unpickler):
    def find_class(self, module, name):
        if module == 'builtins' and name in ('set', 'frozenset', 'tuple', 'list', 'dict'):
            return getattr(__import__('builtins'), name)
        raise pickle.UnpicklingError('forbidden global %s.%s' % (module, name))

def conv_world(w):
    kinds, Xp, E, NE = w
    assert all(k in ('v', 's') for k in kinds)
    return {'kinds': ''.join(kinds), 'Xp': [[int(i), int(d)] for i, d in Xp],
            'E': sorted([int(a), int(b)] for a, b in E), 'NE': sorted([int(a), int(b)] for a, b in NE)}

def conv_path(p):
    return [[int(i), int(d)] for i, d in p]

def conv_c(c):
    return c if isinstance(c, str) else int(c)

def main(src, dst):
    for fn in sorted(os.listdir(src)):
        if not fn.endswith('.pkl.gz'):
            continue
        data = gzip.open(os.path.join(src, fn), 'rb').read()
        cls, store = Restricted(io.BytesIO(data)).load()
        nodes = []; ids = {}
        def walk(t):
            # iterative post-order to respect DAG sharing
            stack = [(t, False)]
            while stack:
                node, done = stack.pop()
                if id(node) in ids:
                    continue
                if node[0] == 'goal':
                    ids[id(node)] = len(nodes)
                    nodes.append({'t': 'goal', 'w': conv_world(node[1]),
                                  'cx': [conv_path(p) for p in node[2]], 'cxp': [conv_path(p) for p in node[3]]})
                elif done:
                    ids[id(node)] = len(nodes)
                    nodes.append({'t': 'go', 'w': conv_world(node[1]), 'Y': conv_path(node[2]),
                                  'c': conv_c(node[3]), 'c2': conv_c(node[4]),
                                  'ch': [[str(d), ids[id(sub)]] for d, sub in node[5]]})
                else:
                    assert node[0] == 'go'
                    stack.append((node, True))
                    for d, sub in node[5]:
                        if id(sub) not in ids:
                            stack.append((sub, False))
            return ids[id(t)]
        variants = []
        for st, t in store.items():
            variants.append(['.'.join(st), walk(t)])
        out = {'cls': [int(x) for x in cls], 'variants': variants, 'nodes': nodes}
        json.dump(out, open(os.path.join(dst, fn.replace('.pkl.gz', '.json')), 'w'))
        print(fn, 'cls', out['cls'], 'variants', len(variants), 'nodes', len(nodes))

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
