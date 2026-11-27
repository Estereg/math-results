# mutation test of verify.py: for stored certificates, (a) drop each child of each (GO) node, (b) delete one step of a chain,
# (c) remove one known edge from a goal world, (d) swap c and c'.  Count how many mutations are rejected.
import pickle, gzip, glob, random
from verify import verify, Bad
rng = random.Random(3)
res = {'drop-child': [0, 0], 'skip-step': [0, 0], 'remove-edge': [0, 0], 'swap-cc': [0, 0]}
uncaught = []
def nodes(t, acc, seen):
    if id(t) in seen: return
    seen.add(id(t)); acc.append(t)
    if t[0] == 'go':
        for _, ch in t[5]: nodes(ch, acc, seen)
def replace(t, old, new):
    if t is old: return new
    if t[0] == 'goal': return t
    return ('go', t[1], t[2], t[3], t[4], [(d, replace(ch, old, new)) for d, ch in t[5]])
def ok(t):
    try:
        verify(t, set(), {'certificates': 0, 'go': 0, 'goal': 0, 'cases': 0, 'contradictory': 0, 'steps': 0}); return True
    except Bad: return False
for fn in sorted(glob.glob('certs/class_*.pkl.gz'))[:12]:
    cls, store = pickle.load(gzip.open(fn, 'rb'))
    for st, t in list(store.items())[:6]:
        acc = []; nodes(t, acc, set())
        gos = [x for x in acc if x[0] == 'go']; goals = [x for x in acc if x[0] == 'goal']
        for x in gos[:3]:
            for i in range(len(x[5])):
                mut = ('go', x[1], x[2], x[3], x[4], x[5][:i] + x[5][i + 1:])
                r = ok(replace(t, x, mut)); res['drop-child'][0] += 1; res['drop-child'][1] += (not r)
                if r: uncaught.append(x[5][i][0])
            if x[3] != x[4] and x[3] != 'A' and x[4] != 'B':
                mut = ('go', x[1], x[2], x[4], x[3], x[5])
                r = ok(replace(t, x, mut)); res['swap-cc'][0] += 1; res['swap-cc'][1] += (not r)
        for x in rng.sample(goals, min(4, len(goals))):
            if len(x[2]) >= 3:
                mut = ('goal', x[1], [x[2][0]] + list(x[2][2:]), x[3])
                r = ok(replace(t, x, mut)); res['skip-step'][0] += 1; res['skip-step'][1] += (not r)
            kinds, Xp, E, NE = x[1]
            if len(x[2]) + len(x[3]) > 2 and E:
                for e in list(E)[:6]:
                    mut = ('goal', (kinds, Xp, frozenset(set(E) - {e}), NE), x[2], x[3])
                    r = ok(mut); res['remove-edge'][0] += 1; res['remove-edge'][1] += (not r)
for k, (a, b) in res.items(): print('%s: %d mutations, %d rejected' % (k, a, b))
import collections
print('uncaught dropped cases by description:', collections.Counter(' '.join(d.split()[-3:]) for d in uncaught).most_common(12))
