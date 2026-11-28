"""ORE-MODE variant of the first referee's checker (referee/checker.py), made by the second
referee (review2/).  The only change is in my_children(): Lemma 1 is replaced by Lemma 1'
(Ore's condition: d(x)+d(y) >= n for distinct NON-ADJACENT x, y), i.e. a split on (Y, c, c')
is accepted only if c != c' and c ~ c' is not already known; it has the extra case "c ~ c'",
and in all other cases the non-edge c !~ c' is recorded.  Everything else is unchanged, so
this checks the certificates of certs_ore/ (PROOF.md section 9.2) with code that shares
nothing with the author's verify.py.

Original docstring follows.
Referee's clean-room checker for the derivation calculus of REPORT section 6.

Written from the text of REPORT.md section 6 only (the author's verify.py was
not read).  Input: the JSON conversion of the author's certificates
(convert_certs.py).  Nothing in a certificate is trusted: a certificate is
only used as a *hint* (which arrangement Y / vertices c, c' to split on, which
chain of arrangements to follow).

Semantics of a world  w = (kinds, Xp, E, NE):
  items 0..r-1, kinds[i] in {'v' (one named vertex), 's' (non-empty run)};
  X  = (0,1,..,r-1) with every segment in direction +1;
  X' = Xp, a sequence of (item, dir);
  a MODEL is a graph F with delta(F) >= |V(F)|/2 and an assignment
  item -> non-empty vertex sequence (length 1 for 'v') such that X and X' are
  Hamiltonian paths of F, every pair in E is an edge, every pair in NE is a
  non-edge.   CLAIM(w): in every model X and X' are in the same component of
  R(F).

What the checker establishes for every node of a certificate:
  goal node : CLAIM(w) holds, because both chains consist of moves that are
              valid in every model (backbite with a known edge / rotation with
              a known closing edge) and end in the same arrangement.
  go node   : every model of w is a model of a world that is *subsumed* by one
              of the listed children (same item structure, child's E, NE
              contained in what is known), by Lemma 1 applied to (Y, c, c');
              so CLAIM(children) => CLAIM(w).
"""
import json, sys, os

class OreViolation(Exception):
    pass


# ------------------------------------------------------------ basic helpers
def pair(a, b):
    return (a, b) if a < b else (b, a)


def rev_arr(seq, kinds):
    return tuple((i, (-d if kinds[i] == 's' else 1)) for (i, d) in reversed(seq))


def norm_arr(seq, kinds):
    return tuple((i, (d if kinds[i] == 's' else 1)) for (i, d) in seq)


def is_arrangement(seq, kinds):
    return sorted(i for i, _ in seq) == list(range(len(kinds))) and all(d in (1, -1) for _, d in seq)


def known_edges(kinds, X, Xp, E):
    """E together with consecutive points of X and of X'."""
    K = set(E)
    for seq in (X, Xp):
        for (a, _), (b, _) in zip(seq, seq[1:]):
            if kinds[a] == 'v' and kinds[b] == 'v':
                K.add(pair(a, b))
    return K


class World:
    __slots__ = ('kinds', 'Xp', 'E', 'NE', 'X', 'K', 'XpU')

    def __init__(self, kinds, Xp, E, NE):
        self.kinds = tuple(kinds)
        r = len(self.kinds)
        self.Xp = norm_arr([tuple(x) for x in Xp], self.kinds)
        self.E = frozenset(pair(a, b) for a, b in E)
        self.NE = frozenset(pair(a, b) for a, b in NE)
        self.X = tuple((i, 1) for i in range(r))
        assert all(k in ('v', 's') for k in self.kinds)
        assert is_arrangement(self.Xp, self.kinds), 'X\' is not an arrangement'
        for a, b in list(self.E) + list(self.NE):
            assert a != b and self.kinds[a] == 'v' and self.kinds[b] == 'v', 'E/NE must be pairs of distinct points'
        self.K = frozenset(known_edges(self.kinds, self.X, self.Xp, self.E))
        # X' is a path, i.e. defined up to reversal: orientation-independent key
        self.XpU = min(self.Xp, rev_arr(self.Xp, self.kinds))

    def contradictory(self):
        return bool(self.K & self.NE)


# ------------------------------------------------------------ moves (goal nodes)
def step_ok(w, s, t):
    """t is obtained from s by one move of the calculus (or s = t), paths up to reversal."""
    kinds, K = w.kinds, w.K
    r = len(s)
    for s1 in (s, rev_arr(s, kinds)):
        for t1 in (t, rev_arr(t, kinds)):
            if s1 == t1:
                return True
            a = s1[0][0]
            if kinds[a] == 'v':
                # (bb) at the first item: target item z_t, t >= 3 (1-based)
                for k in range(2, r):            # 0-based index of the target item
                    y = s1[k][0]
                    if kinds[y] == 'v' and pair(a, y) in K:
                        if rev_arr(s1[:k], kinds) + s1[k:] == t1:
                            return True
                # (rot)
                b = s1[-1][0]
                if kinds[b] == 'v' and a != b and pair(a, b) in K:
                    for k in range(1, r):
                        if s1[k:] + s1[:k] == t1:
                            return True
    return False


def check_goal(w, cx, cxp, stats):
    kinds = w.kinds
    cx = [norm_arr([tuple(x) for x in p], kinds) for p in cx]
    cxp = [norm_arr([tuple(x) for x in p], kinds) for p in cxp]
    for p in cx + cxp:
        if not is_arrangement(p, kinds):
            return 'chain element is not an arrangement'
    if cx[0] != w.X:
        return 'X-chain does not start at X'
    if cxp[0] != w.Xp:
        return "X'-chain does not start at X'"
    for chain in (cx, cxp):
        for s, t in zip(chain, chain[1:]):
            stats['moves'] += 1
            if not step_ok(w, s, t):
                return 'invalid move %r -> %r' % (s, t)
    if cx[-1] != cxp[-1] and cx[-1] != rev_arr(cxp[-1], kinds):
        return 'chains do not meet'
    return None


# ------------------------------------------------------------ splits (go nodes)
class Lab:
    """working (non-canonical) world: items are arbitrary labels."""

    def __init__(self, kinds, X, Xp, Y, E, NE, fresh):
        self.kinds, self.X, self.Xp, self.Y, self.E, self.NE, self.fresh = kinds, X, Xp, Y, E, NE, fresh

    @staticmethod
    def of(w, Y):
        kinds = {i: k for i, k in enumerate(w.kinds)}
        return Lab(kinds, list(w.X), list(w.Xp), list(Y), set(w.E), set(w.NE), len(w.kinds))

    def replace(self, S, parts):
        """item S (a segment) is replaced by `parts` = [(label, kind), ...] listed in the
        + direction of S.  Returns a new Lab."""
        kinds = dict(self.kinds)
        del kinds[S]
        for lab, kd in parts:
            kinds[lab] = kd
        def sub(seq):
            out = []
            for (i, d) in seq:
                if i != S:
                    out.append((i, d))
                elif d == 1:
                    out.extend((lab, 1) for lab, kd in parts)
                else:
                    out.extend((lab, -1 if kd == 's' else 1) for lab, kd in reversed(parts))
            return out
        return Lab(kinds, sub(self.X), sub(self.Xp), sub(self.Y), set(self.E), set(self.NE), self.fresh)

    def new(self):
        self.fresh += 1
        return self.fresh - 1

    def with_edge(self, a, b):
        L = Lab(self.kinds, self.X, self.Xp, self.Y, set(self.E), set(self.NE), self.fresh)
        L.E.add(pair(a, b))
        return L

    def canon_known(self):
        """known edges (E plus consecutive points of X and X') in the labels of this Lab."""
        K = set(self.E)
        for seq in (self.X, self.Xp):
            for (a, _), (b, _) in zip(seq, seq[1:]):
                if self.kinds[a] == 'v' and self.kinds[b] == 'v':
                    K.add(pair(a, b))
        return K

    def canon(self):
        """canonical World (items numbered along X)."""
        pos = {i: t for t, (i, d) in enumerate(self.X)}
        assert all(d == 1 for _, d in self.X)
        kinds = [self.kinds[i] for i, _ in self.X]
        return World(kinds, [(pos[i], d) for i, d in self.Xp],
                     [(pos[a], pos[b]) for a, b in self.E], [(pos[a], pos[b]) for a, b in self.NE])


def name_end(L, label, which):
    """Name the first (which='first') or last vertex, *in the direction of L.Y*, of the
    item `label`.  Yields (Lab, point label) for every possibility:
       item is a point                       -> itself
       item is a segment with one vertex     -> the segment becomes a point
       item is a segment with >= 2 vertices  -> new point split off, the rest stays a segment."""
    if L.kinds[label] == 'v':
        yield L, label
        return
    d = next(dd for (i, dd) in L.Y if i == label)
    # single vertex
    yield L.replace(label, [(label, 'v')]), label
    # long: in the direction of Y the segment is (a, S0) [first] or (S0, b) [last]
    L2 = Lab(L.kinds, L.X, L.Xp, L.Y, L.E, L.NE, L.fresh)
    a = L2.new()
    at_start_of_plus_dir = (which == 'first') == (d == 1)
    parts = [(a, 'v'), (label, 's')] if at_start_of_plus_dir else [(label, 's'), (a, 'v')]
    L3 = L2.replace(label, parts)
    L3.fresh = L2.fresh
    yield L3, a


def name_inside(L, label):
    """S = (L', p, q, R') in the direction of Y, L', R' empty or segments.
    Yields (Lab, p, q)."""
    d = next(dd for (i, dd) in L.Y if i == label)
    for hasL in (False, True):
        for hasR in (False, True):
            L2 = Lab(L.kinds, L.X, L.Xp, L.Y, L.E, L.NE, L.fresh)
            p, q = L2.new(), L2.new()
            seqY = []
            if hasL:
                seqY.append((L2.new(), 's'))
            seqY += [(p, 'v'), (q, 'v')]
            if hasR:
                seqY.append((L2.new(), 's'))
            parts = seqY if d == 1 else seqY[::-1]      # listed in + direction of S
            L3 = L2.replace(label, parts)
            L3.fresh = L2.fresh
            yield L3, p, q


def my_children(w, Y, c, c2):
    """All cases of Lemma 1 for the ordering Y and the vertices c, c' in a model of w.
    c is a point label or 'A' (first vertex of Y); c2 a point label or 'B' (last vertex).
    Yields (description, Lab) -- every model of w is a model of one of them."""
    L0 = Lab.of(w, Y)
    # step 0: name the ends if c / c' are the ends of Y
    stage = [(L0, c, c2)]
    if c == 'A':
        stage = [(L1, a, cc2) for (L, _, cc2) in stage for (L1, a) in name_end(L, L.Y[0][0], 'first')]
    if c2 == 'B':
        stage = [(L1, cc, b) for (L, cc, _) in stage for (L1, b) in name_end(L, L.Y[-1][0], 'last')]
    for L, cc, cc2 in stage:
        assert L.kinds[cc] == 'v' and L.kinds[cc2] == 'v'
        # ---- Ore mode (Lemma 1'): c, c' must be distinct and not known to be adjacent
        if cc == cc2:
            raise OreViolation("c = c'")
        if pair(cc, cc2) in L.canon_known():
            raise OreViolation("c ~ c' is known")
        if pair(cc, cc2) not in L.NE:
            yield "ore: c~c'", L.with_edge(cc, cc2)
        L = Lab(L.kinds, L.X, L.Xp, L.Y, set(L.E), set(L.NE) | {pair(cc, cc2)}, L.fresh)
        firstlab, lastlab = L.Y[0][0], L.Y[-1][0]
        # (alpha) c ~ y_1
        if cc != firstlab:
            for L1, y1 in name_end(L, firstlab, 'first'):
                yield 'alpha', L1.with_edge(cc, y1)
        # (beta) c' ~ y_n
        if cc2 != lastlab:
            for L1, yn in name_end(L, lastlab, 'last'):
                yield 'beta', L1.with_edge(cc2, yn)
        # (gamma)
        def finish(Lg, yi, yi1):
            if cc == yi1 or cc2 == yi:
                return None
            Lg = Lg.with_edge(cc, yi1).with_edge(cc2, yi)
            f, l = Lg.Y[0][0], Lg.Y[-1][0]
            if Lg.kinds[f] == 'v' and f != cc:
                Lg.NE.add(pair(cc, f))          # (alpha) fails
            if Lg.kinds[l] == 'v' and l != cc2:
                Lg.NE.add(pair(cc2, l))         # (beta) fails
            return Lg
        nY = len(L.Y)
        for t in range(nY - 1):
            A, B = L.Y[t][0], L.Y[t + 1][0]
            for L1, yi in name_end(L, A, 'last'):
                for L2, yi1 in name_end(L1, B, 'first'):
                    Lg = finish(L2, yi, yi1)
                    if Lg is not None:
                        yield 'gamma-junction', Lg
        for t in range(nY):
            S = L.Y[t][0]
            if L.kinds[S] == 's':
                for L1, p, q in name_inside(L, S):
                    Lg = finish(L1, p, q)
                    if Lg is not None:
                        yield 'gamma-inside', Lg


def subsumes(child, m):
    """every model of m (a canonical World) is a model of `child`."""
    return child.kinds == m.kinds and child.XpU == m.XpU and child.E <= m.K and child.NE <= m.NE


def check_go(w, Y, c, c2, children, stats):
    """children: list of canonical Worlds listed in the certificate."""
    kinds = w.kinds
    Y = norm_arr([tuple(x) for x in Y], kinds)
    if not is_arrangement(Y, kinds):
        return 'Y is not an arrangement'
    if not (c == 'A' or (isinstance(c, int) and 0 <= c < len(kinds) and kinds[c] == 'v')):
        return 'bad c'
    if not (c2 == 'B' or (isinstance(c2, int) and 0 <= c2 < len(kinds) and kinds[c2] == 'v')):
        return 'bad c2'
    index = {}
    for ch in children:
        index.setdefault((ch.kinds, ch.XpU), []).append(ch)
    used = set()
    try:
        cases = list(my_children(w, Y, c, c2))
    except OreViolation as ex:
        return 'split not allowed under Ore: %s' % ex
    for desc, Lg in cases:
        m = Lg.canon()
        stats['cases'] += 1
        if m.contradictory():
            stats['contradictory'] += 1
            continue
        hit = None
        for ch in index.get((m.kinds, m.XpU), ()):
            if subsumes(ch, m):
                hit = ch
                break
        if hit is None:
            return 'case not covered: %s kinds=%s Xp=%s E=%s NE=%s' % (desc, ''.join(m.kinds), m.Xp, sorted(m.K), sorted(m.NE))
        used.add(id(hit))
    stats['unused_children'] += sum(1 for ch in children if id(ch) not in used)
    return None


# ------------------------------------------------------------ whole certificate files
def load_world(d):
    return World(d['kinds'], d['Xp'], d['E'], d['NE'])


def check_file(path, stats):
    """returns (cls, {state: World of root}) after checking every node of the file."""
    data = json.load(open(path))
    nodes = data['nodes']
    worlds = [load_world(nd['w']) for nd in nodes]
    # every 'go' node must only refer to earlier nodes (post-order) => well-founded
    for i, nd in enumerate(nodes):
        w = worlds[i]
        if nd['t'] == 'goal':
            err = check_goal(w, nd['cx'], nd['cxp'], stats)
            stats['goal'] += 1
        elif nd['t'] == 'go':
            ch = []
            for desc, j in nd['ch']:
                if not (0 <= j < i):
                    raise SystemExit('%s node %d: child reference not well-founded' % (path, i))
                ch.append(worlds[j])
            err = check_go(w, nd['Y'], nd['c'], nd['c2'], ch, stats)
            stats['go'] += 1
        else:
            err = 'unknown node type'
        if err:
            raise SystemExit('REJECTED %s node %d: %s' % (path, i, err))
    roots = {}
    for st, r in data['variants']:
        roots[st] = worlds[r]
    return tuple(data['cls']), roots


if __name__ == '__main__':
    d = sys.argv[1] if len(sys.argv) > 1 else 'certs_json'
    stats = dict(goal=0, go=0, cases=0, contradictory=0, moves=0, unused_children=0)
    nroots = 0
    for fn in sorted(os.listdir(d)):
        if fn.endswith('.json'):
            cls, roots = check_file(os.path.join(d, fn), stats)
            nroots += len(roots)
            print(fn, cls, 'roots', len(roots), 'ok', flush=True)
    print('ALL NODES ACCEPTED. roots=%d %s' % (nroots, stats))
