"""Restricted unpickler: only plain builtin containers. Written for this review; imports nothing from research-k3."""
import pickle, gzip
class R(pickle.Unpickler):
    OK = {('builtins', n) for n in ('set', 'frozenset', 'tuple', 'list', 'dict')}
    def find_class(self, module, name):
        if (module, name) in self.OK:
            import builtins; return getattr(builtins, name)
        raise pickle.UnpicklingError('forbidden global %s.%s' % (module, name))
def load(fn):
    op = gzip.open if fn.endswith('.gz') else open
    with op(fn, 'rb') as f:
        return R(f).load()
