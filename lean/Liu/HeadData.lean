import LiuHead

/-!
Kernel-checked facts about `LiuHead.Nmn` (the closed sum `Σ_i (-1)^i C(m,i) C(n-i+m-2, n-i) 2^i`)
on the index range of the head: it satisfies the recurrence of `2^(m+n-1) [b^n] (1-b)^m (2-b)^(1-m)`.
Core Lean only, `decide +kernel` on Boolean checkers.
-/

namespace Liu

def nmnInitOK : Bool :=
  (List.range 40).all fun n => Nmn 1 n == (if n = 0 then 1 else if n = 1 then -2 else 0)

def nmnCol0OK : Bool := (List.range 38).all fun k => Nmn (k + 2) 0 == Nmn (k + 1) 0

def nmnRecOK : Bool :=
  (List.range 38).all fun k => (List.range 39).all fun n =>
    Nmn (k + 2) (n + 1) == Nmn (k + 2) n + Nmn (k + 1) (n + 1) - 2 * Nmn (k + 1) n

theorem nmnInitOK_eq : nmnInitOK = true := by decide +kernel
theorem nmnCol0OK_eq : nmnCol0OK = true := by decide +kernel
theorem nmnRecOK_eq : nmnRecOK = true := by decide +kernel

theorem nmn_init (n : Nat) (hn : n < 40) :
    Nmn 1 n = (if n = 0 then 1 else if n = 1 then -2 else 0) := by
  have := List.all_eq_true.mp nmnInitOK_eq n (List.mem_range.mpr hn)
  simpa using this

theorem nmn_col0 (k : Nat) (hk : k < 38) : Nmn (k + 2) 0 = Nmn (k + 1) 0 := by
  have := List.all_eq_true.mp nmnCol0OK_eq k (List.mem_range.mpr hk)
  simpa using this

theorem nmn_rec (k : Nat) (hk : k < 38) (n : Nat) (hn : n < 39) :
    Nmn (k + 2) (n + 1) = Nmn (k + 2) n + Nmn (k + 1) (n + 1) - 2 * Nmn (k + 1) n := by
  have := List.all_eq_true.mp (List.all_eq_true.mp nmnRecOK_eq k (List.mem_range.mpr hk)) n
    (List.mem_range.mpr hn)
  simpa using this

end Liu
