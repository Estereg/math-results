/-
Kernel-checked exact arithmetic for the proof of Liu's positive-semidefiniteness hypothesis
(arXiv:2306.08824, Section V-A).  Core Lean 4 only (no Mathlib, no `native_decide`).  The checks run by
`decide +kernel`, that is, by kernel evaluation with its built-in natural-number arithmetic.  `#print axioms`
reports `[propext, Classical.choice, Quot.sound]` for `head_pd` and `head_symm`
(`liu-psd-hypothesis/verify/lean_audit.out`).

What is checked here (see ../REPORT.md, Part A, Steps 4 and 5):

* `head_pd`  : for the integer matrix `B m n = c m * c n * ((1/2) * δ_{mn} / (m(m+1)) + W̃ m n)`, `2 ≤ m,n < 40`,
               `c m = m(m-1)(m+1) 2^m`, fraction-free Gaussian elimination succeeds with every pivot `> 0` and every
               division exact.  (A symmetric matrix whose elimination has positive pivots is positive definite; with
               exact divisions each step replaces the matrix by a positive multiple `r0/prev` of the Schur
               complement of its positive top-left entry.)
* `head_symm`: the matrix is symmetric.
* `tail1`, `tail2` : `ε₁² = M² S(2) S(40) ≤ 1/4` and `ε₂² = M² S(40)² ≤ 1/4`, where `M = 7092/175`,
               `S(K) = Σ_{n ≥ K} n(n+1) x^n = 25^K T(K) / (13824 · 49^K)`, `x = 25/49`.
               These are the bounds of the Cauchy-estimate route of REPORT.md; no formalized theorem uses them.

Relation to the mathematics (updated 2026-11-28): this is proved in Lean, in `Liu/Head.lean`, `Liu/HeadData.lean` and
`Liu/HeadPSD.lean`, not checked by inspection.  `elim_psd` shows that success of `elim` on a square symmetric
integer matrix makes its real quadratic form nonnegative.  `Nmn_eq_tc` and `B_eq` identify `B (i+2) (j+2)` with
`c_i c_j ((if i = j then D_{i+2}/2 else 0) + W_{i+2,j+2})`, where `W` is the Taylor array of `φ((1-a)(1-b))`.
Together they give `Liu.head_psd`.  The analysis (kernel decomposition, decay, tail, general measures) is formalized
in the `Liu` library (`lean/Liu/`); see `liu-psd-hypothesis/VERIFICATION.md`.
-/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose (n k : Nat) : Nat := if k ≤ n then fact n / (fact k * fact (n - k)) else 0

/-- `Nmn m n = m(m-1) 2^(m+n-1) W̃_{mn} = Σ_i (-1)^i C(m,i) C(n-i+m-2, n-i) 2^i`
    (from `W̃_{mn} = [b^n] (1-b)^m (2-b)^{-(m-1)} / (m(m-1))`). -/
def Nmn (m n : Nat) : Int :=
  (List.range (min m n + 1)).foldl
    (fun acc i => acc + (if i % 2 = 0 then (1 : Int) else -1) *
      ((choose m i * choose (n - i + m - 2) (n - i) * 2 ^ i : Nat) : Int)) 0

def B (m n : Nat) : Int :=
  2 * (((m + 1) * (n - 1) * n * (n + 1) : Nat) : Int) * Nmn m n +
    (if m = n then ((m * (m - 1) ^ 2 * (m + 1) * 2 ^ (2 * m - 1) : Nat) : Int) else 0)

def mat (L : Nat) : List (List Int) :=
  (List.range (L - 2)).map fun i => (List.range (L - 2)).map fun j => B (i + 2) (j + 2)

def isSymm (L : Nat) : Bool :=
  (List.range (L - 2)).all fun i => (List.range (L - 2)).all fun j => B (i + 2) (j + 2) == B (j + 2) (i + 2)

/-- one elimination step: new entries `(r0 * s_j - s0 * r_j) / prev`. -/
def step (prev : Int) (r : List Int) (rows : List (List Int)) : List (List Int) :=
  match r with
  | [] => []
  | r0 :: rt => rows.map fun s =>
      match s with
      | [] => []
      | s0 :: st => List.zipWith (fun rj sj => (r0 * sj - s0 * rj) / prev) rt st

/-- all the divisions of `step` are exact -/
def stepExact (prev : Int) (r : List Int) (rows : List (List Int)) : Bool :=
  match r with
  | [] => true
  | r0 :: rt => rows.all fun s =>
      match s with
      | [] => true
      | s0 :: st => (List.zipWith (fun rj sj => (r0 * sj - s0 * rj) % prev) rt st).all (· == 0)

def elim : Nat → Int → List (List Int) → Bool
  | 0, _, M => M.isEmpty
  | fuel + 1, prev, M =>
    match M with
    | [] => true
    | r :: rows =>
      match r with
      | [] => false
      | r0 :: _ => decide (0 < r0) && stepExact prev r rows && elim fuel r0 (step prev r rows)

theorem head_symm : isSymm 40 = true := by decide +kernel

theorem head_pd : elim 39 1 (mat 40) = true := by decide +kernel

def T (K : Nat) : Nat := K * (K + 1) * 28224 + (K + 1) * 58800 + 61250

theorem tail1 : 4 * 7092 ^ 2 * (25 ^ 2 * T 2) * (25 ^ 40 * T 40) ≤ 175 ^ 2 * (13824 * 49 ^ 2) * (13824 * 49 ^ 40) := by
  decide +kernel

theorem tail2 : 4 * 7092 ^ 2 * (25 ^ 40 * T 40) ^ 2 ≤ 175 ^ 2 * (13824 * 49 ^ 40) ^ 2 := by
  decide +kernel

#eval (B 2 2, B 2 3, B 3 3, Nmn 5 7)
#print axioms head_pd
#print axioms head_symm
#print axioms tail1
#print axioms tail2
