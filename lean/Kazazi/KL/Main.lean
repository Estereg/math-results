import Kazazi.KL.Reduce
import Kazazi.Reduction

/-!
# The reduction theorem of §5
-/

namespace Kazazi.KL

open Kazazi Kazazi.Calc

universe u

variable {V : Type u}

theorem reduce [Fintype V] {F : SimpleGraph V} {u v : V} (huv : ¬ F.Adj u v) {L R : List V}
    (hnd : (L ++ R).Nodup) (hall : ∀ x, x ∈ L ++ R) (hL : L.IsChain F.Adj)
    (hR : R.IsChain F.Adj) (hu : L.getLast? = some u) (hv : R.head? = some v) {A B : List V}
    {a b : V} (hAB : L ++ R = A ++ B) (ha : A.head? = some a) (hb : B.head? = some b)
    (hlen : A.length ≠ L.length) (hab : F.Adj a b) {E E' : List V}
    (hE : ExitOf F u v (L ++ R) E) (hE' : ExitOf F u v (A.reverse ++ B) E') :
    ∃ d : CD, d.k < 6 ∧ d.e < 6 ∧ d.w < 6 ∧ d.c1 < 6 ∧ d.c2 < 6 ∧ d.wf = true ∧
      ∃ (τ : Nat → List V) (d0 : V), (∀ q : Item, τ q.1 ≠ []) ∧
        IsHamPath F (peval τ (gworld d).x) ∧ IsHamPath F (peval τ (gworld d).xp) ∧
        (∀ pr ∈ (gworld d).E, F.Adj (patom τ d0 pr.1) (patom τ d0 pr.2)) ∧
        (∀ pr ∈ (gworld d).NE, ¬ F.Adj (patom τ d0 pr.1) (patom τ d0 pr.2)) ∧
        peval τ (gworld d).x = E ∧
        (peval τ (gworld d).xp = E' ∨ peval τ (gworld d).xp = E'.reverse) := by
  classical
  -- basic data
  have hA0 : A ≠ [] := by rintro rfl; simp at ha
  have hB0 : B ≠ [] := by rintro rfl; simp at hb
  have hL0 : L ≠ [] := by rintro rfl; simp at hu
  have hR0 : R ≠ [] := by rintro rfl; simp at hv
  have hA1 : 0 < A.length := List.length_pos_iff.2 hA0
  have hL1 : 0 < L.length := List.length_pos_iff.2 hL0
  have hnL : L.length < (L ++ R).length := by
    simp only [List.length_append]; have := List.length_pos_iff.2 hR0; omega
  have hnA : A.length < (L ++ R).length := by
    rw [hAB, List.length_append]; have := List.length_pos_iff.2 hB0; omega
  have hPA : (L ++ R).take A.length = A := by rw [hAB]; simp
  have hPB : (L ++ R).drop A.length = B := by rw [hAB]; simp
  have hPL : (L ++ R).take L.length = L := by simp
  have hPR : (L ++ R).drop L.length = R := by simp
  -- the exit of `P`
  obtain ⟨X1, M1, Y1, hQ1, hE1, hal1⟩ := exit_aligned hnd rfl hu hv hE
  obtain ⟨f1a, f1b, f1c, f1d, f1e⟩ := exitPos_facts hal1
  have f1le := exitPos_le hal1 hQ1
  -- `P'` and its exit
  obtain ⟨Q1, Q2, x', y', hP', hx', hy', hQ1c, hQ2c, hor⟩ :=
    orient_P' hL hR hu hv hAB ha hb hab hlen
  have hpermP' : (A.reverse ++ B).Perm (L ++ R) := by
    rw [hAB]; exact (List.reverse_perm A).append_right B
  have hndP' : (A.reverse ++ B).Nodup := hpermP'.nodup_iff.2 hnd
  have hallP' : ∀ z, z ∈ A.reverse ++ B := fun z => hpermP'.mem_iff.2 (hall z)
  obtain ⟨E'', hE''ex, hE''⟩ : ∃ E'', ExitOf F x' y' (A.reverse ++ B) E'' ∧
      (E'' = E' ∨ E'' = E'.reverse) := by
    rcases hor with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩
    · exact ⟨E', hE', Or.inl rfl⟩
    · exact ⟨E'.reverse, hE'.mirror, Or.inr rfl⟩
  obtain ⟨X2, M2, Y2, hQ2, hE2, hal2⟩ := exit_aligned hndP' hP' hx' hy' hE''ex
  obtain ⟨f2a, f2b, f2c, f2d, f2e⟩ := exitPos_facts hal2
  have f2le := exitPos_le hal2 hQ2
  have hlenP' : (A.reverse ++ B).length = (L ++ R).length := hpermP'.length_eq
  have hμle : Q1.length ≤ (L ++ R).length := by
    rcases hor with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> omega
  -- the boundaries
  set n := (L ++ R).length with hn
  set m := L.length with hm
  set aa := A.length with haa
  set μ := Q1.length with hμ
  set c1v := exitPos L.length X1 M1 with hc1v
  set c2v := exitPos Q1.length X2 M2 with hc2v
  set c2s := if c2v ≤ aa then aa - c2v else c2v with hc2s
  set S : Finset ℕ := [0, n, m, aa, c1v, c2s].toFinset with hS
  have hSle : ∀ x ∈ S, x ≤ n := by
    intro x hx
    simp only [hS, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · rw [← hlenP'] at f1le ⊢; simpa [hlenP'] using f1le
    · rw [hc2s]; split <;> omega
  have mem0 : 0 ∈ S := by simp [hS]
  have memn : n ∈ S := by simp [hS]
  have memm : m ∈ S := by simp [hS]
  have memaa : aa ∈ S := by simp [hS]
  have memc1 : c1v ∈ S := by simp [hS]
  have memc2s : c2s ∈ S := by simp [hS]
  obtain ⟨bs, hbs⟩ : ∃ bs, S.sort (· ≤ ·) = bs := ⟨_, rfl⟩
  have hgb : GoodBounds (L ++ R) bs := hbs ▸ goodBounds_of _ S mem0 memn hSle (by omega)
  have hbslen : bs.length = S.card := hbs ▸ Finset.length_sort _
  have hcard : S.card ≤ 6 := by rw [hS]; exact (List.toFinset_card_le _).trans (by simp)
  have two := hgb.two
  have ispec : ∀ {x}, x ∈ S → bs.idxOf x < bs.length ∧ bget bs (bs.idxOf x) = x := by
    intro x hx; have := idx_spec S hx; rw [hbs] at this; exact this
  have bmem : ∀ t, t < bs.length → bget bs t ∈ S := by
    intro t ht; have := bget_mem S (t := t) (by rw [hbs]; exact ht); rwa [hbs] at this
  set k := bs.length - 1 with hk
  -- indices
  obtain ⟨i0l, i0e⟩ := ispec mem0
  obtain ⟨inl, ine⟩ := ispec memn
  obtain ⟨iml, ime⟩ := ispec memm
  obtain ⟨ial, iae⟩ := ispec memaa
  obtain ⟨ic1l, ic1e⟩ := ispec memc1
  obtain ⟨ic2l, ic2e⟩ := ispec memc2s
  -- injectivity and order of boundaries
  have binj := fun {i j : Nat} (hi : i < bs.length) (hj : j < bs.length) (h : bget bs i = bget bs j) =>
    bget_inj hgb hi hj h
  have blt := fun {i j : Nat} (hi : i < bs.length) (hj : j < bs.length) => bget_lt_iff hgb hi hj
  have bfirst : bget bs 0 = 0 := hgb.first
  have blast : bget bs k = n := hgb.last
  -- the class
  set e := bs.idxOf m with he
  set w := bs.idxOf aa with hw
  set c1 := bs.idxOf c1v with hc1
  set i2 := bs.idxOf c2s with hi2
  set c2 := if c2v ≤ aa then w - i2 else i2 with hc2
  have e_ne0 : e ≠ 0 := fun h => by
    have := ime; rw [h, bfirst] at this; omega
  have e_nek : e ≠ k := fun h => by
    have := ime; rw [h, blast] at this; omega
  have w_ne0 : w ≠ 0 := fun h => by
    have := iae; rw [h, bfirst] at this; omega
  have w_nek : w ≠ k := fun h => by
    have := iae; rw [h, blast] at this; omega
  have e_ne_w : e ≠ w := fun h => hlen (by
    have h1 := ime; have h2 := iae; rw [h] at h1; omega)
  have c1_ne_e : c1 ≠ e := fun h => f1c (by
    have h1 := ic1e; have h2 := ime; rw [h] at h1; omega)
  have ew_iff : e < w ↔ m < aa := by
    rw [← blt iml ial, ime, iae]
  -- lengths of prefixes of the word of `P'`
  set τ := pieces (L ++ R) bs a with hτ
  have hτne := pe_pieces_ne hgb a
  have lz_c2 : (peval τ ((zP' k w).take c2)).length = c2v := by
    by_cases hc : c2v ≤ aa
    · have hle : i2 ≤ w := by
        by_contra h'
        have := (blt ial ic2l).2 (by omega)
        rw [iae, ic2e, hc2s, if_pos hc] at this; omega
      have : c2 = w - i2 := by rw [hc2, if_pos hc]
      rw [this, len_zP'_take_le hgb a ial (by omega), show w - (w - i2) = i2 by omega, ic2e, iae,
        hc2s, if_pos hc]
      have := f2le; omega
    · have hgt : w < i2 := by
        have := (blt ial ic2l).1 (by rw [iae, ic2e, hc2s, if_neg hc]; omega)
        exact this
      have : c2 = i2 := by rw [hc2, if_neg hc]
      rw [this, len_zP'_take_ge hgb a hgt.le ic2l, ic2e, hc2s, if_neg hc]
  have lz_e' : (peval τ ((zP' k w).take (CD.e' ⟨k, e, w, c1, c2⟩))).length = μ := by
    unfold CD.e'
    simp only
    rcases hor with ⟨hlt, -, -, hμ'⟩ | ⟨hlt, -, -, hμ'⟩
    · have hwe : ¬ e < w := by rw [ew_iff]; omega
      rw [if_neg hwe, len_zP'_take_ge hgb a (by omega) iml, ime, ← hμ']
    · have hwe : e < w := by rw [ew_iff]; omega
      rw [if_pos hwe, len_zP'_take_le hgb a ial (by omega), show w - (w - e) = e by omega, ime,
        iae, ← hμ']
  -- the class is well formed
  have kdef : k + 1 = bs.length := by omega
  have c2_le_k : c2 ≤ k := by
    have := ial; have := ic2l
    rw [hc2]; split <;> omega
  have c2_ne : c2 ≠ CD.e' ⟨k, e, w, c1, c2⟩ := by
    intro h
    have h1 := lz_c2
    rw [h, lz_e'] at h1
    exact f2c h1.symm
  have cover : ∀ t, t < k + 1 → t = 0 ∨ t = k ∨ t = e ∨ t = w ∨ t = c1 ∨
      t = CD.c2s ⟨k, e, w, c1, c2⟩ := by
    intro t ht
    have htl : t < bs.length := by omega
    have hmem := bmem t htl
    simp only [hS, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h | h | h
    · left; exact binj htl i0l (h.trans i0e.symm) |>.trans (by
        have := binj i0l (show 0 < bs.length by omega) (i0e.trans bfirst.symm); exact this)
    · right; left; exact binj htl (show k < bs.length by omega) (h.trans blast.symm)
    · right; right; left; exact binj htl iml (h.trans ime.symm)
    · right; right; right; left; exact binj htl ial (h.trans iae.symm)
    · right; right; right; right; left; exact binj htl ic1l (h.trans ic1e.symm)
    · right; right; right; right; right
      have ht2 : t = i2 := binj htl ic2l (h.trans ic2e.symm)
      unfold CD.c2s; simp only
      by_cases hc : c2v ≤ aa
      · have hle : i2 ≤ w := by
          by_contra h'
          have := (blt ial ic2l).2 (by omega)
          rw [iae, ic2e, hc2s, if_pos hc] at this; omega
        have : c2 = w - i2 := by rw [hc2, if_pos hc]
        rw [if_pos (by omega), this]; omega
      · have hgt : w < i2 := (blt ial ic2l).1 (by rw [iae, ic2e, hc2s, if_neg hc]; omega)
        have : c2 = i2 := by rw [hc2, if_neg hc]
        rw [if_neg (by omega), this, ht2]
  have hwf : CD.wf ⟨k, e, w, c1, c2⟩ = true := by
    unfold CD.wf
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
    have := iml; have := ial; have := ic1l
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, e_ne_w⟩, by omega⟩, c1_ne_e⟩,
      c2_le_k⟩, c2_ne⟩, ?_⟩
    intro t ht
    rcases cover t ht with h | h | h | h | h | h <;> simp [h]
  -- the model
  have hbsk : bs.length = k + 1 := by omega
  have hPz : peval τ (zP k) = L ++ R := peval_zP hgb a
  have lzP : ∀ t, t < bs.length → (peval τ ((zP k).take t)).length = bget bs t :=
    fun t ht => len_zP_take hgb a ht
  have hPz' : peval τ (zP' k w) = A.reverse ++ B := by
    rw [peval_zP' hgb a ial, iae, hPA, hPB]
  have patU : patom τ a (CD.uA ⟨k, e, w, c1, c2⟩) = u := by
    have := patom_last hgb a (t := e - 1) (by omega)
    simp only [CD.uA]
    rw [show e - 1 + 1 = e by omega, ime, hPL, hu] at this
    exact (Option.some.inj this)
  have patV : patom τ a (CD.vA ⟨k, e, w, c1, c2⟩) = v := by
    have := patom_first hgb a (t := e) (by omega)
    simp only [CD.vA]
    rw [ime, hPR, hv] at this
    exact (Option.some.inj this)
  have hX : peval τ (exitWord (zP k) c1 e) = E := by
    rw [hE1]
    refine (exitWord_eval τ (zP k) c1 e X1 M1 Y1 (hPz.trans hQ1) ?_ ?_).symm
    · rw [len_take_min, lzP _ ic1l, lzP _ iml, ic1e, ime, f1a]
    · rw [len_take_max, lzP _ ic1l, lzP _ iml, ic1e, ime, f1b]
  have hXp : peval τ (exitWord (zP' k w) c2 (CD.e' ⟨k, e, w, c1, c2⟩)) = E'' := by
    rw [hE2]
    refine (exitWord_eval τ (zP' k w) c2 _ X2 M2 Y2 (hPz'.trans hQ2) ?_ ?_).symm
    · rw [len_take_min, lz_c2, lz_e', f2a]
    · rw [len_take_max, lz_c2, lz_e', f2b]
  have hlenZ' : (zP' k w).length = k := by
    unfold zP'; rw [List.length_append, length_flipAll, List.length_take, List.length_drop,
      length_zP]; omega
  have e'_le : CD.e' ⟨k, e, w, c1, c2⟩ ≤ k := by unfold CD.e'; simp only; split <;> omega
  refine ⟨⟨k, e, w, c1, c2⟩, by simp only; omega, by simp only; omega, by simp only; omega,
    by simp only; omega, by simp only; omega, hwf, τ, a, fun q => by
      have := hτne (q.1, false); simpa [pe] using this, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `X` is a Hamiltonian path
    show IsHamPath F (peval τ (exitWord (zP k) c1 e))
    rw [hX, hE1]; exact exit_ham hnd hall hQ1 hL hR hu hv hal1
  · show IsHamPath F (peval τ (exitWord (zP' k w) c2 (CD.e' ⟨k, e, w, c1, c2⟩)))
    rw [hXp, hE2]; exact exit_ham hndP' hallP' hQ2 hQ1c hQ2c hx' hy' hal2
  · -- the facts
    intro pr hpr
    simp only [gworld, List.mem_append, List.mem_singleton] at hpr
    rcases hpr with ((hj | rfl) | h1) | h2
    · -- joins
      simp only [joins, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq] at hj
      obtain ⟨t, ⟨htk, hte⟩, rfl⟩ := hj
      have hl := patom_last hgb a (t := t) (by omega)
      have hf := patom_first hgb a (t := t + 1) (by omega)
      have hj0 : 0 < bget bs (t + 1) := by
        have := (blt (i := 0) (j := t + 1) (by omega) (by omega)).2 (by omega); omega
      have hjn : bget bs (t + 1) < (L ++ R).length := by
        have := (blt (i := t + 1) (j := k) (by omega) (by omega)).2 (by omega); omega
      have hjm : bget bs (t + 1) ≠ L.length := fun h => hte (binj (by omega) iml (h.trans ime.symm))
      exact adj_boundary hL hR hj0 hjn hjm hl.symm hf.symm
    · -- `p₁ ~ p_j`
      have h0' : patom τ a (0, false) = a := by
        have h0 := patom_first hgb a (t := 0) (by omega)
        rw [bfirst, List.drop_zero] at h0
        have : (L ++ R).head? = some a := by rw [hAB, List.head?_append_of_ne_nil _ hA0, ha]
        rw [this] at h0; exact Option.some.inj h0
      have hw' : patom τ a (w, false) = b := by
        have h1 := patom_first hgb a (t := w) (by omega)
        rw [iae, hPB, hb] at h1; exact Option.some.inj h1
      show F.Adj (patom τ a (0, false)) (patom τ a (w, false))
      rw [h0', hw']; exact hab
    · -- exit conditions of `c₁`
      refine exitFacts_sound τ a hτne (zP k) c1 e (by rw [length_zP]; omega)
        (by rw [length_zP]; omega) c1_ne_e _ _ u v patU patV X1 M1 Y1 (hPz.trans hQ1) ?_ ?_ ?_ ?_
        pr h1
      · rw [len_take_min, lzP _ ic1l, lzP _ iml, ic1e, ime, f1a]
      · rw [len_take_max, lzP _ ic1l, lzP _ iml, ic1e, ime, f1b]
      · intro h; exact f1d (by rw [← ic1e, ← ime]; exact (blt ic1l iml).2 h)
      · intro h; exact f1e (by rw [← ic1e, ← ime]; exact (blt iml ic1l).2 h)
    · -- exit conditions of `c₂`
      have patX : patom τ a (CD.x' ⟨k, e, w, c1, c2⟩) = x' := by
        unfold CD.x'; simp only
        rcases hor with ⟨hlt, rfl, -, -⟩ | ⟨hlt, rfl, -, -⟩
        · rw [if_neg (by rw [ew_iff]; omega)]; exact patU
        · rw [if_pos (by rw [ew_iff]; omega)]; exact patV
      have patY : patom τ a (CD.y' ⟨k, e, w, c1, c2⟩) = y' := by
        unfold CD.y'; simp only
        rcases hor with ⟨hlt, -, rfl, -⟩ | ⟨hlt, -, rfl, -⟩
        · rw [if_neg (by rw [ew_iff]; omega)]; exact patV
        · rw [if_pos (by rw [ew_iff]; omega)]; exact patU
      refine exitFacts_sound τ a hτne (zP' k w) c2 _ (by rw [hlenZ']; omega)
        (by rw [hlenZ']; exact e'_le) c2_ne _ _ x' y' patX patY X2 M2 Y2 (hPz'.trans hQ2) ?_ ?_ ?_ ?_
        pr h2
      · rw [len_take_min, lz_c2, lz_e', f2a]
      · rw [len_take_max, lz_c2, lz_e', f2b]
      · intro h; apply f2d
        have := len_take_strict τ hτne (zP' k w) h (by rw [hlenZ']; exact e'_le)
        rw [lz_c2, lz_e'] at this; exact this
      · intro h; apply f2e
        have := len_take_strict τ hτne (zP' k w) h (by rw [hlenZ']; omega)
        rw [lz_c2, lz_e'] at this; exact this
  · -- `u ≁ v`
    intro pr hpr
    simp only [gworld, List.mem_singleton] at hpr
    subst hpr
    rw [patU, patV]; exact huv
  · exact hX
  · have : peval τ (gworld ⟨k, e, w, c1, c2⟩).xp = E'' := hXp
    rw [this]; exact hE''

end Kazazi.KL
