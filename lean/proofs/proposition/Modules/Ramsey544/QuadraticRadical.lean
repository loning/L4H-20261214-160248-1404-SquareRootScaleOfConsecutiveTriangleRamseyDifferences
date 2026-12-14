import Ramsey544.QuadraticSign

open Polynomial
open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K]

noncomputable def radicalPoly (b c d : K) : K[X] :=
  monomial 16 (b^8) + monomial 32 (c^8) + monomial 64 (d^8) +
    monomial 4 (b^4) + monomial 2 (c^2) + monomial 1 d

theorem eval_radicalPoly (b c d h : K) :
    (radicalPoly b c d).eval h = radicalEval b c d h := by
  simp [radicalPoly, radicalEval]

theorem radicalPoly_ne_zero {b c d : K} (hnz : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    radicalPoly b c d ≠ 0 := by
  intro eq
  rcases hnz with hb | hc | hd
  · have h := congrArg (fun p : K[X] => p.coeff 16) eq
    norm_num [radicalPoly, coeff_add, coeff_monomial, pow_eq_zero_iff] at h
    exact hb h
  · have h := congrArg (fun p : K[X] => p.coeff 32) eq
    norm_num [radicalPoly, coeff_add, coeff_monomial, pow_eq_zero_iff] at h
    exact hc h
  · have h := congrArg (fun p : K[X] => p.coeff 64) eq
    norm_num [radicalPoly, coeff_add, coeff_monomial, pow_eq_zero_iff] at h
    exact hd h

theorem radicalPoly_degree_le (b c d : K) : (radicalPoly b c d).natDegree ≤ 64 := by
  unfold radicalPoly
  repeat' apply (natDegree_add_le _ _).trans (max_le _ _)
  all_goals exact (natDegree_monomial_le _).trans (by decide)

theorem radical_roots_le [Fintype K] [DecidableEq K] {b c d : K} (hnz : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    let s := Finset.univ.filter (fun h : K => radicalEval b c d h = 0)
    s.card ≤ 64 := by
  classical
  let P := radicalPoly b c d
  let s := Finset.univ.filter (fun h : K => radicalEval b c d h = 0)
  have hsub : s ⊆ P.roots.toFinset := by
    intro h hh
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (radicalPoly_ne_zero hnz)).mpr
    change (radicalPoly b c d).eval h = 0
    rw [eval_radicalPoly]
    exact (Finset.mem_filter.mp hh).2
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (P.card_roots'.trans (radicalPoly_degree_le b c d)))

end Ramsey544
