import Ramsey544.TraceSign

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]

noncomputable def traceTag (x : K) : Bool := decide (Algebra.trace (ZMod 2) K (x^9) ≠ 0)

omit [CharP K 2] [Fintype K] in
theorem traceTag_sign (x : K) :
    traceSign (x^9) = if traceTag x = false then 1 else -1 := by
  by_cases h : Algebra.trace (ZMod 2) K (x^9) = 0 <;> simp [traceTag, traceSign, zmodSign, h]

noncomputable def labelFinset (side : Bool) : Finset K := by
  classical
  exact (Finset.univ.erase 0).filter fun x => traceTag x = side

omit [CharP K 2] in
theorem labelFinset_mem (x : K) (side : Bool) :
    x ∈ labelFinset side ↔ x ≠ 0 ∧ traceTag x = side := by
  classical
  simp [labelFinset]

omit [CharP K 2] in theorem traceLabels_card (side : Bool) :
    Nat.card (alonLabels (K := K) traceTag side) = (labelFinset (K := K) side).card := by
  classical
  let e : alonLabels (K := K) traceTag side ≃ ↥(labelFinset (K := K) side) :=
    { toFun := fun x => ⟨x.val, (labelFinset_mem _ _).mpr x.property⟩
      invFun := fun x => ⟨x.val, (labelFinset_mem _ _).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [CharP K 2] in theorem sum_traceLabels {f : K → ℝ} :
    (∑ x ∈ labelFinset false, f x) + (∑ x ∈ labelFinset true, f x) =
      (∑ x, f x) - f 0 ∧
    (∑ x ∈ labelFinset false, f x) - (∑ x ∈ labelFinset true, f x) =
      (∑ x, f x * traceSign (x^9)) - f 0 := by
  classical
  let S := (Finset.univ : Finset K).erase 0
  have h₀ : traceSign ((0 : K)^9) = 1 := by simp [traceSign_zero]
  have get (g : K → ℝ) : (∑ x ∈ S, g x) = (∑ x, g x) - g 0 :=
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ g (Finset.mem_univ (0 : K)))
  unfold labelFinset
  change
    ((∑ x ∈ S with traceTag x = false, f x) + (∑ x ∈ S with traceTag x = true, f x) = _) ∧
    ((∑ x ∈ S with traceTag x = false, f x) - (∑ x ∈ S with traceTag x = true, f x) = _)
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  constructor
  · rw [← get f]
    apply Finset.sum_congr rfl
    intro x _
    cases traceTag x <;> simp
  · have h := get (fun x => f x * traceSign (x^9))
    simp only [h₀, mul_one] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    rw [traceTag_sign]
    cases traceTag x <;> simp

theorem traceLabels_lower (hodd : Odd (Module.finrank (ZMod 2) K))
    (hbig : 4096 ≤ Fintype.card K) (side : Bool) :
    (Fintype.card K : ℝ) / 4 ≤ ((labelFinset (K := K) side).card : ℝ) := by
  have h := sum_traceLabels (f := fun _ : K => (1 : ℝ))
  let q : ℝ := Fintype.card K
  let A : ℝ := (labelFinset (K := K) false).card
  let B : ℝ := (labelFinset (K := K) true).card
  have hs : A+B = q-1 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using h.1
  have hd : A-B = (∑ x : K, traceSign (x^9)) - 1 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using h.2
  have hW := quadratic_character_bound (K := K) traceSign traceSign_zero
    (traceSign_one_of_odd hodd) traceSign_add traceSign_sq 0 0 0 1 (Or.inr (Or.inr (Or.inr one_ne_zero)))
  have hsum : |∑ x : K, traceSign (x^9)| ≤ 8 * Real.sqrt q := by
    simpa [cubicBinaryEval, q] using hW
  have hbig' : 4096 ≤ q := by
    dsimp only [q]
    exact_mod_cast hbig
  have hroot : 64 ≤ Real.sqrt q := by
    have e := Real.sqrt_le_sqrt hbig'
    norm_num at e
    have eq : Real.sqrt (4096 : ℝ) = 64 := by
      rw [show (4096 : ℝ) = 64^2 by norm_num, Real.sqrt_sq (by positivity)]
    exact eq ▸ e
  have hcost : 8 * Real.sqrt q + 2 ≤ q/2 := by
    have e := mul_nonneg (sub_nonneg.mpr hroot) (Real.sqrt_nonneg q)
    have hq0 : 0 ≤ q := by positivity
    nlinarith only [e, hroot, Real.sq_sqrt hq0]
  have hw := abs_le.mp hsum
  cases side
  · change q/4 ≤ A
    linarith
  · change q/4 ≤ B
    linarith

end Ramsey544
