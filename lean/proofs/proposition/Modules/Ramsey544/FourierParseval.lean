import Ramsey544.GeneratorSpectrum

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]

theorem traceCharacter_sum [DecidableEq K] (odd : Odd (Module.finrank (ZMod 2) K)) (v : Triple K) :
    (∑ a : Triple K, traceCharacter a v) =
      if v = 0 then (Fintype.card K : ℝ)^3 else 0 := by
  classical
  let coeff (c : K) : ℝ := ∑ x : K, traceSign (c*x)
  have hcoeff {c : K} (hc : c ≠ 0) : coeff c = 0 :=
    sum_scaled_sign traceSign_add (traceSign_one_of_odd odd) hc
  by_cases hzero : v = 0
  · subst v
    simp [traceCharacter_zero, Fintype.card_prod]
    ring
  · have product : (∑ a : Triple K, traceCharacter a v) =
        coeff v.1 * coeff v.2.1 * coeff v.2.2 := by
      simp only [traceCharacter, tripleDot, traceSign_add, Fintype.sum_prod_type, coeff]
      calc
        _ = ∑ a : K, ∑ b : K, traceSign (v.1*a) * traceSign (v.2.1*b) *
            (∑ c : K, traceSign (v.2.2*c)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          simp only [mul_comm a, mul_comm b]
          apply Finset.sum_congr rfl
          intro c _
          rw [mul_comm c]
        _ = _ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [product]
    simp only [hzero, ↓reduceIte]
    have h : v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
      by_contra! h
      exact hzero (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    rcases h with h | h | h <;> simp [hcoeff h]

omit [Fintype K] [Algebra (ZMod 2) K] in
theorem triple_add_eq_zero_iff (x y : Triple K) : x + y = 0 ↔ x = y := by
  have hh (x : Triple K) : x+x = 0 :=
    Prod.ext (CharTwo.add_self_eq_zero x.1)
      (Prod.ext (CharTwo.add_self_eq_zero x.2.1) (CharTwo.add_self_eq_zero x.2.2))
  constructor
  · intro h
    calc
      x = (x+y)+y := by rw [add_assoc, hh, add_zero]
      _ = y := by rw [h, zero_add]
  · intro h
    rw [h, hh]

noncomputable def subsetCoefficient (T : Finset (Triple K)) (a : Triple K) : ℝ :=
  ∑ x ∈ T, traceCharacter a x

omit [CharP K 2] [Fintype K] in
theorem subsetCoefficient_zero (T : Finset (Triple K)) :
    subsetCoefficient T 0 = (T.card : ℝ) := by
  unfold subsetCoefficient
  simp only [traceCharacter_comm 0, traceCharacter_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

omit [CharP K 2] [Fintype K] in
theorem subsetCoefficient_sq (T : Finset (Triple K)) (a : Triple K) :
    (subsetCoefficient T a)^2 = ∑ x ∈ T, ∑ y ∈ T, traceCharacter a (x+y) := by
  rw [pow_two]
  unfold subsetCoefficient
  simp only [Finset.sum_mul, Finset.mul_sum, traceCharacter_add]
  exact Finset.sum_comm

theorem trace_parseval (odd : Odd (Module.finrank (ZMod 2) K)) (T : Finset (Triple K)) :
    (∑ a : Triple K, (subsetCoefficient T a)^2) = (Fintype.card K : ℝ)^3 * T.card := by
  classical
  simp only [subsetCoefficient_sq]
  rw [Finset.sum_comm]
  have item (x : Triple K) (hx : x ∈ T) :
      (∑ a : Triple K, ∑ y ∈ T, traceCharacter a (x+y)) = (Fintype.card K : ℝ)^3 := by
    rw [Finset.sum_comm]
    simp only [traceCharacter_sum odd, triple_add_eq_zero_iff, Finset.sum_ite_eq, hx, ↓reduceIte]
  calc
    _ = ∑ _x ∈ T, (Fintype.card K : ℝ)^3 := Finset.sum_congr rfl item
    _ = _ := by simp [mul_comm]

end Ramsey544
