import Ramsey544.QuadraticRadical

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem quadratic_character_bound (sign : K → ℝ)
    (hzero : sign 0 = 1) (hone : sign 1 = -1)
    (hadd : ∀ x y, sign (x+y) = sign x * sign y)
    (hsq : ∀ x, sign (x^2) = sign x)
    (a b c d : K) (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    |∑ x, sign (cubicBinaryEval a b c d x)| ≤ 8 * Real.sqrt (Fintype.card K) := by
  classical
  let f (x : K) := sign (cubicBinaryEval a b c d x)
  have sign_exponent2 (x : K) : sign x ^ 2 = 1 := by
    rw [pow_two, ← hadd, CharTwo.add_self_eq_zero, hzero]
  have abs_sign (x : K) : |sign x| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sign_exponent2, Real.sqrt_one]
  by_cases hrest : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0
  · let R := Finset.univ.filter (fun h : K => radicalEval b c d h = 0)
    have converged (h : K) :
        (∑ x, sign (binaryPolar b c d h x)) =
          if h ∈ R then (Fintype.card K : ℝ) else 0 := by
      simp_rw [sign_polar_eq hadd hsq b c d h]
      rw [squaring_change_of_variables (fun y => sign (radicalEval b c d h * y))]
      by_cases hr : radicalEval b c d h = 0
      · simp [R, hr, hzero]
      · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, hr, ↓reduceIte]
        exact sum_scaled_sign hadd hone hr
    have changeVar (x : K) : (∑ y, f x * f y) = ∑ h, f x * f (x+h) :=
      (Fintype.sum_equiv (Equiv.addLeft x) (fun h => f x * f (x+h)) (fun y => f x * f y)
        (fun _ => rfl)).symm
    have polarProduct (x h : K) : f x * f (x+h) = f h * sign (binaryPolar b c d h x) := by
      simp only [f, binaryPolar_add, hadd]
      rw [← mul_assoc, ← mul_assoc, ← pow_two, sign_exponent2, one_mul]
    have sq_sum : (∑ x, f x)^2 = (Fintype.card K : ℝ) * ∑ h ∈ R, f h := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum, changeVar, polarProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, converged]
      simp_rw [mul_ite, mul_zero, mul_comm (f _) (↑(Fintype.card K) : ℝ)]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have hR : (∑ h ∈ R, f h) ≤ 64 := by
      have h := radical_roots_le hrest
      have hbound : (R.card : ℝ) ≤ 64 := by exact_mod_cast h
      apply le_trans _ hbound
      have hsign (x : K) : f x ≤ 1 := by
        exact (le_abs_self _).trans (le_of_eq (abs_sign _))
      simpa using (Finset.sum_le_sum (s := R) (fun x _ => hsign x))
    have hcard : 0 ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
    have bound := mul_le_mul_of_nonneg_left hR hcard
    rw [← sq_sum] at bound
    have hsqrt : (Real.sqrt (Fintype.card K : ℝ)) ^ 2 = Fintype.card K :=
      Real.sq_sqrt hcard
    have target : |∑ x, f x| ≤ 8 * Real.sqrt (Fintype.card K) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      nlinarith only [bound, hsqrt]
    exact target
  · have ha : a ≠ 0 := hnz.resolve_right hrest
    push Not at hrest
    simp [cubicBinaryEval, hrest.1, hrest.2.1, hrest.2.2, sum_scaled_sign hadd hone ha]

end Ramsey544
