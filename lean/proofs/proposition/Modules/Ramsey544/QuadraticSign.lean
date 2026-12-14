import Ramsey544.AlonRegularity

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

omit [CharP K 2] in theorem sum_scaled_sign {sign : K → ℝ}
    (hadd : ∀ x y, sign (x+y) = sign x * sign y)
    (hone : sign 1 = -1) {a : K} (ha : a ≠ 0) :
    (∑ x, sign (a*x)) = 0 := by
  let translate := Equiv.addRight a⁻¹
  have identity : (∑ x, sign (a*x)) = ∑ x, sign (a * (x+a⁻¹)) :=
    (Fintype.sum_equiv translate (fun x => sign (a*(x+a⁻¹))) (fun x => sign (a*x))
      (fun _ => rfl)).symm
  simp only [mul_add, mul_inv_cancel₀ ha, hadd, hone, mul_neg, mul_one,
    Finset.sum_neg_distrib] at identity
  linarith

theorem squaring_change_of_variables (F : K → ℝ) :
    (∑ x, F (x ^ 8)) = ∑ x, F x := by
  have inj2 : Function.Injective (fun x : K => x^2) := (frobenius K 2).injective
  have hpow (x : K) : ((x^2)^2)^2 = x^8 := by ring
  have hinj : Function.Injective (fun x : K => x^8) := by
    intro x y h
    change x^8 = y^8 at h
    rw [← hpow x, ← hpow y] at h
    exact inj2 (inj2 (inj2 h))
  let ex := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
  exact Fintype.sum_equiv ex _ _ (fun _ => rfl)

omit [CharP K 2] [Fintype K] in
theorem sign_power_two {sign : K → ℝ} (h : ∀ x, sign (x^2) = sign x)
    (i : ℕ) (x : K) : sign (x ^ (2^i)) = sign x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ 2, pow_mul, h, ih]

def cubicBinaryEval (a b c d x : K) : K := a*x + b*x^3 + c*x^5 + d*x^9

def binaryPolar (b c d h x : K) : K :=
  b*(h*x^2 + h^2*x) + c*(h*x^4 + h^4*x) + d*(h*x^8 + h^8*x)

omit [Fintype K] in
theorem binaryPolar_add (a b c d h x : K) :
    cubicBinaryEval a b c d (x+h) =
      cubicBinaryEval a b c d x + cubicBinaryEval a b c d h + binaryPolar b c d h x := by
  have h2 : (x+h)^2 = x^2+h^2 := by
    exact (frobenius K 2).map_add x h
  have h4 : (x+h)^4 = x^4+h^4 := by
    exact (iterateFrobenius K 2 2).map_add x h
  have h8 : (x+h)^8 = x^8+h^8 := by
    exact (iterateFrobenius K 2 3).map_add x h
  unfold cubicBinaryEval binaryPolar
  rw [show (3 : ℕ) = 2+1 by decide, show (5 : ℕ) = 4+1 by decide,
    show (9 : ℕ) = 8+1 by decide]
  simp only [pow_succ, h2, h4, h8]
  ring

def radicalEval (b c d h : K) : K :=
  b^8*h^16 + c^8*h^32 + d^8*h^64 + b^4*h^4 + c^2*h^2 + d*h

omit [CharP K 2] [Fintype K] in theorem sign_polar_eq {sign : K → ℝ}
    (hadd : ∀ x y, sign (x+y) = sign x * sign y)
    (hsq : ∀ x, sign (x^2) = sign x) (b c d h x : K) :
    sign (binaryPolar b c d h x) = sign (radicalEval b c d h * x^8) := by
  have m1 : sign (b*h*x^2) = sign (b^4*h^4*x^8) := by
    rw [← sign_power_two hsq 2 (b*h*x^2)]
    congr 1
    change (b*h*x^2)^4 = _
    ring
  have m2 : sign (c*h*x^4) = sign (c^2*h^2*x^8) := by
    rw [← hsq (c*h*x^4)]
    congr 1
    ring
  have n1 : sign (b*h^2*x) = sign (b^8*h^16*x^8) := by
    rw [← sign_power_two hsq 3 (b*h^2*x)]
    congr 1
    change (b*h^2*x)^8 = _
    ring
  have n2 : sign (c*h^4*x) = sign (c^8*h^32*x^8) := by
    rw [← sign_power_two hsq 3 (c*h^4*x)]
    congr 1
    change (c*h^4*x)^8 = _
    ring
  have n3 : sign (d*h^8*x) = sign (d^8*h^64*x^8) := by
    rw [← sign_power_two hsq 3 (d*h^8*x)]
    congr 1
    change (d*h^8*x)^8 = _
    ring
  simp only [binaryPolar, radicalEval, mul_add, add_mul, ← mul_assoc, hadd, m1,m2,n1,n2,n3]
  ring

end Ramsey544
