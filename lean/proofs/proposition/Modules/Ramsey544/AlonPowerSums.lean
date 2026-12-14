import Ramsey544.RamseyWitness

open scoped BigOperators

namespace Ramsey544

private theorem frobenius_powerSum {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (x : Fin m → K) (r : ℕ) :
    (∑ j, x j ^ r) ^ 2 = ∑ j, x j ^ (2*r) := by
  calc
    _ = ∑ j, (x j ^ r) ^ 2 := map_sum (frobenius K 2) _ _
    _ = _ := by simp only [← pow_mul, mul_comm r 2]

theorem nonzero_distinct_six_powerSums {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (hm : m ≤ 6) (x : Fin m → K) (hinj : Function.Injective x)
    (hnz : ∀ j, x j ≠ 0)
    (h1 : (∑ j, x j) = 0)
    (h3 : (∑ j, x j ^ 3) = 0)
    (h5 : (∑ j, x j ^ 5) = 0) :
    m = 0 := by
  have h2 : (∑ j, x j ^ 2) = 0 := by
    simpa [h1] using (frobenius_powerSum x 1).symm
  have h4 : (∑ j, x j ^ 4) = 0 := by
    simpa [h2] using (frobenius_powerSum x 2).symm
  have h6 : (∑ j, x j ^ 6) = 0 := by
    simpa [h3] using (frobenius_powerSum x 3).symm
  have hv : Matrix.mulVec (Matrix.vandermonde x).transpose x = 0 := by
    ext i
    change (∑ j, (x j) ^ i.val * x j) = 0
    simp only [← pow_succ]
    have hi : i.val + 1 = 1 ∨ i.val + 1 = 2 ∨ i.val + 1 = 3 ∨
        i.val + 1 = 4 ∨ i.val + 1 = 5 ∨ i.val + 1 = 6 := by
      have he := i.isLt
      omega
    rcases hi with he | he | he | he | he | he
    · simpa only [he, pow_one] using h1
    · simpa only [he] using h2
    · simpa only [he] using h3
    · simpa only [he] using h4
    · simpa only [he] using h5
    · simpa only [he] using h6
  have hd : ((Matrix.vandermonde x).transpose).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have zero : x = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd hv
  by_contra! h
  have hi : 0 < m := Nat.pos_of_ne_zero h
  exact hnz ⟨0, hi⟩ (congrFun zero _)

end Ramsey544
