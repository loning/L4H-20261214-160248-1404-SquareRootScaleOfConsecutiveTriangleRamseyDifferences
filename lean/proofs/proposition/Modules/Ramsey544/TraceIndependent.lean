import Ramsey544.FourierParseval

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]

theorem independent_fourier_correlation (odd : Odd (Module.finrank (ZMod 2) K))
    (T : Finset (Triple K)) (hI : (alonGraph (K := K) traceTag)ᶜ.IsClique (T : Set (Triple K))) :
    (∑ a : Triple K, generatorCoefficient a * (subsetCoefficient T a)^2) = 0 := by
  classical
  have no (x y : Triple K) (hx : x ∈ T) (hy : y ∈ T) (g : Triple K) (hg : g ∈ generatorFinset) :
      g + (x+y) ≠ 0 := by
    intro h
    have e := (triple_add_eq_zero_iff _ _).mp h
    have hgen := (generatorFinset_mem _).mp hg
    by_cases pe : x = y
    · have hxy := (triple_add_eq_zero_iff _ _).mpr pe
      exact (alonGenerator_nonzero hgen) (e.trans hxy)
    · have hn := (hI hx hy pe).2
      change ¬ alonGenerator traceTag (x+y) at hn
      exact hn (e ▸ hgen)
  simp only [subsetCoefficient_sq, generatorCoefficient]
  calc
    _ = ∑ a : Triple K, ∑ x ∈ T, ∑ y ∈ T, ∑ g ∈ generatorFinset,
          traceCharacter a (g+(x+y)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [traceCharacter_add, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y hy
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro g hg
      simp only [traceCharacter_sum odd, no x y hx hy g hg, ↓reduceIte]

theorem trace_independent_size (odd : Odd (Module.finrank (ZMod 2) K))
    (large : 4096 ≤ Fintype.card K)
    (T : Finset (Triple K)) (hI : (alonGraph (K := K) traceTag)ᶜ.IsClique (T : Set (Triple K))) :
    (T.card : ℝ) ≤ 1296 * (Fintype.card K : ℝ)^2 := by
  classical
  let q : ℝ := Fintype.card K
  let d : ℝ := (generatorFinset (K := K)).card
  let s : ℝ := T.card
  let R := (Finset.univ : Finset (Triple K)).erase 0
  have q0 : 0 < q := by
    dsimp only [q]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have dd : (q/4)^2 ≤ d := generatorDegree_bound odd large
  have s0 : 0 ≤ s := by positivity
  have sR : (∑ a ∈ R, (subsetCoefficient T a)^2) ≤ q^3 * s := by
    rw [← trace_parseval odd T]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) (fun x _ _ => sq_nonneg _)
  have hspec :
      (∑ a ∈ R, (-81*q) * (subsetCoefficient T a)^2) ≤
        ∑ a ∈ R, generatorCoefficient a * (subsetCoefficient T a)^2 := by
    apply Finset.sum_le_sum
    intro a ha
    have hz : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hlow := (abs_le.mp (generatorCoefficient_bound odd a hz)).1
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have zer := Finset.sum_erase_add Finset.univ
    (fun a : Triple K => generatorCoefficient a * (subsetCoefficient T a)^2) (Finset.mem_univ 0)
  change (∑ a ∈ R, generatorCoefficient a * (subsetCoefficient T a)^2) +
      generatorCoefficient (K := K) 0 * (subsetCoefficient T 0)^2 = _ at zer
  rw [independent_fourier_correlation odd T hI, generatorCoefficient_zero, subsetCoefficient_zero] at zer
  rw [← Finset.mul_sum] at hspec
  have hspec' := mul_le_mul_of_nonneg_left sR (show 0 ≤ 81*q by positivity)
  have hprod : d * s^2 ≤ (81*q) * (q^3*s) := by
    dsimp only [d,s]
    linarith only [hspec, hspec', zer]
  by_cases sz : s = 0
  · change s ≤ 1296*q^2
    rw [sz]
    positivity
  · have sp : 0 < s := lt_of_le_of_ne s0 (Ne.symm sz)
    have h := mul_le_mul_of_nonneg_right dd (sq_nonneg s)
    have hc : s * (q^2*s) ≤ s * (q^2*(1296*q^2)) := by
      nlinarith only [h.trans hprod]
    have hsmall := le_of_mul_le_mul_left hc sp
    have hfinal := le_of_mul_le_mul_left hsmall (pow_pos q0 2)
    exact hfinal

end Ramsey544
