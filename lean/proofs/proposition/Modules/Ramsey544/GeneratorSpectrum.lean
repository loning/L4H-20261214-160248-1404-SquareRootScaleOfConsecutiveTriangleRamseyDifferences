import Ramsey544.TraceSpectrum

open scoped BigOperators

namespace Ramsey544

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [Algebra (ZMod 2) K]

private def addCurvePair (p : K × K) : Triple K :=
  momentCurve p.1 + momentCurve p.2

noncomputable def generatorFinset : Finset (Triple K) := by
  classical
  exact ((labelFinset false).product (labelFinset true)).image addCurvePair

omit [CharP K 2] in
theorem generatorFinset_mem (g : Triple K) :
    g ∈ generatorFinset ↔ alonGenerator traceTag g := by
  classical
  simp only [generatorFinset, Finset.mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, h, he⟩
    have h' := Finset.mem_product.mp h
    obtain ⟨hx,tx⟩ := (labelFinset_mem _ _).mp h'.1
    obtain ⟨hy,ty⟩ := (labelFinset_mem _ _).mp h'.2
    exact ⟨x, y, hx, hy, tx, ty, he.symm⟩
  · rintro ⟨x,y,hx,hy,tx,ty,he⟩
    exact ⟨(x,y), Finset.mem_product.mpr
      ⟨(labelFinset_mem _ _).mpr ⟨hx,tx⟩, (labelFinset_mem _ _).mpr ⟨hy,ty⟩⟩, he.symm⟩

private theorem addCurvePair_injOn :
    Set.InjOn (addCurvePair (K := K)) (((labelFinset (K := K) false).product (labelFinset true) : Finset (K×K)) : Set (K×K)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
  have ha' := Finset.mem_product.mp ha
  have hc' := Finset.mem_product.mp hc
  rcases alon_pair_unique traceTag ((labelFinset_mem _ _).mp ha'.1).2
      ((labelFinset_mem _ _).mp ha'.2).2 ((labelFinset_mem _ _).mp hc'.1).2
      ((labelFinset_mem _ _).mp hc'.2).2 he with ⟨e₁,e₂⟩
  exact Prod.ext e₁ e₂

theorem generatorFinset_card :
    (generatorFinset (K := K)).card =
      (labelFinset (K := K) false).card * (labelFinset (K := K) true).card := by
  classical
  unfold generatorFinset
  rw [Finset.card_image_of_injOn addCurvePair_injOn]
  exact Finset.card_product _ _

noncomputable def generatorCoefficient (a : Triple K) : ℝ :=
  ∑ g ∈ generatorFinset, traceCharacter a g

theorem generatorCoefficient_factor (a : Triple K) :
    generatorCoefficient a =
      (∑ x ∈ labelFinset false, traceCharacter a (momentCurve x)) *
        (∑ y ∈ labelFinset true, traceCharacter a (momentCurve y)) := by
  classical
  unfold generatorCoefficient generatorFinset
  rw [Finset.sum_image addCurvePair_injOn]
  rw [show (∑ x ∈ (labelFinset false).product (labelFinset true), traceCharacter a (addCurvePair x)) =
      ∑ x ∈ labelFinset false, ∑ y ∈ labelFinset true, traceCharacter a (addCurvePair (x,y))
    from Finset.sum_product _ _ _]
  simp only [addCurvePair, traceCharacter_add]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit [CharP K 2] in
theorem generatorCoefficient_zero :
    generatorCoefficient (K := K) 0 = (generatorFinset (K := K)).card := by
  unfold generatorCoefficient
  simp only [traceCharacter_comm 0, traceCharacter_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem generatorCoefficient_bound (odd : Odd (Module.finrank (ZMod 2) K)) (a : Triple K)
    (ha : a ≠ 0) :
    |generatorCoefficient a| ≤ 81 * (Fintype.card K : ℝ) := by
  rw [generatorCoefficient_factor, abs_mul]
  have h := mul_le_mul (traceLabels_character_bound odd a ha false)
    (traceLabels_character_bound odd a ha true) (abs_nonneg _) (by positivity)
  have hs := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card K) : 0 ≤ (Fintype.card K : ℝ))
  nlinarith only [h, hs]

theorem generatorDegree_bound (odd : Odd (Module.finrank (ZMod 2) K))
    (big : 4096 ≤ Fintype.card K) :
    ((Fintype.card K : ℝ)/4)^2 ≤ ((generatorFinset (K := K)).card : ℝ) := by
  rw [generatorFinset_card, Nat.cast_mul, pow_two]
  exact mul_le_mul (traceLabels_lower odd big false) (traceLabels_lower odd big true)
    (by positivity) (Nat.cast_nonneg _)

end Ramsey544
