import Mathlib

open Filter
open scoped BigOperators Topology

private theorem eventual_growth_bound_of_small_sqrt_gaps (f : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => (f (n+1)-f n) / Real.sqrt n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, f n ≤ f N + ε * (n : ℝ) * Real.sqrt n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε he)
  let N := max N₀ 1
  refine ⟨N, ?_⟩
  intro n hn
  have hb (i : ℕ) (hi : i ∈ Finset.Ico N n) : f (i+1) - f i ≤ ε * Real.sqrt n := by
    obtain ⟨hNi, hin⟩ := Finset.mem_Ico.mp hi
    have hN : N₀ ≤ N := le_max_left _ _
    have hip : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i from lt_of_lt_of_le (by decide) ((le_max_right N₀ 1).trans hNi))
    have hip' := Real.sqrt_pos.mpr hip
    have hl := hN₀ i (hN.trans hNi)
    rw [Real.dist_eq, sub_zero] at hl
    have hquot : (f (i+1)-f i) / Real.sqrt i < ε := (le_abs_self _).trans_lt hl
    have hgap := (div_lt_iff₀ hip').mp hquot
    have his : Real.sqrt i ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast hin.le)
    exact hgap.le.trans (mul_le_mul_of_nonneg_left his he.le)
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_Ico_sub f hn, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hs
  have hcard : ((n-N : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.sub_le n N
  have hnonneg : 0 ≤ ε * Real.sqrt n := mul_nonneg he.le (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hcard hnonneg
  nlinarith only [hs, hmul]

theorem Ramsey544.sqrt_gap_limit_false_of_growth_subsequence (f : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ N : ℕ, ∃ n ≥ N, c * (n : ℝ) * Real.sqrt n ≤ f n) :
    ¬ Tendsto (fun n : ℕ => (f (n+1)-f n) / Real.sqrt n) atTop (𝓝 0) := by
  intro h
  have hc2 : 0 < c/2 := by positivity
  obtain ⟨N, hN⟩ := eventual_growth_bound_of_small_sqrt_gaps f h hc2
  obtain ⟨M, hM⟩ := exists_nat_gt (f N / (c/2))
  obtain ⟨n, hn, hgn⟩ := hg (max N (max 1 M))
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hMn : M ≤ n := (le_max_right 1 M).trans ((le_max_right N _).trans hn)
  have hn1 : 1 ≤ n := (le_max_left 1 M).trans ((le_max_right N _).trans hn)
  have hn1R : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hMnR : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hroot : 1 ≤ Real.sqrt n := by
    have e := Real.sqrt_le_sqrt hn1R
    simpa using e
  have hbig : f N < c / 2 * (n : ℝ) * Real.sqrt n := by
    have hfN : f N < (M : ℝ) * (c/2) := (div_lt_iff₀ hc2).mp hM
    have hfN' := hfN.trans_le (mul_le_mul_of_nonneg_right hMnR hc2.le)
    have hpos : 0 ≤ (n : ℝ) * (c/2) := mul_nonneg (Nat.cast_nonneg _) hc2.le
    nlinarith only [hfN', mul_le_mul_of_nonneg_left hroot hpos]
  linarith only [hN n hNn, hgn, hbig]
