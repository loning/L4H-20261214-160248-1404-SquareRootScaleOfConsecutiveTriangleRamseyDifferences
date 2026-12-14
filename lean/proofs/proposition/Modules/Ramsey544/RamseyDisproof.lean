import Ramsey544.TraceIndependent

noncomputable section

namespace Ramsey544

open SimpleGraph

private theorem lower_of_field (K : Type*) [Field K] [CharP K 2] [Fintype K]
    [Algebra (ZMod 2) K]
    (odd : Odd (Module.finrank (ZMod 2) K))
    (large : 4096 ≤ Fintype.card K) :
    Fintype.card K ^ 3 < E544RamseyNumber (1297 * Fintype.card K ^ 2) := by
  classical
  let q := Fintype.card K
  let k := 1297 * q ^ 2
  let e : Fin (q ^ 3) ≃ Triple K :=
    (Fintype.equivFinOfCardEq (by
      rw [show Fintype.card (Triple K) = q * (q * q) by simp [Triple, q]]
      ring)).symm
  let G := alonGraph (K := K) traceTag
  let H := G.comap e
  have hG₃ : G.CliqueFree 3 := alonGraph_triangle_free traceTag
  have hGₖ : Gᶜ.CliqueFree k := by
    intro T hT
    have hz := trace_independent_size odd large T hT.isClique
    rw [hT.card_eq] at hz
    have hq : 0 < (q : ℝ) := by
      exact_mod_cast (show 0 < q from Fintype.card_pos)
    change (k : ℝ) ≤ 1296 * (q : ℝ) ^ 2 at hz
    push_cast [k] at hz
    nlinarith only [hz, sq_pos_of_pos hq]
  have hc : Hᶜ = Gᶜ.comap e := by
    ext a b
    change (a ≠ b ∧ ¬ G.Adj (e a) (e b)) ↔ (e a ≠ e b ∧ ¬ G.Adj (e a) (e b))
    simp only [e.injective.ne_iff]
  have hH : H.IsContained G := ⟨(Embedding.comap e.toEmbedding G).toCopy⟩
  have hHc : Hᶜ.IsContained Gᶜ := hc ▸ ⟨(Embedding.comap e.toEmbedding Gᶜ).toCopy⟩
  apply strict_ramsey_lower_of_witness H
  · by_contra! hh
    exact (((not_cliqueFree_iff_top_isContained 3).mp hh).trans hH).not_cliqueFree hG₃
  · by_contra! hh
    exact (((not_cliqueFree_iff_top_isContained k).mp hh).trans hHc).not_cliqueFree hGₖ

private theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2 : ℕ) ^ n := by positivity
    omega

theorem ramsey_growth (N : ℕ) :
    ∃ k ≥ N, 1 / (1297 : ℝ)^2 * (k : ℝ) * Real.sqrt k ≤ E544RamseyNumber k := by
  let m := 2 * N + 13
  let : Fact ((2 : ℕ).Prime) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  let q := Fintype.card K
  let k := 1297 * q ^ 2
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hq : q = 2 ^ m := by
    rw [← GaloisField.card 2 m hm]
    exact Nat.card_eq_fintype_card.symm
  have hodd : Odd (Module.finrank (ZMod 2) K) := by
    change Odd (Module.finrank (ZMod 2) (GaloisField 2 m))
    rw [GaloisField.finrank 2 hm]
    exact ⟨N + 6, by dsimp [m]; omega⟩
  have hlarge : 4096 ≤ q := by
    rw [hq]
    change (2 : ℕ) ^ 12 ≤ 2 ^ m
    apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    dsimp [m]
    omega
  have hnq : N ≤ q := by
    rw [hq]
    exact le_trans (by dsimp [m]; omega) (le_two_pow m)
  have hqk : q ≤ k := by
    dsimp [k]
    exact le_trans (Nat.le_pow (by decide)) (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨k, hnq.trans hqk, ?_⟩
  have hbound : q ^ 3 < E544RamseyNumber k := lower_of_field K hodd hlarge
  have hp : 0 ≤ (q : ℝ) := by positivity
  have hs : Real.sqrt (1297 : ℝ) ≤ 1297 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have hk : (k : ℝ) = 1297 * (q : ℝ) ^ 2 := by simp [k]
  have hsk : Real.sqrt (k : ℝ) = Real.sqrt 1297 * (q : ℝ) := by
    rw [hk, Real.sqrt_mul (by norm_num), Real.sqrt_sq hp]
  calc
    1 / (1297 : ℝ)^2 * (k : ℝ) * Real.sqrt ↑k
        ≤ 1 / (1297 : ℝ)^2 * (1297 * (q : ℝ)^2) * (1297 * (q : ℝ)) := by
      rw [hsk, hk]
      gcongr
    _ = (q : ℝ)^3 := by ring
    _ ≤ E544RamseyNumber k := by exact_mod_cast hbound.le

end Ramsey544
