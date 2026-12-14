import Target

open SimpleGraph

namespace Ramsey544

theorem independent_in_triangle_free {V : Type*} (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (k : ℕ) :
    ∀ s : Finset V, k ^ 2 ≤ s.card → ∃ t ⊆ s, Gᶜ.IsNClique k t := by
  classical
  induction k with
  | zero =>
    intro s _
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ k ih =>
    intro s hs
    have spos : 0 < s.card := (by positivity : 0 < (k + 1)^2).trans_le hs
    obtain ⟨v, hv⟩ := Finset.card_pos.mp spos
    let A := s.filter fun x => G.Adj v x
    let B := (s.erase v).filter fun x => ¬ G.Adj v x
    by_cases hA : k + 1 ≤ A.card
    · obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq hA
      refine ⟨t, ht.trans (Finset.filter_subset ..), ⟨?_, hcard⟩⟩
      intro x hx y hy hxy
      have hvx := (Finset.mem_filter.mp (ht hx)).2
      have hvy := (Finset.mem_filter.mp (ht hy)).2
      refine ⟨hxy, fun h => ?_⟩
      exact hfree {v, x, y} (is3Clique_triple_iff.mpr ⟨hvx, hvy, h⟩)
    · have hcount : A.card + B.card = s.card - 1 := by
        have eq : (s.erase v).filter (fun x => G.Adj v x) = A := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, A]
          exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
        have count := Finset.card_filter_add_card_filter_not (s := s.erase v) (G.Adj v)
        simpa only [eq, B, Finset.card_erase_of_mem hv] using count
      have enough : k ^ 2 ≤ B.card := by
        have hg : k ^ 2 + k + 1 ≤ (k+1)^2 := by nlinarith
        omega
      obtain ⟨t, ht, htclique, htcard⟩ := ih B enough
      have info (x : V) (hx : x ∈ t) : x ≠ v ∧ x ∈ s ∧ ¬ G.Adj v x := by
        have h := Finset.mem_filter.mp (ht hx)
        exact ⟨(Finset.mem_erase.mp h.1).1, (Finset.mem_erase.mp h.1).2, h.2⟩
      have v_not : v ∉ t := fun h => (info v h).1 rfl
      refine ⟨insert v t, ?_, ⟨?_, ?_⟩⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (info x hx).2.1
      · rw [Finset.coe_insert]

        apply (isClique_insert_of_notMem v_not).mpr
        exact ⟨htclique, fun x hx => ⟨(info x hx).1.symm, (info x hx).2.2⟩⟩
      · simp [Finset.card_insert_of_notMem v_not, htcard]

def Forces (k n : ℕ) : Prop :=
    ∀ G : SimpleGraph (Fin n), (completeGraph (Fin 3)).IsContained G ∨
      (completeGraph (Fin k)).IsContained Gᶜ

theorem forces_square (k : ℕ) : Forces k (k^2) := by
  intro G
  by_cases h : G.CliqueFree 3
  · obtain ⟨t, _, ht⟩ := independent_in_triangle_free G h k Finset.univ
      (by simp : k^2 ≤ (Finset.univ : Finset (Fin (k^2))).card)
    exact Or.inr ((not_cliqueFree_iff_top_isContained k).mp ht.not_cliqueFree)
  · exact Or.inl ((not_cliqueFree_iff_top_isContained 3).mp h)

theorem forces_mono {k n m : ℕ} (hnm : n ≤ m) (h : Forces k n) : Forces k m := by
  intro G
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  have compl : Hᶜ = Gᶜ.comap e := by
    ext a b
    change (a ≠ b ∧ ¬ G.Adj (e a) (e b)) ↔ (e a ≠ e b ∧ ¬ G.Adj (e a) (e b))
    simp only [e.injective.ne_iff]
  have ef : H.IsContained G := ⟨(Embedding.comap e G).toCopy⟩
  have ec : Hᶜ.IsContained Gᶜ := compl ▸ ⟨(Embedding.comap e Gᶜ).toCopy⟩
  exact (h H).imp (·.trans ef) (·.trans ec)

theorem strict_ramsey_lower_of_witness {k n : ℕ}
    (G : SimpleGraph (Fin n)) (h₁ : G.CliqueFree 3) (h₂ : Gᶜ.CliqueFree k) :
    n < E544RamseyNumber k := by
  have boundExists : {n | Forces k n}.Nonempty := ⟨k^2, forces_square k⟩
  have hf : Forces k (E544RamseyNumber k) := Nat.sInf_mem boundExists
  by_contra! H
  rcases forces_mono H hf G with h | h
  · exact h.not_cliqueFree h₁
  · exact h.not_cliqueFree h₂

end Ramsey544
