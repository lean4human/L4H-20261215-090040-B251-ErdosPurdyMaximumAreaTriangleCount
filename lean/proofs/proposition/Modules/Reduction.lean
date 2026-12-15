import Rectangle

theorem frozen_target_iff_general_upper :
    wishpool_target_prop ↔ ∀ P : Finset ErdosPurdyAreaPlane,
      4 ≤ P.card → erdosPurdyMaximumAreaCount P ≤ P.card := by
  constructor
  · intro h P hP
    have hn₃ : ¬ P.card < 3 := by omega
    have hnEq : P.card ≠ 3 := by omega
    simpa [hn₃,hnEq] using (h P.card).1 P rfl
  · intro h n
    by_cases hn₃ : n<3
    · simp only [if_pos hn₃]
      exact ⟨fun P hp => by simpa [hp, Nat.choose_eq_zero_of_lt hn₃] using max_area_count_le_choose P,
        max_area_count_small n hn₃⟩
    · simp only [if_neg hn₃]
      by_cases he : n=3
      · subst n
        simp only [if_pos rfl]
        exact ⟨fun P hp => by simpa [hp] using max_area_count_le_choose P, max_area_count_three⟩
      · simp only [if_neg he]
        refine ⟨fun P hp => hp ▸ h P (by omega), ?_⟩
        let k := n-4
        have hk : k+4=n := by dsimp [k]; omega
        exact ⟨rectangleCloud k, (rectangleCloud_card k).trans hk, (rectangleCloud_count_exact k).trans hk⟩
