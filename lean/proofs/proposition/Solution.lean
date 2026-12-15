import Target
import Deletion
import Rectangle

theorem maximum_area_count_le_card (S : Finset ErdosPurdyAreaPlane) :
    erdosPurdyMaximumAreaCount S ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hext : ∀ x ∈ S, x ∉ convexHull ℝ (↑(S.erase x) : Set ErdosPurdyAreaPlane)
    · exact area_count_of_only_extreme_points S hext
    · push Not at hext
      obtain ⟨x,hxS,hx⟩ := hext
      by_cases countZero : erdosPurdyMaximumAreaCount S = 0
      · rw [countZero]
        exact Nat.zero_le _
      · have hne : (((S.powersetCard 3).filter (fun T =>
            ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, 0 < erdosPurdyTwiceArea a b c ∧
              ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
                erdosPurdyTwiceArea u v w ≤ erdosPurdyTwiceArea a b c))).Nonempty := by
          exact Finset.card_pos.mp (Nat.pos_of_ne_zero countZero)
        obtain ⟨T,hT⟩ := hne
        obtain ⟨hP,a,ha,b,hb,c,hc,hM,hmax⟩ := Finset.mem_filter.mp hT
        have hsub := (Finset.mem_powersetCard.mp hP).1
        have hrem := nonextreme_vertex_removal S x hxS hx (erdosPurdyTwiceArea a b c) hM hmax
          ⟨a,hsub ha,b,hsub hb,c,hsub hc,rfl⟩
        have hsmall := ih (S.erase x) (Finset.erase_ssubset hxS)
        have hcard := Finset.card_erase_of_mem hxS
        have hpos := Finset.card_pos.mpr ⟨x,hxS⟩
        omega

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

theorem wishpool_solution : wishpool_target_prop :=
  frozen_target_iff_general_upper.mpr (fun S _ => maximum_area_count_le_card S)
