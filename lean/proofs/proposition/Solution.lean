import Target
import Deletion
import Reduction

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

theorem wishpool_solution : wishpool_target_prop :=
  frozen_target_iff_general_upper.mpr (fun S _ => maximum_area_count_le_card S)
