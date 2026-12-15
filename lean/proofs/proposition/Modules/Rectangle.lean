import Mathlib
import Target

def areaPoint (x y : ℝ) : ErdosPurdyAreaPlane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

@[simp] theorem areaPoint_zero (x y : ℝ) : areaPoint x y 0 = x := by
  simp [areaPoint]

@[simp] theorem areaPoint_one (x y : ℝ) : areaPoint x y 1 = y := by
  simp [areaPoint]

theorem twice_area_rectangle_bound (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx₁ : x₁ ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Icc 0 1) (hx₃ : x₃ ∈ Set.Icc 0 1)
    (hy₁ : y₁ = 0 ∨ y₁ = 1) (hy₂ : y₂ = 0 ∨ y₂ = 1) (hy₃ : y₃ = 0 ∨ y₃ = 1) :
    erdosPurdyTwiceArea (areaPoint x₁ y₁) (areaPoint x₂ y₂) (areaPoint x₃ y₃) ≤ 1 := by
  rw [erdosPurdyTwiceArea, areaPoint_zero, areaPoint_zero, areaPoint_zero,
    areaPoint_one, areaPoint_one, areaPoint_one, abs_le]
  obtain ⟨hx₁a,hx₁b⟩ := hx₁
  obtain ⟨hx₂a,hx₂b⟩ := hx₂
  obtain ⟨hx₃a,hx₃b⟩ := hx₃
  rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;> rcases hy₃ with rfl | rfl <;>
    constructor <;> nlinarith

@[simp] theorem rectangle_top_base_area (x : ℝ) :
    erdosPurdyTwiceArea (areaPoint 0 1) (areaPoint 1 1) (areaPoint x 0) = 1 := by
  norm_num [erdosPurdyTwiceArea]

@[simp] theorem rectangle_bottom_base_area (x : ℝ) :
    erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint 1 0) (areaPoint x 1) = 1 := by
  norm_num [erdosPurdyTwiceArea]


noncomputable def rectangleBottomX (k i : ℕ) : ℝ := (i : ℝ) / ((k : ℝ) + 1)

theorem areaPoint_injective_left (y : ℝ) : Function.Injective (fun x => areaPoint x y) := by
  intro a b h
  simpa using congrArg (fun p : ErdosPurdyAreaPlane => p 0) h

noncomputable def rectangleBottom (k : ℕ) : Finset ErdosPurdyAreaPlane :=
  (Finset.range (k+2)).map
    ⟨fun i : ℕ => areaPoint (rectangleBottomX k i) 0, by
      intro i j h
      have hh := areaPoint_injective_left 0 h
      have hd : (k : ℝ) + 1 ≠ 0 := by positivity
      have h' := (div_left_inj' hd).mp hh
      exact_mod_cast h'⟩

noncomputable def rectangleTop : Finset ErdosPurdyAreaPlane := {areaPoint 0 1, areaPoint 1 1}

noncomputable def rectangleCloud (k : ℕ) : Finset ErdosPurdyAreaPlane :=
  rectangleBottom k ∪ rectangleTop

theorem rectangleBottom_coord {k : ℕ} {p : ErdosPurdyAreaPlane} (hp : p ∈ rectangleBottom k) :
    p 0 ∈ Set.Icc 0 1 ∧ p 1 = 0 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  have hi' : i ≤ k+1 := by have := Finset.mem_range.mp hi; omega
  change rectangleBottomX k i ∈ Set.Icc 0 1 ∧ areaPoint (rectangleBottomX k i) 0 1 = 0
  simp only [areaPoint_one, and_true]
  exact ⟨by unfold rectangleBottomX; positivity, by
    unfold rectangleBottomX
    apply (div_le_iff₀ (by positivity)).2
    simpa using (show (i : ℝ) ≤ ((k+1 : ℕ) : ℝ) by exact_mod_cast hi')⟩

theorem rectangleBottom_endpoints (k : ℕ) :
    areaPoint 0 0 ∈ rectangleBottom k ∧ areaPoint 1 0 ∈ rectangleBottom k := by
  constructor
  · exact Finset.mem_map.mpr ⟨0, by simp, by simp [rectangleBottomX]⟩
  · refine Finset.mem_map.mpr ⟨k+1,by simp,?_⟩
    change areaPoint (rectangleBottomX k (k+1)) 0 = areaPoint 1 0
    have h : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp [rectangleBottomX,h]

theorem rectangleTop_coord {p : ErdosPurdyAreaPlane} (hp : p ∈ rectangleTop) :
    p 0 ∈ Set.Icc 0 1 ∧ p 1 = 1 := by
  classical
  simp only [rectangleTop, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num

theorem rectangle_rows_disjoint (k : ℕ) :
    Disjoint (rectangleBottom k) rectangleTop := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have h0 := (rectangleBottom_coord hp).2
  have h1 := (rectangleTop_coord hq).2
  linarith

theorem rectangleCloud_card (k : ℕ) : (rectangleCloud k).card = k+4 := by
  classical
  have hne : areaPoint 0 1 ≠ areaPoint 1 1 := by
    intro h
    have hh := areaPoint_injective_left 1 h
    norm_num at hh
  have ht : rectangleTop.card = 2 := by
    rw [rectangleTop, Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton]
  rw [rectangleCloud,Finset.card_union_of_disjoint (rectangle_rows_disjoint k),ht]
  simp [rectangleBottom]

theorem areaPoint_eta (p : ErdosPurdyAreaPlane) : areaPoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

theorem rectangleCloud_area_bound (k : ℕ) :
    ∀ a ∈ rectangleCloud k, ∀ b ∈ rectangleCloud k, ∀ c ∈ rectangleCloud k,
      erdosPurdyTwiceArea a b c ≤ 1 := by
  have hc {p : ErdosPurdyAreaPlane} (hp : p ∈ rectangleCloud k) :
      p 0 ∈ Set.Icc 0 1 ∧ (p 1 = 0 ∨ p 1 = 1) := by
    rcases Finset.mem_union.mp hp with hb | ht
    · exact ⟨(rectangleBottom_coord hb).1, Or.inl (rectangleBottom_coord hb).2⟩
    · exact ⟨(rectangleTop_coord ht).1, Or.inr (rectangleTop_coord ht).2⟩
  intro a ha b hb c hcc
  have h := twice_area_rectangle_bound (a 0) (b 0) (c 0) (a 1) (b 1) (c 1)
    (hc ha).1 (hc hb).1 (hc hcc).1 (hc ha).2 (hc hb).2 (hc hcc).2
  simpa only [areaPoint_eta] using h


theorem max_triangles_of_cloud (k : ℕ) :
    k+4 ≤ erdosPurdyMaximumAreaCount (rectangleCloud k) := by
  classical
  let b₀ := areaPoint 0 0
  let b₁ := areaPoint 1 0
  let t₀ := areaPoint 0 1
  let t₁ := areaPoint 1 1
  have hb₀ : b₀ ∈ rectangleBottom k := (rectangleBottom_endpoints k).1
  have hb₁ : b₁ ∈ rectangleBottom k := (rectangleBottom_endpoints k).2
  have ht₀ : t₀ ∈ rectangleTop := by simp [rectangleTop,t₀,t₁]
  have ht₁ : t₁ ∈ rectangleTop := by simp [rectangleTop,t₀,t₁]
  have hbne : b₀ ≠ b₁ := by
    intro h
    have hh := areaPoint_injective_left 0 h
    norm_num at hh
  have htne : t₀ ≠ t₁ := by
    intro h
    have hh := areaPoint_injective_left 1 h
    norm_num at hh
  have disj := Finset.disjoint_left.mp (rectangle_rows_disjoint k)
  let up := fun p : ErdosPurdyAreaPlane => ({t₀,t₁,p} : Finset ErdosPurdyAreaPlane)
  let down := fun p : ErdosPurdyAreaPlane => ({b₀,b₁,p} : Finset ErdosPurdyAreaPlane)
  have hu : Set.InjOn up ↑(rectangleBottom k) := by
    intro p hp q hq he
    have hm : p ∈ up q := he ▸ (by simp [up])
    have h := disj hp
    simpa [up, (show p ≠ t₀ from fun eq => h (eq ▸ ht₀)),
      (show p ≠ t₁ from fun eq => h (eq ▸ ht₁))] using hm
  have hd : Set.InjOn down ↑rectangleTop := by
    intro p hp q hq he
    have hm : p ∈ down q := he ▸ (by simp [down])
    have h₀ : p ≠ b₀ := fun eq => disj hb₀ (eq ▸ hp)
    have h₁ : p ≠ b₁ := fun eq => disj hb₁ (eq ▸ hp)
    simpa [down,h₀,h₁] using hm
  have hfamilies : Disjoint ((rectangleBottom k).image up) (rectangleTop.image down) := by
    apply Finset.disjoint_left.mpr
    intro T huT hdT
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp huT
    obtain ⟨q,hq,hqT⟩ := Finset.mem_image.mp hdT
    have hmem (t : ErdosPurdyAreaPlane) (ht : t ∈ rectangleTop) (hm : t ∈ up p) : t = q := by
      have hm' : t ∈ down q := hqT.symm ▸ hm
      have hb₀' : t ≠ b₀ := fun eq => disj hb₀ (eq ▸ ht)
      have hb₁' : t ≠ b₁ := fun eq => disj hb₁ (eq ▸ ht)
      simpa [down, hb₀', hb₁'] using hm'
    exact htne ((hmem t₀ ht₀ (by simp [up])).trans (hmem t₁ ht₁ (by simp [up])).symm)
  have hcardTop : rectangleTop.card = 2 := by
    change ({t₀,t₁} : Finset ErdosPurdyAreaPlane).card = 2
    rw [Finset.card_insert_of_notMem (by simpa using htne),Finset.card_singleton]
  have hcardBottom : (rectangleBottom k).card = k+2 := by simp [rectangleBottom]
  unfold erdosPurdyMaximumAreaCount
  have hsub : (rectangleBottom k).image up ∪ rectangleTop.image down ⊆
      ((rectangleCloud k).powersetCard 3).filter (fun T =>
        ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, 0 < erdosPurdyTwiceArea a b c ∧
          ∀ x ∈ rectangleCloud k, ∀ y ∈ rectangleCloud k, ∀ z ∈ rectangleCloud k,
            erdosPurdyTwiceArea x y z ≤ erdosPurdyTwiceArea a b c) := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
      have hp₀ : t₀ ≠ p := fun eq => disj hp (eq ▸ ht₀)
      have hp₁ : t₁ ≠ p := fun eq => disj hp (eq ▸ ht₁)
      have harea : erdosPurdyTwiceArea t₀ t₁ p = 1 := by
        rw [← areaPoint_eta p, (rectangleBottom_coord hp).2]
        exact rectangle_top_base_area _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        t₀,by simp [up],t₁,by simp [up],p,by simp [up],harea.symm ▸ zero_lt_one,?_⟩
      · intro x hx
        simp only [up, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_union.mpr (Or.inr ht₀)
        · exact Finset.mem_union.mpr (Or.inr ht₁)
        · exact Finset.mem_union.mpr (Or.inl hp)
      · simp [up, Finset.card_insert_of_notMem,htne,hp₀,hp₁]
      · rw [harea]
        exact rectangleCloud_area_bound k
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
      have hp₀ : b₀ ≠ p := fun eq => disj hb₀ (eq ▸ hp)
      have hp₁ : b₁ ≠ p := fun eq => disj hb₁ (eq ▸ hp)
      have harea : erdosPurdyTwiceArea b₀ b₁ p = 1 := by
        rw [← areaPoint_eta p, (rectangleTop_coord hp).2]
        exact rectangle_bottom_base_area _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        b₀,by simp [down],b₁,by simp [down],p,by simp [down],harea.symm ▸ zero_lt_one,?_⟩
      · intro x hx
        simp only [down, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_union.mpr (Or.inl hb₀)
        · exact Finset.mem_union.mpr (Or.inl hb₁)
        · exact Finset.mem_union.mpr (Or.inr hp)
      · simp [down, Finset.card_insert_of_notMem,hbne,hp₀,hp₁]
      · rw [harea]
        exact rectangleCloud_area_bound k
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hfamilies,Finset.card_image_of_injOn hu,
    Finset.card_image_of_injOn hd,hcardBottom,hcardTop] at hc
  exact hc


theorem max_area_count_le_choose (P : Finset ErdosPurdyAreaPlane) :
    erdosPurdyMaximumAreaCount P ≤ P.card.choose 3 := by
  classical
  unfold erdosPurdyMaximumAreaCount
  rw [← Finset.card_powersetCard]
  exact Finset.card_filter_le _ _

theorem max_area_count_small (n : ℕ) (hn : n < 3) :
    ∃ P : Finset ErdosPurdyAreaPlane, P.card = n ∧ erdosPurdyMaximumAreaCount P = 0 := by
  let P := (Finset.range n).map
    ⟨fun i : ℕ => areaPoint (i : ℝ) 0, fun _ _ h =>
      Nat.cast_injective (areaPoint_injective_left 0 h)⟩
  have hcard : P.card = n := by simp [P]
  refine ⟨P, hcard, Nat.eq_zero_of_le_zero ?_⟩
  simpa [hcard, Nat.choose_eq_zero_of_lt hn] using max_area_count_le_choose P

theorem max_area_count_three :
    ∃ P : Finset ErdosPurdyAreaPlane, P.card = 3 ∧ erdosPurdyMaximumAreaCount P = 1 := by
  classical
  let a := areaPoint 0 0
  let b := areaPoint 1 0
  let c := areaPoint 0 1
  let P : Finset ErdosPurdyAreaPlane := {a,b,c}
  have hab : a ≠ b := by
    intro h
    have ht := areaPoint_injective_left 0 h
    norm_num at ht
  have hac : a ≠ c := by
    intro h
    have ht := congrArg (fun p : ErdosPurdyAreaPlane => p 1) h
    norm_num [a,c] at ht
  have hbc : b ≠ c := by
    intro h
    have ht := congrArg (fun p : ErdosPurdyAreaPlane => p 1) h
    norm_num [b,c] at ht
  have hp : P.card = 3 := by simp [P, Finset.card_insert_of_notMem, hab,hac,hbc]
  refine ⟨P,hp,le_antisymm ?_ ?_⟩
  · have h := max_area_count_le_choose P
    rw [hp] at h
    exact h
  · have hPsub : P ⊆ rectangleCloud 0 := by
      intro x hx
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl (rectangleBottom_endpoints 0).1)
      · exact Finset.mem_union.mpr (Or.inl (rectangleBottom_endpoints 0).2)
      · exact Finset.mem_union.mpr (Or.inr (by simp [rectangleTop,c]))
    have harea : erdosPurdyTwiceArea a b c = 1 := rectangle_bottom_base_area 0
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have hmem : P ∈ ((P.powersetCard 3).filter (fun T =>
        ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, 0 < erdosPurdyTwiceArea x y z ∧
          ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P, erdosPurdyTwiceArea u v w ≤ erdosPurdyTwiceArea x y z)) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl P,hp⟩,
        a,by simp [P],b,by simp [P],c,by simp [P],harea.symm ▸ zero_lt_one,?_⟩
      intro u hu v hv w hw
      rw [harea]
      exact rectangleCloud_area_bound 0 u (hPsub hu) v (hPsub hv) w (hPsub hw)
    exact (Finset.notMem_empty _ (Finset.card_eq_zero.mp hz ▸ hmem))


theorem rectangle_area_eq_one_has_extreme_edge
    (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx₁ : x₁ ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Icc 0 1) (hx₃ : x₃ ∈ Set.Icc 0 1)
    (hy₁ : y₁ = 0 ∨ y₁ = 1) (hy₂ : y₂ = 0 ∨ y₂ = 1) (hy₃ : y₃ = 0 ∨ y₃ = 1)
    (ha : erdosPurdyTwiceArea (areaPoint x₁ y₁) (areaPoint x₂ y₂) (areaPoint x₃ y₃) = 1) :
    (y₁ = y₂ ∧ y₁ ≠ y₃ ∧ ((x₁ = 0 ∧ x₂ = 1) ∨ (x₁ = 1 ∧ x₂ = 0))) ∨
    (y₁ = y₃ ∧ y₁ ≠ y₂ ∧ ((x₁ = 0 ∧ x₃ = 1) ∨ (x₁ = 1 ∧ x₃ = 0))) ∨
    (y₂ = y₃ ∧ y₂ ≠ y₁ ∧ ((x₂ = 0 ∧ x₃ = 1) ∨ (x₂ = 1 ∧ x₃ = 0))) := by
  unfold erdosPurdyTwiceArea at ha
  simp only [areaPoint_zero,areaPoint_one] at ha
  have hs := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ha
  obtain ⟨hx₁a,hx₁b⟩ := hx₁
  obtain ⟨hx₂a,hx₂b⟩ := hx₂
  obtain ⟨hx₃a,hx₃b⟩ := hx₃
  rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;> rcases hy₃ with rfl | rfl <;>
    try norm_num at hs ⊢
  all_goals rcases hs with hs | hs
  all_goals first | exact Or.inl ⟨by linarith,by linarith⟩ | exact Or.inr ⟨by linarith,by linarith⟩


theorem rectangleCloud_coords {k : ℕ} {p : ErdosPurdyAreaPlane} (hp : p ∈ rectangleCloud k) :
    p 0 ∈ Set.Icc 0 1 ∧ (p 1 = 0 ∨ p 1 = 1) := by
  rcases Finset.mem_union.mp hp with hb | ht
  · exact ⟨(rectangleBottom_coord hb).1, Or.inl (rectangleBottom_coord hb).2⟩
  · exact ⟨(rectangleTop_coord ht).1, Or.inr (rectangleTop_coord ht).2⟩

theorem rectangleCloud_count_exact (k : ℕ) :
    erdosPurdyMaximumAreaCount (rectangleCloud k) = k+4 := by
  classical
  apply le_antisymm _ (max_triangles_of_cloud k)
  let P := rectangleCloud k
  let up := fun p : ErdosPurdyAreaPlane =>
    ({areaPoint 0 1,areaPoint 1 1,p} : Finset ErdosPurdyAreaPlane)
  let down := fun p : ErdosPurdyAreaPlane =>
    ({areaPoint 0 0,areaPoint 1 0,p} : Finset ErdosPurdyAreaPlane)
  let family := (rectangleBottom k).image up ∪ rectangleTop.image down
  have hfamily : family.card ≤ k+4 := by
    have ht : rectangleTop.card ≤ 2 := by
      change ({areaPoint 0 1,areaPoint 1 1} : Finset ErdosPurdyAreaPlane).card ≤ 2
      exact Finset.card_insert_le _ _
    have hb : (rectangleBottom k).card = k+2 := by simp [rectangleBottom]
    have hu := Finset.card_image_le (s := rectangleBottom k) (f := up)
    have hd := Finset.card_image_le (s := rectangleTop) (f := down)
    have hc := Finset.card_union_le ((rectangleBottom k).image up) (rectangleTop.image down)
    change family.card ≤ _ at hc
    omega
  have htop0 : areaPoint 0 1 ∈ P := Finset.mem_union.mpr (Or.inr (by simp [rectangleTop]))
  have htop1 : areaPoint 1 1 ∈ P := Finset.mem_union.mpr (Or.inr (by simp [rectangleTop]))
  have hbot0 : areaPoint 0 0 ∈ P := Finset.mem_union.mpr (Or.inl (rectangleBottom_endpoints k).1)
  unfold erdosPurdyMaximumAreaCount
  refine (Finset.card_le_card ?_).trans hfamily
  intro T hT
  obtain ⟨hm,a,ha,b,hb,c,hc,-,hmax⟩ := Finset.mem_filter.mp hT
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hm
  have harea : erdosPurdyTwiceArea a b c = 1 :=
    le_antisymm (rectangleCloud_area_bound k a (hsub ha) b (hsub hb) c (hsub hc))
      (by simpa using hmax _ htop0 _ htop1 _ hbot0)
  have hrows := rectangle_area_eq_one_has_extreme_edge (a 0) (b 0) (c 0) (a 1) (b 1) (c 1)
    (rectangleCloud_coords (hsub ha)).1 (rectangleCloud_coords (hsub hb)).1 (rectangleCloud_coords (hsub hc)).1
    (rectangleCloud_coords (hsub ha)).2 (rectangleCloud_coords (hsub hb)).2 (rectangleCloud_coords (hsub hc)).2
    (by simpa only [areaPoint_eta] using harea)
  have addFamily {p q r : ErdosPurdyAreaPlane} (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T)
      (hrow : p 1 = q 1) (hother : p 1 ≠ r 1)
      (hextreme : (p 0 = 0 ∧ q 0 = 1) ∨ (p 0 = 1 ∧ q 0 = 0)) : T ∈ family := by
    have cover (y : ℝ) (hpy : p 1 = y) :
        (areaPoint 0 y ∈ T) ∧ (areaPoint 1 y ∈ T) := by
      have hqy : q 1 = y := hrow.symm.trans hpy
      have get {x : ErdosPurdyAreaPlane} {u : ℝ} (hmx : x ∈ T)
          (hx : x 0 = u) (hy : x 1 = y) : areaPoint u y ∈ T := by
        rw [← hx, ← hy, areaPoint_eta]
        exact hmx
      rcases hextreme with ⟨hp0,hq1⟩ | ⟨hp1,hq0⟩
      · exact ⟨get hp hp0 hpy,get hq hq1 hqy⟩
      · exact ⟨get hq hq0 hqy,get hp hp1 hpy⟩
    have fill {s t : ErdosPurdyAreaPlane} (hs : s ∈ T) (ht : t ∈ T)
        (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r) :
        ({s,t,r} : Finset ErdosPurdyAreaPlane) = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hs
        · exact ht
        · exact hr
      · simp [Finset.card_insert_of_notMem,hcard,hst,hsr,htr]
    rcases Finset.mem_union.mp (hsub hr) with hrb | hrt
    · have hry := (rectangleBottom_coord hrb).2
      have hpy : p 1 = 1 := ((rectangleCloud_coords (hsub hp)).2).resolve_left (by simpa [hry] using hother)
      obtain ⟨h₀,h₁⟩ := cover 1 hpy
      have hne : areaPoint 0 1 ≠ areaPoint 1 1 := by
        intro he
        have hh := areaPoint_injective_left 1 he
        norm_num at hh
      have hnr (x : ℝ) : areaPoint x 1 ≠ r := by
        intro he
        have hh := congrArg (fun z : ErdosPurdyAreaPlane => z 1) he
        simp [hry] at hh
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨r,hrb,fill h₀ h₁ hne (hnr 0) (hnr 1)⟩))
    · have hry := (rectangleTop_coord hrt).2
      have hpy : p 1 = 0 := ((rectangleCloud_coords (hsub hp)).2).resolve_right (by simpa [hry] using hother)
      obtain ⟨h₀,h₁⟩ := cover 0 hpy
      have hne : areaPoint 0 0 ≠ areaPoint 1 0 := by
        intro he
        have hh := areaPoint_injective_left 0 he
        norm_num at hh
      have hnr (x : ℝ) : areaPoint x 0 ≠ r := by
        intro he
        have hh := congrArg (fun z : ErdosPurdyAreaPlane => z 1) he
        simp [hry] at hh
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨r,hrt,fill h₀ h₁ hne (hnr 0) (hnr 1)⟩))
  rcases hrows with ⟨hrow,hother,hextreme⟩ | ⟨hrow,hother,hextreme⟩ | ⟨hrow,hother,hextreme⟩
  · exact addFamily ha hb hc hrow hother hextreme
  · exact addFamily ha hc hb hrow hother hextreme
  · exact addFamily hb hc ha hrow hother hextreme
