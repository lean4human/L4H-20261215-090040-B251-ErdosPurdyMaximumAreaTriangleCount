import Alternation

theorem opposite_caps_strict_area_increase
    (px py qx qy rx ry : ℝ)
    (hp : 0 ≤ px+py) (hpy : py<0) (hqx : qx≤1) (hqy : qy<0)
    (hry : 0≤ry) (hr : 1≤rx+ry) :
    signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) <
      signedTwiceArea (areaPoint 0 0) (areaPoint qx qy) (areaPoint rx ry) := by
  simp only [signedTwiceArea,areaPoint_zero,areaPoint_one,sub_zero]
  have hfirst : 0 < ry-qy := by linarith
  have hsecond : 0 < (rx+ry)-(qx+qy) := by linarith
  have h₁ := mul_nonneg (show 0 ≤ px+py from hp) hfirst.le
  have h₂ := mul_pos (show 0 < -py by linarith) hsecond
  nlinarith only [h₁,h₂]

theorem opposite_caps_incompatible_with_positive_max
    (px py qx qy rx ry M : ℝ)
    (hp : 0 ≤ px+py) (hpy : py<0) (hqx : qx≤1) (hqy : qy<0)
    (hry : 0≤ry) (hr : 1≤rx+ry)
    (hmax : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint qx qy) (areaPoint rx ry) ≤ M)
    (hpos : signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) = M) :
    False := by
  have h := opposite_caps_strict_area_increase px py qx qy rx ry hp hpy hqx hqy hry hr
  change |signedTwiceArea (areaPoint 0 0) (areaPoint qx qy) (areaPoint rx ry)| ≤ M at hmax
  rw [hpos] at h
  exact (not_lt_of_ge ((le_abs_self _).trans hmax)) h


theorem simplex_cap_strict_area_bound
    (a b c d e f g h i : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 < f)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hp : a+b+c=1) (hq : d+e+f=1) (hr : g+h+i=1) :
    a*e*i+b*f*g+c*d*h-a*f*h-b*d*i-c*e*g < 1 := by
  have ak : a*e*i ≤ a*e := by
    have ht : i ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left ht (mul_nonneg ha he)
  have bk : b*f*g ≤ b*f := by
    have ht : g ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left ht (mul_nonneg hb hf.le)
  have ck : c*d*h ≤ c*d := by
    have ht : h ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_left ht (mul_nonneg hc.le hd)
  have hsum : a*e+b*f+c*d+c*f ≤ 1 := by
    have hh : (a+b+c)*(d+e+f)=1 := by rw [hp,hq,one_mul]
    nlinarith only [hh,mul_nonneg ha hd,mul_nonneg ha hf.le,mul_nonneg hb hd,
      mul_nonneg hb he,mul_nonneg hc.le he]
  have hn₁ := mul_nonneg (mul_nonneg ha hf.le) hh
  have hn₂ := mul_nonneg (mul_nonneg hb hd) hi
  have hn₃ := mul_nonneg (mul_nonneg hc.le he) hg
  linarith only [ak,bk,ck,hsum,hn₁,hn₂,hn₃,mul_pos hc hf]

theorem same_cap_strict_area_bound
    (px py qx qy rx ry : ℝ)
    (hp : 0≤px+py) (hpx : px≤1) (hpy : py<0)
    (hq : 0≤qx+qy) (hqx : qx≤1) (hqy : qy<0)
    (hr : 0≤rx+ry) (hrx : rx≤1) (hry : ry≤0) :
    signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) < 1 := by
  have h := simplex_cap_strict_area_bound
    (px+py) (1-px) (-py) (qx+qy) (1-qx) (-qy) (rx+ry) (1-rx) (-ry)
    hp (by linarith) (by linarith) hq (by linarith) (by linarith)
    hr (by linarith) (by linarith) (by ring) (by ring) (by ring)
  simp only [signedTwiceArea,areaPoint_zero,areaPoint_one]
  nlinarith only [h]


theorem normalized_cap_no_two_vertices
    (px py qx qy rx ry : ℝ)
    (hp : 0≤px+py) (hpx : px≤1) (hpy : py<0)
    (hq : 0≤qx+qy) (hqx : qx≤1) (hqy : qy<0)
    (hr : 0≤rx+ry) (hrx : rx≤1)
    (hrs : ry≤0 ∨ 1≤rx+ry ∨ rx≤0)
    (hB : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint qx qy) (areaPoint rx ry) ≤ 1)
    (hC : erdosPurdyTwiceArea (areaPoint 1 0) (areaPoint px py) (areaPoint rx ry) ≤ 1)
    (hM : signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) = 1) :
    False := by
  rcases hrs with hry | hBr | hCr
  · exact (ne_of_lt (same_cap_strict_area_bound px py qx qy rx ry hp hpx hpy hq hqx hqy hr hrx hry)) hM
  · exact opposite_caps_incompatible_with_positive_max px py qx qy rx ry 1
      hp hpy hqx hqy (by linarith) hBr hB hM
  · have hxarea :
      signedTwiceArea (areaPoint (1-qx-qy) qy) (areaPoint (1-px-py) py)
        (areaPoint (1-rx-ry) ry) =
      signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) := by
      simp only [signedTwiceArea, areaPoint_zero, areaPoint_one]
      ring
    have hCeq :
      erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint (1-px-py) py) (areaPoint (1-rx-ry) ry) =
      erdosPurdyTwiceArea (areaPoint 1 0) (areaPoint px py) (areaPoint rx ry) := by
      simp only [erdosPurdyTwiceArea, areaPoint_zero, areaPoint_one, sub_zero]
      rw [← abs_neg ((px-1)*ry-py*(rx-1))]
      congr 1
      ring
    exact opposite_caps_incompatible_with_positive_max (1-qx-qy) qy (1-px-py) py (1-rx-ry) ry 1
      (by linarith) hqy (by linarith) hpy (by linarith) (by linarith)
      (hCeq.trans_le hC) (hxarea.trans hM)


theorem signed_area_cycle (a b c : ErdosPurdyAreaPlane) :
    signedTwiceArea a b c = signedTwiceArea c a b := by
  unfold signedTwiceArea
  ring

theorem normalized_cap_no_two_max_vertices
    (px py qx qy rx ry : ℝ)
    (hp : 0 ≤ px+py) (hpx : px ≤ 1) (hpy : py < 0)
    (hq : 0 ≤ qx+qy) (hqx : qx ≤ 1) (hqy : qy < 0)
    (hr : 0 ≤ rx+ry) (hrx : rx ≤ 1)
    (hB : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint qx qy) (areaPoint rx ry) ≤ 1)
    (hC : erdosPurdyTwiceArea (areaPoint 1 0) (areaPoint px py) (areaPoint rx ry) ≤ 1)
    (hb : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint px py) (areaPoint qx qy) ≤ 1)
    (hc : erdosPurdyTwiceArea (areaPoint 1 0) (areaPoint px py) (areaPoint qx qy) ≤ 1)
    (ha : erdosPurdyTwiceArea (areaPoint 0 1) (areaPoint px py) (areaPoint qx qy) ≤ 1)
    (hM : signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) = 1) :
    False := by
  by_cases hrs : ry ≤ 0 ∨ 1 ≤ rx+ry ∨ rx ≤ 0
  · exact normalized_cap_no_two_vertices px py qx qy rx ry hp hpx hpy hq hqx hqy hr hrx hrs hB hC hM
  push Not at hrs
  obtain ⟨hy,hxy,hx⟩ := hrs
  have hnot := interior_triangle_point_cannot_attain_positive_max_area
    (areaPoint 0 0) (areaPoint 1 0) (areaPoint 0 1) (areaPoint px py) (areaPoint qx qy)
    (1-rx-ry) rx ry 1 (by linarith) hx hy (by ring) (by norm_num)
    (by norm_num [signedTwiceArea]) hb hc ha
  apply hnot
  have harea := (signed_area_cycle _ _ _).symm.trans hM
  simp only [areaPoint_zero,areaPoint_one,mul_zero,mul_one,zero_add,add_zero]
  rw [harea,abs_one]


noncomputable def areaNormalize (b c a x : ErdosPurdyAreaPlane) : ErdosPurdyAreaPlane :=
  areaPoint (signedTwiceArea b x a / signedTwiceArea b c a)
    (signedTwiceArea b c x / signedTwiceArea b c a)

theorem normalized_area_scaling (b c a p q r : ErdosPurdyAreaPlane)
    (h : signedTwiceArea b c a ≠ 0) :
    signedTwiceArea (areaNormalize b c a p) (areaNormalize b c a q) (areaNormalize b c a r) =
      signedTwiceArea p q r / signedTwiceArea b c a := by
  unfold signedTwiceArea at ⊢
  simp only [areaNormalize,areaPoint_zero,areaPoint_one, ← sub_div, div_mul_div_comm]
  change _ = signedTwiceArea p q r / signedTwiceArea b c a
  rw [div_eq_div_iff (mul_ne_zero h h) h]
  unfold signedTwiceArea
  ring

theorem areaNormalize_base_points (b c a : ErdosPurdyAreaPlane)
    (h : signedTwiceArea b c a ≠ 0) :
    areaNormalize b c a b = areaPoint 0 0 ∧
    areaNormalize b c a c = areaPoint 1 0 ∧
    areaNormalize b c a a = areaPoint 0 1 := by
  have z₁ : signedTwiceArea b b a = 0 := by unfold signedTwiceArea; ring
  have z₂ : signedTwiceArea b c b = 0 := by unfold signedTwiceArea; ring
  have z₃ : signedTwiceArea b c c = 0 := by unfold signedTwiceArea; ring
  have z₄ : signedTwiceArea b a a = 0 := by unfold signedTwiceArea; ring
  simp [areaNormalize,h,z₁,z₂,z₃,z₄]

theorem normalized_unsigned_area_scaling (b c a p q r : ErdosPurdyAreaPlane)
    (h : 0 < signedTwiceArea b c a) :
    erdosPurdyTwiceArea (areaNormalize b c a p) (areaNormalize b c a q) (areaNormalize b c a r) =
      erdosPurdyTwiceArea p q r / signedTwiceArea b c a := by
  change |signedTwiceArea _ _ _| = |signedTwiceArea p q r| / _
  rw [normalized_area_scaling _ _ _ _ _ _ h.ne',abs_div,abs_of_pos h]


theorem two_max_vertices_cannot_lie_below_anchor_edge
    (S : Finset ErdosPurdyAreaPlane) (b c a p q r : ErdosPurdyAreaPlane)
    (hb : b ∈ S) (hc : c ∈ S) (ha : a ∈ S)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpos : 0 < signedTwiceArea b c a)
    (hmax : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
      erdosPurdyTwiceArea u v w ≤ signedTwiceArea b c a)
    (hpBelow : signedTwiceArea b c p < 0) (hqBelow : signedTwiceArea b c q < 0)
    (hmaxPQR : signedTwiceArea p q r = signedTwiceArea b c a) :
    False := by
  let F := areaNormalize b c a
  have scale (u v w : ErdosPurdyAreaPlane) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
      erdosPurdyTwiceArea (F u) (F v) (F w) ≤ 1 := by
    rw [normalized_unsigned_area_scaling _ _ _ _ _ _ hpos]
    exact (div_le_iff₀ hpos).mpr (by simpa using hmax u hu v hv w hw)
  obtain ⟨hB,hC,hA⟩ := areaNormalize_base_points b c a hpos.ne'
  change F b = _ at hB
  change F c = _ at hC
  change F a = _ at hA
  have box (u : ErdosPurdyAreaPlane) (hu : u ∈ S) :
      0 ≤ F u 0 + F u 1 ∧ F u 0 ≤ 1 := by
    have ht := maximal_area_barycentric_box b c a u hpos
      (by change erdosPurdyTwiceArea u c a ≤ |signedTwiceArea b c a|; rw [abs_of_pos hpos]; exact hmax u hu c hc a ha)
      (by change erdosPurdyTwiceArea b u a ≤ |signedTwiceArea b c a|; rw [abs_of_pos hpos]; exact hmax b hb u hu a ha)
      (by change erdosPurdyTwiceArea b c u ≤ |signedTwiceArea b c a|; rw [abs_of_pos hpos]; exact hmax b hb c hc u hu)
    dsimp at ht
    simp only [F, areaNormalize, areaPoint_zero, areaPoint_one]
    exact ⟨by linarith only [ht.1,ht.2.1],ht.2.2.1⟩
  have below (u : ErdosPurdyAreaPlane) (hu : signedTwiceArea b c u < 0) :
      F u 1 < 0 := by
    simpa only [F, areaNormalize, areaPoint_one] using div_neg_of_neg_of_pos hu hpos
  have hsign : signedTwiceArea (F p) (F q) (F r) = 1 := by
    rw [normalized_area_scaling _ _ _ _ _ _ hpos.ne',hmaxPQR,div_self hpos.ne']
  apply normalized_cap_no_two_max_vertices (F p 0) (F p 1) (F q 0) (F q 1) (F r 0) (F r 1)
    (box p hp).1 (box p hp).2 (below p hpBelow)
    (box q hq).1 (box q hq).2 (below q hqBelow) (box r hr).1 (box r hr).2
  · simpa only [areaPoint_eta,hB] using scale b q r hb hq hr
  · simpa only [areaPoint_eta,hC] using scale c p r hc hp hr
  · simpa only [areaPoint_eta,hB] using scale b p q hb hp hq
  · simpa only [areaPoint_eta,hC] using scale c p q hc hp hq
  · simpa only [areaPoint_eta,hA] using scale a p q ha hp hq
  · simpa only [areaPoint_eta] using hsign
