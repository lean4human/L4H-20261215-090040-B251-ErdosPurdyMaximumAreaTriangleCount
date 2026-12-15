import Rectangle

def signedTwiceArea (a b c : ErdosPurdyAreaPlane) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

theorem signed_area_split (a b c x : ErdosPurdyAreaPlane) :
    signedTwiceArea x b c + signedTwiceArea a x c + signedTwiceArea a b x =
      signedTwiceArea a b c := by
  unfold signedTwiceArea
  ring

theorem maximal_area_barycentric_box (a b c x : ErdosPurdyAreaPlane)
    (hpos : 0 < signedTwiceArea a b c)
    (h₁ : erdosPurdyTwiceArea x b c ≤ erdosPurdyTwiceArea a b c)
    (h₂ : erdosPurdyTwiceArea a x c ≤ erdosPurdyTwiceArea a b c)
    (h₃ : erdosPurdyTwiceArea a b x ≤ erdosPurdyTwiceArea a b c) :
    let u := signedTwiceArea x b c / signedTwiceArea a b c
    let v := signedTwiceArea a x c / signedTwiceArea a b c
    let w := signedTwiceArea a b x / signedTwiceArea a b c
    u+v+w=1 ∧ u≤1 ∧ v≤1 ∧ w≤1 := by
  change |signedTwiceArea x b c| ≤ |signedTwiceArea a b c| at h₁
  change |signedTwiceArea a x c| ≤ |signedTwiceArea a b c| at h₂
  change |signedTwiceArea a b x| ≤ |signedTwiceArea a b c| at h₃
  rw [abs_of_pos hpos] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, signed_area_split, div_self hpos.ne']
  · apply (div_le_iff₀ hpos).2
    linarith [le_abs_self (signedTwiceArea x b c)]
  · apply (div_le_iff₀ hpos).2
    linarith [le_abs_self (signedTwiceArea a x c)]
  · apply (div_le_iff₀ hpos).2
    linarith [le_abs_self (signedTwiceArea a b x)]

theorem barycentric_coordinate_reconstruction (a b c x : ErdosPurdyAreaPlane)
    (hn : signedTwiceArea a b c ≠ 0) (i : Fin 2) :
    signedTwiceArea x b c / signedTwiceArea a b c * a i +
    signedTwiceArea a x c / signedTwiceArea a b c * b i +
    signedTwiceArea a b x / signedTwiceArea a b c * c i = x i := by
  field_simp [hn]
  have h : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases h with rfl | rfl <;> unfold signedTwiceArea <;> ring

theorem maximal_area_at_most_one_negative_barycentric {u v w : ℝ}
    (hs : u+v+w=1) (hu : u≤1) (hv : v≤1) (hw : w≤1) :
    (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) ∨
      (u < 0 ∧ 0 < v ∧ 0 < w) ∨ (v < 0 ∧ 0 < u ∧ 0 < w) ∨
      (w < 0 ∧ 0 < u ∧ 0 < v) := by
  by_cases h : u < 0
  · exact Or.inr (Or.inl ⟨h,by linarith,by linarith⟩)
  by_cases h' : v < 0
  · exact Or.inr (Or.inr (Or.inl ⟨h',by linarith,by linarith⟩))
  by_cases h'' : w < 0
  · exact Or.inr (Or.inr (Or.inr ⟨h'',by linarith,by linarith⟩))
  exact Or.inl ⟨le_of_not_gt h,le_of_not_gt h',le_of_not_gt h''⟩


theorem signed_area_affine_first (p q b c : ErdosPurdyAreaPlane) (t : ℝ) :
    signedTwiceArea
      (areaPoint ((1-t)*p 0+t*q 0) ((1-t)*p 1+t*q 1)) b c =
      (1-t)*signedTwiceArea p b c+t*signedTwiceArea q b c := by
  simp only [signedTwiceArea,areaPoint_zero,areaPoint_one]
  ring

theorem max_area_at_open_segment_forces_equal_endpoints
    (p q b c : ErdosPurdyAreaPlane) (t M : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (hp : |signedTwiceArea p b c| ≤ M) (hq : |signedTwiceArea q b c| ≤ M)
    (hm : |signedTwiceArea
      (areaPoint ((1-t)*p 0+t*q 0) ((1-t)*p 1+t*q 1)) b c| = M) :
    signedTwiceArea p b c = signedTwiceArea q b c ∧ |signedTwiceArea p b c| = M := by
  rw [signed_area_affine_first] at hm
  have hM := (abs_nonneg _).trans hp
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  have hpos : 0 < 1-t := by linarith
  have endpoint {x y : ℝ} (hx : x ≤ M) (hy : y ≤ M) (he : (1-t)*x+t*y=M) :
      x=M ∧ y=M := by
    constructor
    · apply le_antisymm hx
      by_contra h
      have ha := mul_lt_mul_of_pos_left (lt_of_not_ge h) hpos
      have hb := mul_le_mul_of_nonneg_left hy ht.le
      linarith
    · apply le_antisymm hy
      by_contra h
      have ha := mul_le_mul_of_nonneg_left hx hpos.le
      have hb := mul_lt_mul_of_pos_left (lt_of_not_ge h) ht
      linarith
  rcases (abs_eq hM).mp hm with h | h
  · obtain ⟨h₁,h₂⟩ := endpoint hp₂ hq₂ h
    exact ⟨h₁.trans h₂.symm, by rw [h₁,abs_of_nonneg hM]⟩
  · obtain ⟨h₁,h₂⟩ := endpoint (by linarith only [hp₁]) (by linarith only [hq₁])
      (show (1-t)*(-signedTwiceArea p b c)+t*(-signedTwiceArea q b c)=M by linarith only [h])
    constructor
    · linarith
    · rw [show signedTwiceArea p b c = -M by linarith only [h₁],abs_neg,abs_of_nonneg hM]

theorem max_area_segment_parallel
    {p q b c : ErdosPurdyAreaPlane}
    (h : signedTwiceArea p b c = signedTwiceArea q b c) :
    (q 0-p 0)*(c 1-b 1) - (q 1-p 1)*(c 0-b 0) = 0 := by
  unfold signedTwiceArea at h
  linarith only [h]


theorem max_area_at_positive_combination_forces_equal_values
    (x y z u v w M : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hs : u+v+w=1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M)
    (hc : |u*x+v*y+w*z| = M) :
    x=y ∧ y=z := by
  have hM := (abs_nonneg x).trans hx
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have weighted {a b c : ℝ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M)
      (he : u*a+v*b+w*c=M) : a=M ∧ b=M ∧ c=M := by
    have hzero : u*(M-a)+v*(M-b)+w*(M-c)=0 := by nlinarith only [he,congrArg (M * ·) hs]
    have ha' := mul_nonneg hu.le (sub_nonneg.mpr ha)
    have hb' := mul_nonneg hv.le (sub_nonneg.mpr hb)
    have hc' := mul_nonneg hw.le (sub_nonneg.mpr hc)
    have hza : u*(M-a)=0 := by linarith
    have hzb : v*(M-b)=0 := by linarith
    have hzc : w*(M-c)=0 := by linarith
    exact ⟨by simpa [hu.ne', sub_eq_zero, eq_comm] using hza,
      by simpa [hv.ne', sub_eq_zero, eq_comm] using hzb,
      by simpa [hw.ne', sub_eq_zero, eq_comm] using hzc⟩
  rcases (abs_eq hM).mp hc with he | he
  · obtain ⟨h₁,h₂,h₃⟩ := weighted hx₂ hy₂ hz₂ he
    exact ⟨h₁.trans h₂.symm,h₂.trans h₃.symm⟩
  · obtain ⟨h₁,h₂,h₃⟩ := weighted
      (show -x≤M by linarith only [hx₁]) (show -y≤M by linarith only [hy₁])
      (show -z≤M by linarith only [hz₁]) (show u*(-x)+v*(-y)+w*(-z)=M by linarith only [he])
    exact ⟨by linarith only [h₁,h₂],by linarith only [h₂,h₃]⟩


theorem signed_area_affine_combination (p q r b c : ErdosPurdyAreaPlane) (u v w : ℝ)
    (h : u+v+w=1) :
    signedTwiceArea
      (areaPoint (u*p 0+v*q 0+w*r 0) (u*p 1+v*q 1+w*r 1)) b c =
      u*signedTwiceArea p b c+v*signedTwiceArea q b c+w*signedTwiceArea r b c := by
  simp only [signedTwiceArea,areaPoint_zero,areaPoint_one]
  linear_combination (-b 0*c 1+b 1*c 0) * h

theorem equal_signed_area_three_forces_zero_base
    (p q r b c : ErdosPurdyAreaPlane)
    (hpqr : signedTwiceArea p q r ≠ 0)
    (hpq : signedTwiceArea p b c = signedTwiceArea q b c)
    (hpr : signedTwiceArea p b c = signedTwiceArea r b c) :
    b = c := by
  have hq := max_area_segment_parallel hpq
  have hr := max_area_segment_parallel hpr
  have hx : signedTwiceArea p q r * (c 0-b 0) = 0 := by
    unfold signedTwiceArea
    linear_combination (r 0-p 0) * hq - (q 0-p 0) * hr
  have hy : signedTwiceArea p q r * (c 1-b 1) = 0 := by
    unfold signedTwiceArea
    linear_combination (r 1-p 1) * hq - (q 1-p 1) * hr
  have ex := (mul_eq_zero.mp hx).resolve_left hpqr
  have ey := (mul_eq_zero.mp hy).resolve_left hpqr
  rw [← areaPoint_eta b, ← areaPoint_eta c, sub_eq_zero.mp ex, sub_eq_zero.mp ey]

theorem interior_triangle_point_cannot_attain_positive_max_area
    (p q r b c : ErdosPurdyAreaPlane) (u v w M : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hs : u+v+w=1) (hM : 0<M)
    (ht : signedTwiceArea p q r ≠ 0)
    (hp : |signedTwiceArea p b c| ≤ M) (hq : |signedTwiceArea q b c| ≤ M)
    (hr : |signedTwiceArea r b c| ≤ M) :
    |signedTwiceArea (areaPoint (u*p 0+v*q 0+w*r 0) (u*p 1+v*q 1+w*r 1)) b c| ≠ M := by
  intro he
  rw [signed_area_affine_combination p q r b c u v w hs] at he
  obtain ⟨e₁,e₂⟩ := max_area_at_positive_combination_forces_equal_values _ _ _ u v w M hu hv hw hs hp hq hr he
  have hbc := equal_signed_area_three_forces_zero_base p q r b c ht e₁ (e₁.trans e₂)
  subst c
  have hzero (a : ErdosPurdyAreaPlane) : signedTwiceArea a b b = 0 := by
    unfold signedTwiceArea
    ring
  simp only [hzero, mul_zero, add_zero, abs_zero] at he
  linarith


theorem equal_max_parallel_bases_unique
    {u v s t h k M : ℝ} (hh : 0 < h) (hk : 0 < k)
    (h₁ : (v-u)*h=M) (h₂ : (t-s)*k=M) (hM : 0<M)
    (hcross₀ : k*v-h*s ≤ M) (hcross₁ : h*t-k*u ≤ M) :
    h=k ∧ u=s ∧ v=t := by
  have hprod : 0 < h*k := mul_pos hh hk
  have hcross : k*(v-u)+h*(t-s) ≤ 2*M := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hcross hprod.le
  have hv := congrArg (fun x : ℝ => k*k*x) h₁
  have ht := congrArg (fun x : ℝ => h*h*x) h₂
  have hsq : M*(h-k)^2 ≤ 0 := by nlinarith only [hscaled,hv,ht]
  have he : h=k := by
    by_contra hne
    have hpos : 0 < M*(h-k)^2 := mul_pos hM (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact (not_lt_of_ge hsq) hpos
  subst k
  have e : v-u=t-s := by
    apply mul_right_cancel₀ hh.ne'
    exact h₁.trans h₂.symm
  have hvs : h*(u-s) ≤ 0 := by nlinarith only [hcross₀,h₁]
  have hsu : h*(s-u) ≤ 0 := by nlinarith only [hcross₁,h₂]
  have eus : u=s := by
    apply le_antisymm
    · have hs := nonpos_of_mul_nonpos_right hvs hh
      linarith
    · have hs := nonpos_of_mul_nonpos_right hsu hh
      linarith
  exact ⟨rfl,eus,by linarith⟩


theorem horizontal_max_bases_unique
    (u v s t h k M : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (huv : u ≤ v) (hst : s ≤ t) (hM : 0 < M)
    (h₁ : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint u h) (areaPoint v h) = M)
    (h₂ : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint s k) (areaPoint t k) = M)
    (hcross₀ : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint v h) (areaPoint s k) ≤ M)
    (hcross₁ : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint u h) (areaPoint t k) ≤ M) :
    h=k ∧ u=s ∧ v=t := by
  have same (a b y : ℝ) (hab : a ≤ b) (hy : 0 ≤ y) :
      erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint a y) (areaPoint b y) = (b-a)*y := by
    have he : a*y-y*b = -(b-a)*y := by ring
    simp only [erdosPurdyTwiceArea,areaPoint_zero,areaPoint_one,sub_zero,he]
    rw [abs_mul, abs_of_nonneg hy, abs_neg, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [same u v h huv hh] at h₁
  rw [same s t k hst hk] at h₂
  have hhp : 0 < h := by
    by_contra hn
    have he : h=0 := by linarith
    simp [he] at h₁
    linarith
  have hkp : 0 < k := by
    by_contra hn
    have he : k=0 := by linarith
    simp [he] at h₂
    linarith
  simp only [erdosPurdyTwiceArea,areaPoint_zero,areaPoint_one,sub_zero] at hcross₀ hcross₁
  apply equal_max_parallel_bases_unique hhp hkp h₁ h₂ hM
  · nlinarith only [(abs_le.mp hcross₀).2]
  · nlinarith only [(abs_le.mp hcross₁).1]


noncomputable def edgeCoordinates (origin : ErdosPurdyAreaPlane) (dx dy : ℝ)
    (p : ErdosPurdyAreaPlane) : ErdosPurdyAreaPlane :=
  areaPoint (dx*(p 0-origin 0)+dy*(p 1-origin 1))
    (dx*(p 1-origin 1)-dy*(p 0-origin 0))

theorem edgeCoordinates_signed_area (origin : ErdosPurdyAreaPlane) (dx dy : ℝ)
    (a b c : ErdosPurdyAreaPlane) :
    signedTwiceArea (edgeCoordinates origin dx dy a) (edgeCoordinates origin dx dy b)
      (edgeCoordinates origin dx dy c) = (dx^2+dy^2)*signedTwiceArea a b c := by
  simp only [signedTwiceArea,edgeCoordinates,areaPoint_zero,areaPoint_one]
  ring

theorem edgeCoordinates_injective (origin : ErdosPurdyAreaPlane) (dx dy : ℝ)
    (hd : dx^2+dy^2 ≠ 0) : Function.Injective (edgeCoordinates origin dx dy) := by
  intro a b he
  have hx := congrArg (fun p : ErdosPurdyAreaPlane => p 0) he
  have hy := congrArg (fun p : ErdosPurdyAreaPlane => p 1) he
  simp only [edgeCoordinates,areaPoint_zero,areaPoint_one] at hx hy
  have hx' : (dx^2+dy^2)*(a 0-b 0) = 0 := by
    linear_combination dx*hx-dy*hy
  have hy' : (dx^2+dy^2)*(a 1-b 1) = 0 := by
    linear_combination dy*hx+dx*hy
  rw [← areaPoint_eta a, ← areaPoint_eta b,
    sub_eq_zero.mp ((mul_eq_zero.mp hx').resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_left hd)]

theorem edgeCoordinates_same_height_of_parallel
    (origin p q b c : ErdosPurdyAreaPlane)
    (h : signedTwiceArea p b c = signedTwiceArea q b c) :
    edgeCoordinates origin (q 0-p 0) (q 1-p 1) b 1 =
    edgeCoordinates origin (q 0-p 0) (q 1-p 1) c 1 := by
  simp only [edgeCoordinates,areaPoint_one]
  linear_combination -max_area_segment_parallel h


theorem twice_area_swap_last (a b c : ErdosPurdyAreaPlane) :
    erdosPurdyTwiceArea a b c = erdosPurdyTwiceArea a c b := by
  unfold erdosPurdyTwiceArea
  rw [show (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0) =
    -((c 0-a 0)*(b 1-a 1)-(c 1-a 1)*(b 0-a 0)) by ring, abs_neg]

theorem exposed_edge_point_max_base_unique
    (p q x b c d e : ErdosPurdyAreaPlane) (t M : ℝ)
    (hpq : p ≠ q) (ht : 0<t) (ht' : t<1) (hM : 0<M)
    (hx : x = areaPoint ((1-t)*p 0+t*q 0) ((1-t)*p 1+t*q 1))
    (hside : ∀ a ∈ ({b,c,d,e} : Set ErdosPurdyAreaPlane),
      0 ≤ (q 0-p 0)*(a 1-p 1)-(q 1-p 1)*(a 0-p 0))
    (hpb : erdosPurdyTwiceArea p b c ≤ M) (hqb : erdosPurdyTwiceArea q b c ≤ M)
    (hpd : erdosPurdyTwiceArea p d e ≤ M) (hqd : erdosPurdyTwiceArea q d e ≤ M)
    (hb : erdosPurdyTwiceArea x b c = M) (hd : erdosPurdyTwiceArea x d e = M)
    (hcross : ∀ a ∈ ({b,c} : Set ErdosPurdyAreaPlane),
      ∀ a' ∈ ({d,e} : Set ErdosPurdyAreaPlane), erdosPurdyTwiceArea x a a' ≤ M) :
    (b=d ∧ c=e) ∨ (b=e ∧ c=d) := by
  let dx := q 0-p 0
  let dy := q 1-p 1
  let F := edgeCoordinates x dx dy
  let K := dx^2+dy^2
  have hK : 0 < K := by
    by_contra hn
    have hdx : dx = 0 := by nlinarith [sq_nonneg dx,sq_nonneg dy]
    have hdy : dy = 0 := by nlinarith [sq_nonneg dx,sq_nonneg dy]
    apply hpq
    rw [← areaPoint_eta p, ← areaPoint_eta q]
    change q 0-p 0 = 0 at hdx
    change q 1-p 1 = 0 at hdy
    rw [sub_eq_zero.mp hdx,sub_eq_zero.mp hdy]
  have hF := edgeCoordinates_injective x dx dy hK.ne'
  have hFx : F x = areaPoint 0 0 := by simp [F,edgeCoordinates]
  have scale (a a' : ErdosPurdyAreaPlane) :
      erdosPurdyTwiceArea (areaPoint 0 0) (F a) (F a') = K*erdosPurdyTwiceArea x a a' := by
    rw [← hFx]
    change |signedTwiceArea (F x) (F a) (F a')| = K*|signedTwiceArea x a a'|
    rw [edgeCoordinates_signed_area,abs_mul,abs_of_pos hK]
  have hpar₁ := (max_area_at_open_segment_forces_equal_endpoints p q b c t M ht ht'
      hpb hqb (hx ▸ hb)).1
  have hpar₂ := (max_area_at_open_segment_forces_equal_endpoints p q d e t M ht ht'
      hpd hqd (hx ▸ hd)).1
  have hy₁ : F b 1 = F c 1 := edgeCoordinates_same_height_of_parallel x p q b c hpar₁
  have hy₂ : F d 1 = F e 1 := edgeCoordinates_same_height_of_parallel x p q d e hpar₂
  have side (a : ErdosPurdyAreaPlane) (ha : a ∈ ({b,c,d,e} : Set ErdosPurdyAreaPlane)) :
      0 ≤ F a 1 := by
    have he := hside a ha
    simp only [F,edgeCoordinates,dx,dy,areaPoint_one]
    rw [hx, areaPoint_zero, areaPoint_one]
    nlinarith only [he]
  have hsides : 0 ≤ F b 1 ∧ 0 ≤ F c 1 ∧ 0 ≤ F d 1 ∧ 0 ≤ F e 1 :=
    ⟨side b (by simp),side c (by simp),side d (by simp),side e (by simp)⟩
  have Hpos := mul_pos hK hM
  have hrect {a a' z z' : ErdosPurdyAreaPlane}
      (hA : a 0 ≤ a' 0) (hB : z 0 ≤ z' 0)
      (hY : a 1=a' 1) (hZ : z 1=z' 1) (hyn : 0≤a 1) (hzn : 0≤z 1)
      (harea : erdosPurdyTwiceArea (areaPoint 0 0) a a' = K*M)
      (harea' : erdosPurdyTwiceArea (areaPoint 0 0) z z' = K*M)
      (hc₁ : erdosPurdyTwiceArea (areaPoint 0 0) a' z ≤ K*M)
      (hc₂ : erdosPurdyTwiceArea (areaPoint 0 0) a z' ≤ K*M) :
      a=z ∧ a'=z' := by
    have h := horizontal_max_bases_unique (a 0) (a' 0) (z 0) (z' 0) (a 1) (z 1) (K*M)
      hyn hzn hA hB Hpos
      (by rw [areaPoint_eta a, hY, areaPoint_eta a']; exact harea)
      (by rw [areaPoint_eta z, hZ, areaPoint_eta z']; exact harea')
      (by rw [hY,areaPoint_eta,areaPoint_eta]; exact hc₁)
      (by rw [hZ,areaPoint_eta,areaPoint_eta]; exact hc₂)
    obtain ⟨hy,hx,hx'⟩ := h
    exact ⟨by rw [← areaPoint_eta a,← areaPoint_eta z,hx,hy],
      by rw [← areaPoint_eta a',← areaPoint_eta z',hx',← hY,← hZ,hy]⟩
  have H₁ := (scale b c).trans (congrArg (K*·) hb)
  have H₂ := (scale d e).trans (congrArg (K*·) hd)
  have cros (a : ErdosPurdyAreaPlane) (ha : a ∈ ({b,c} : Set ErdosPurdyAreaPlane))
      (a' : ErdosPurdyAreaPlane) (ha' : a' ∈ ({d,e} : Set ErdosPurdyAreaPlane)) :
      erdosPurdyTwiceArea (areaPoint 0 0) (F a) (F a') ≤ K*M := by
    rw [scale]
    exact mul_le_mul_of_nonneg_left (hcross a ha a' ha') hK.le
  have H₁' := (twice_area_swap_last _ _ _).trans H₁
  have H₂' := (twice_area_swap_last _ _ _).trans H₂
  rcases le_total (F b 0) (F c 0) with hbc | hcb <;>
    rcases le_total (F d 0) (F e 0) with hde | hed
  · obtain ⟨he₁,he₂⟩ := hrect hbc hde hy₁ hy₂ hsides.1 hsides.2.2.1 H₁ H₂
      (cros c (by simp) d (by simp)) (cros b (by simp) e (by simp))
    exact Or.inl ⟨hF he₁,hF he₂⟩
  · obtain ⟨he₁,he₂⟩ := hrect hbc hed hy₁ hy₂.symm hsides.1 hsides.2.2.2 H₁ H₂'
      (cros c (by simp) e (by simp)) (cros b (by simp) d (by simp))
    exact Or.inr ⟨hF he₁,hF he₂⟩
  · obtain ⟨he₁,he₂⟩ := hrect hcb hde hy₁.symm hy₂ hsides.2.1 hsides.2.2.1 H₁' H₂
      (cros b (by simp) d (by simp)) (cros c (by simp) e (by simp))
    exact Or.inr ⟨hF he₂,hF he₁⟩
  · obtain ⟨he₁,he₂⟩ := hrect hcb hed hy₁.symm hy₂.symm hsides.2.1 hsides.2.2.2 H₁' H₂'
      (cros b (by simp) e (by simp)) (cros c (by simp) d (by simp))
    exact Or.inl ⟨hF he₂,hF he₁⟩


theorem parallel_base_same_side
    (u v s h k M : ℝ) (hM : 0 < M)
    (hbase : erdosPurdyTwiceArea (areaPoint 0 0) (areaPoint u h) (areaPoint v h) = M)
    (htest : erdosPurdyTwiceArea (areaPoint s k) (areaPoint u h) (areaPoint v h) ≤ M)
    (hk : k ≠ 0) : 0<h*k := by
  have h₁ : |v-u| * |h| = M := by
    simp only [erdosPurdyTwiceArea,areaPoint_zero,areaPoint_one,sub_zero] at hbase
    rw [← abs_mul]
    rw [show (v-u)*h = -(u*h-h*v) by ring,abs_neg]
    exact hbase
  have h₂ : |v-u| * |h-k| ≤ M := by
    simp only [erdosPurdyTwiceArea,areaPoint_zero,areaPoint_one] at htest
    rw [← abs_mul]
    rw [show (v-u)*(h-k) = -((u-s)*(h-k)-(h-k)*(v-s)) by ring,abs_neg]
    exact htest
  have hwidth : 0 < |v-u| := by
    by_contra hn
    have hz : |v-u|=0 := by linarith [abs_nonneg (v-u)]
    simp [hz] at h₁
    linarith
  have hhn : h ≠ 0 := by
    intro hz
    simp [hz] at h₁
    linarith
  have hdist : |h-k| ≤ |h| := by
    apply le_of_mul_le_mul_left _ hwidth
    linarith only [h₁,h₂]
  rcases lt_or_gt_of_ne hhn with hh | hh <;> rcases lt_or_gt_of_ne hk with ht | ht
  · exact mul_pos_of_neg_of_neg hh ht
  · rw [abs_of_neg hh, abs_of_neg (by linarith : h-k<0)] at hdist
    linarith
  · rw [abs_of_pos hh, abs_of_pos (by linarith : 0<h-k)] at hdist
    linarith
  · exact mul_pos hh ht
