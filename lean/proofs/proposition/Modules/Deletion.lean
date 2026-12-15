import PeriodicOrder

theorem open_segment_max_base_unique
    (S : Finset ErdosPurdyAreaPlane) (p q x b c d e : ErdosPurdyAreaPlane) (t M : ℝ)
    (hp : p ∈ S) (hq : q ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hxS : x ∈ S) (hpq : p ≠ q) (ht : 0<t) (ht' : t<1) (hM : 0<M)
    (hx : x = areaPoint ((1-t)*p 0+t*q 0) ((1-t)*p 1+t*q 1))
    (hmax : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, erdosPurdyTwiceArea a b c ≤ M)
    (h₁ : erdosPurdyTwiceArea x b c = M) (h₂ : erdosPurdyTwiceArea x d e = M) :
    (b=d ∧ c=e) ∨ (b=e ∧ c=d) := by
  let dx := q 0-p 0
  let dy := q 1-p 1
  let F := edgeCoordinates x dx dy
  let K := dx^2+dy^2
  have hK : 0 < K := by
    by_contra hn
    have hdx : dx=0 := by nlinarith [sq_nonneg dx,sq_nonneg dy]
    have hdy : dy=0 := by nlinarith [sq_nonneg dx,sq_nonneg dy]
    change q 0-p 0=0 at hdx
    change q 1-p 1=0 at hdy
    apply hpq
    rw [← areaPoint_eta p,← areaPoint_eta q,sub_eq_zero.mp hdx,sub_eq_zero.mp hdy]
  have hFx : F x = areaPoint 0 0 := by simp [F,edgeCoordinates]
  have scale (a a' a'' : ErdosPurdyAreaPlane) :
      erdosPurdyTwiceArea (F a) (F a') (F a'') = K*erdosPurdyTwiceArea a a' a'' := by
    change |signedTwiceArea (F a) (F a') (F a'')| = K*|signedTwiceArea a a' a''|
    rw [edgeCoordinates_signed_area,abs_mul,abs_of_pos hK]
  have hpar₁ := (max_area_at_open_segment_forces_equal_endpoints p q b c t M ht ht'
      (hmax p hp b hb c hc) (hmax q hq b hb c hc) (hx ▸ h₁)).1
  have hpar₂ := (max_area_at_open_segment_forces_equal_endpoints p q d e t M ht ht'
      (hmax p hp d hd e he) (hmax q hq d hd e he) (hx ▸ h₂)).1
  have hy₁ : F b 1 = F c 1 := edgeCoordinates_same_height_of_parallel x p q b c hpar₁
  have hy₂ : F d 1 = F e 1 := edgeCoordinates_same_height_of_parallel x p q d e hpar₂
  have flat_zero {a a' : ErdosPurdyAreaPlane} (ha : a 1=0) (ha' : a' 1=0) :
      erdosPurdyTwiceArea (areaPoint 0 0) a a' = 0 := by
    simp [erdosPurdyTwiceArea,ha,ha']
  have hdne : F d 1 ≠ 0 := by
    intro hz
    have h := scale x d e
    rw [hFx, h₂, flat_zero hz (hy₂.symm.trans hz)] at h
    linarith [mul_pos hK hM]
  have htest : erdosPurdyTwiceArea (F d) (F b) (F c) ≤ K*M := by
    rw [scale]
    exact mul_le_mul_of_nonneg_left (hmax d hd b hb c hc) hK.le
  have hbase := (scale x b c).trans (congrArg (K*·) h₁)
  rw [hFx] at hbase
  have hprod := parallel_base_same_side (F b 0) (F c 0) (F d 0) (F b 1) (F d 1)
    (K*M) (mul_pos hK hM)
    (by rw [areaPoint_eta (F b),hy₁,areaPoint_eta (F c)]; exact hbase)
    (by rw [areaPoint_eta (F d),areaPoint_eta (F b),hy₁,areaPoint_eta (F c)]; exact htest) hdne
  have hmem : ∀ a ∈ ({b,c,d,e} : Set ErdosPurdyAreaPlane), a ∈ S := by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have hcros : ∀ a ∈ ({b,c} : Set ErdosPurdyAreaPlane),
      ∀ a' ∈ ({d,e} : Set ErdosPurdyAreaPlane), erdosPurdyTwiceArea x a a' ≤ M := by
    intro a ha a' ha'
    apply hmax x hxS a (hmem a ?_) a' (hmem a' ?_)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
      tauto
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha' ⊢
      tauto
  have sideEq (y : ErdosPurdyAreaPlane) :
      F y 1 = (q 0-p 0)*(y 1-p 1)-(q 1-p 1)*(y 0-p 0) := by
    simp only [F,edgeCoordinates,dx,dy,areaPoint_one]
    rw [hx,areaPoint_zero,areaPoint_one]
    ring
  rcases mul_pos_iff.mp hprod with ⟨hp₁,hp₂⟩ | ⟨hn₁,hn₂⟩
  · apply exposed_edge_point_max_base_unique p q x b c d e t M hpq ht ht' hM hx
    · intro y hy
      rw [← sideEq]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hp₁.le
      · exact hy₁ ▸ hp₁.le
      · exact hp₂.le
      · exact hy₂ ▸ hp₂.le
    · exact hmax p hp b hb c hc
    · exact hmax q hq b hb c hc
    · exact hmax p hp d hd e he
    · exact hmax q hq d hd e he
    · exact h₁
    · exact h₂
    · exact hcros
  · have hswap : x = areaPoint ((1-(1-t))*q 0+(1-t)*p 0) ((1-(1-t))*q 1+(1-t)*p 1) := by
      rw [hx]
      congr 1 <;> ring
    apply exposed_edge_point_max_base_unique q p x b c d e (1-t) M hpq.symm
      (by linarith) (by linarith) hM hswap
    · intro y hy
      have hn : F y 1 ≤ 0 := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hn₁.le
        · exact hy₁ ▸ hn₁.le
        · exact hn₂.le
        · exact hy₂ ▸ hn₂.le
      have heq := sideEq y
      nlinarith only [heq,hn]
    · exact hmax q hq b hb c hc
    · exact hmax p hp b hb c hc
    · exact hmax q hq d hd e he
    · exact hmax p hp d hd e he
    · exact h₁
    · exact h₂
    · exact hcros


theorem equal_signed_area_points_collinear
    (p q r b c : ErdosPurdyAreaPlane) (hbc : b ≠ c)
    (hq : signedTwiceArea p b c = signedTwiceArea q b c)
    (hr : signedTwiceArea p b c = signedTwiceArea r b c) :
    Collinear ℝ ({p,q,r} : Set ErdosPurdyAreaPlane) := by
  apply (collinear_iff_of_mem (show p ∈ ({p,q,r} : Set ErdosPurdyAreaPlane) by simp)).2
  refine ⟨c-b,?_⟩
  have solve (a : ErdosPurdyAreaPlane) (ha : signedTwiceArea p b c = signedTwiceArea a b c) :
      ∃ t : ℝ, a = t • (c-b)+ᵥ p := by
    have h := max_area_segment_parallel ha
    have make (t : ℝ) (h₀ : a 0=t*(c 0-b 0)+p 0) (h₁ : a 1=t*(c 1-b 1)+p 1) :
        a=t • (c-b)+ᵥ p := by
      let x := t • (c-b)+ᵥ p
      have hx₀ : x 0 = t*(c 0-b 0)+p 0 := rfl
      have hx₁ : x 1 = t*(c 1-b 1)+p 1 := rfl
      change a=x
      rw [← areaPoint_eta a,← areaPoint_eta x,hx₀,hx₁,h₀,h₁]
    by_cases hx : c 0-b 0=0
    · have hy : c 1-b 1 ≠ 0 := by
        intro hzero
        apply hbc
        rw [← areaPoint_eta b,← areaPoint_eta c,sub_eq_zero.mp hx,sub_eq_zero.mp hzero]
      have ha0 : a 0-p 0=0 := by
        rw [hx,mul_zero,sub_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hy
      let t := (a 1-p 1)/(c 1-b 1)
      have ht : t*(c 1-b 1)=a 1-p 1 := div_mul_cancel₀ _ hy
      exact ⟨t,make t (by rw [hx,mul_zero]; linarith) (by linarith)⟩
    · let t := (a 0-p 0)/(c 0-b 0)
      have ht : t*(c 0-b 0)=a 0-p 0 := div_mul_cancel₀ _ hx
      have hmul : (a 1-p 1-t*(c 1-b 1))*(c 0-b 0)=0 := by nlinarith only [h,congrArg (fun z : ℝ => z*(c 1-b 1)) ht]
      have hzero := (mul_eq_zero.mp hmul).resolve_right hx
      exact ⟨t,make t (by linarith) (by linarith)⟩
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact solve _ rfl
  · exact solve _ hq
  · exact solve _ hr


theorem convex_combination_cases (S : Set ErdosPurdyAreaPlane) (x : ErdosPurdyAreaPlane)
    (hx : x ∈ convexHull ℝ S) (hnot : x ∉ S) :
    (∃ p ∈ S, ∃ q ∈ S, ∃ t : ℝ, p ≠ q ∧ 0<t ∧ t<1 ∧
      x = areaPoint ((1-t)*p 0+t*q 0) ((1-t)*p 1+t*q 1)) ∨
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ u v w : ℝ,
      AffineIndependent ℝ ![p,q,r] ∧ 0<u ∧ 0<v ∧ 0<w ∧ u+v+w=1 ∧
      x = areaPoint (u*p 0+v*q 0+w*r 0) (u*p 1+v*q 1+w*r 1)) := by
  classical
  obtain ⟨ι,_,z,w,hz,hind,hw,hs,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hbound : Fintype.card ι ≤ 3 := by
    have h := hind.card_le_finrank_succ
    have hfin : Module.finrank ℝ ErdosPurdyAreaPlane = 2 := by simp [ErdosPurdyAreaPlane]
    have hf := (vectorSpan ℝ (Set.range z)).finrank_le
    omega
  generalize hcard : Fintype.card ι = n at hbound
  let e : Fin n ≃ ι := (finCongr hcard.symm).trans (Fintype.equivFin ι).symm
  let p := z ∘ e
  let m := w ∘ e
  have hp (i : Fin n) : p i ∈ S := hz ⟨e i,rfl⟩
  have hpos (i : Fin n) : (0 : ℝ) < m i := hw (e i)
  have hs' : ∑ i, m i = 1 := by
    rw [show (∑ i, m i) = ∑ i, w i by exact e.sum_comp w]
    exact hs
  have hx'' : ∑ i, m i • p i = x := by
    rw [show (∑ i, m i • p i) = ∑ i, w i • z i by exact e.sum_comp (fun i : ι => w i • z i)]
    exact hx'
  have hi : AffineIndependent ℝ p := (affineIndependent_equiv e).2 hind
  have hcases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp at hs'
  · have eqm : m 0 = 1 := by simpa [Fin.sum_univ_succ] using hs'
    have eqp : p 0 = x := by simpa [Fin.sum_univ_succ,eqm] using hx''
    exact (hnot (eqp ▸ hp 0)).elim
  · left
    have hm₀ := hpos 0
    have hm₁ := hpos 1
    have hsum : m 0+m 1=1 := by simpa [Fin.sum_univ_succ] using hs'
    have hvec : m 0 • p 0+m 1 • p 1=x := by simpa [Fin.sum_univ_succ] using hx''
    refine ⟨p 0,hp 0,p 1,hp 1,m 1,hi.injective.ne (by decide),hm₁,by linarith,?_⟩
    have hm : 1-m 1=m 0 := by linarith
    rw [hm,← hvec]
    exact (areaPoint_eta _).symm
  · right
    have hsum : m 0+m 1+m 2=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hs'
    have hvec : m 0 • p 0+m 1 • p 1+m 2 • p 2=x := by simpa [Fin.sum_univ_succ,add_assoc] using hx''
    refine ⟨p 0,hp 0,p 1,hp 1,p 2,hp 2,m 0,m 1,m 2,?_,hpos 0,hpos 1,hpos 2,hsum,?_⟩
    · have heq : (![p 0,p 1,p 2] : Fin 3 → ErdosPurdyAreaPlane)=p := by
        funext i
        fin_cases i <;> rfl
      exact heq.symm ▸ hi
    · rw [← hvec]
      exact (areaPoint_eta _).symm


theorem twice_area_cycle (a b c : ErdosPurdyAreaPlane) :
    erdosPurdyTwiceArea a b c = erdosPurdyTwiceArea c a b :=
  congrArg abs (signed_area_cycle _ _ _)

theorem twice_area_positive_ne {a b c : ErdosPurdyAreaPlane}
    (h : 0 < erdosPurdyTwiceArea a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hfirst {x y : ErdosPurdyAreaPlane} : erdosPurdyTwiceArea x x y = 0 := by
    simp [erdosPurdyTwiceArea]
  refine ⟨fun h₁ => ?_,fun h₂ => ?_,fun h₃ => ?_⟩
  · subst b
    rw [hfirst] at h
    exact (lt_irrefl 0 h)
  · subst c
    rw [twice_area_swap_last,hfirst] at h
    exact (lt_irrefl 0 h)
  · subst c
    rw [twice_area_cycle,twice_area_swap_last,hfirst] at h
    exact (lt_irrefl 0 h)

noncomputable def maxTriangleFamily (S : Finset ErdosPurdyAreaPlane) (M : ℝ) :
    Finset (Finset ErdosPurdyAreaPlane) :=
  (S.powersetCard 3).filter (fun T =>
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, erdosPurdyTwiceArea a b c = M)

theorem maxTriangleFamily_at_global_max (S : Finset ErdosPurdyAreaPlane) (M : ℝ)
    (hM : 0<M) (hmax : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, erdosPurdyTwiceArea a b c ≤ M)
    (hatt : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, erdosPurdyTwiceArea a b c=M) :
    erdosPurdyMaximumAreaCount S = (maxTriangleFamily S M).card := by
  classical
  obtain ⟨u,hu,v,hv,w,hw,he⟩ := hatt
  unfold erdosPurdyMaximumAreaCount maxTriangleFamily
  congr 1
  ext T
  constructor
  · intro hT
    obtain ⟨hsub,a,ha,b,hb,c,hc,_,hbound⟩ := Finset.mem_filter.mp hT
    have hTS := (Finset.mem_powersetCard.mp hsub).1
    apply Finset.mem_filter.mpr
    exact ⟨hsub,a,ha,b,hb,c,hc,
      le_antisymm (hmax a (hTS ha) b (hTS hb) c (hTS hc)) (he ▸ hbound u hu v hv w hw)⟩
  · intro hT
    obtain ⟨hsub,a,ha,b,hb,c,hc,harea⟩ := Finset.mem_filter.mp hT
    apply Finset.mem_filter.mpr
    exact ⟨hsub,a,ha,b,hb,c,hc,harea.symm ▸ hM,harea ▸ hmax⟩

theorem maxTriangleFamily_vertex {S T : Finset ErdosPurdyAreaPlane}
    {M : ℝ} (hM : 0<M) (hT : T ∈ maxTriangleFamily S M)
    {x : ErdosPurdyAreaPlane} (hx : x ∈ T) :
    ∃ b ∈ T, ∃ c ∈ T, erdosPurdyTwiceArea x b c = M := by
  classical
  obtain ⟨ht,a,ha,b,hb,c,hc,harea⟩ := Finset.mem_filter.mp hT
  have hpos : 0 < erdosPurdyTwiceArea a b c := harea.symm ▸ hM
  obtain ⟨hab,hac,hbc⟩ := twice_area_positive_ne hpos
  have hcard := (Finset.mem_powersetCard.mp ht).2
  have heq : ({a,b,c} : Finset ErdosPurdyAreaPlane)=T := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    · simp [hcard,Finset.card_insert_of_notMem,hab,hac,hbc]
  rw [← heq] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨b,hb,c,hc,harea⟩
  · exact ⟨c,hc,a,ha,(twice_area_cycle _ _ _).trans (twice_area_cycle _ _ _) |>.symm.trans harea⟩
  · exact ⟨a,ha,b,hb,(twice_area_cycle _ _ _).symm.trans harea⟩


theorem nonextreme_vertex_removal
    (S : Finset ErdosPurdyAreaPlane) (x : ErdosPurdyAreaPlane) (hxS : x ∈ S)
    (hx : x ∈ convexHull ℝ (↑(S.erase x) : Set ErdosPurdyAreaPlane))
    (M : ℝ) (hM : 0<M) (hmax : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, erdosPurdyTwiceArea a b c ≤ M)
    (hatt : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, erdosPurdyTwiceArea a b c=M) :
    erdosPurdyMaximumAreaCount S ≤ erdosPurdyMaximumAreaCount (S.erase x) + 1 := by
  classical
  let R := S.erase x
  let T := maxTriangleFamily S M
  have sub : R ⊆ S := Finset.erase_subset _ _
  have hxR : x ∉ R := Finset.notMem_erase _ _
  have posBase {b c : ErdosPurdyAreaPlane} (h : erdosPurdyTwiceArea x b c=M) :
      b ≠ x ∧ c ≠ x ∧ b ≠ c := by
    obtain ⟨h₁,h₂,h₃⟩ := twice_area_positive_ne (h.symm ▸ hM)
    exact ⟨h₁.symm,h₂.symm,h₃⟩
  have C := convex_combination_cases (↑R) x hx hxR
  have base_data :
      (∀ b ∈ S, ∀ c ∈ S, erdosPurdyTwiceArea x b c = M →
        ∃ a ∈ R, erdosPurdyTwiceArea a b c = M) ∧
      (∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S,
        erdosPurdyTwiceArea x b c = M → erdosPurdyTwiceArea x d e = M →
        (b=d ∧ c=e) ∨ (b=e ∧ c=d)) := by
    rcases C with ⟨p,hp,q,hq,t,hpq,ht,ht',heq⟩ | ⟨p,hp,q,hq,r,hr,u,v,w,hi,hu,hv,hw,hs,heq⟩
    · constructor
      · intro b hb c hc h
        have K := max_area_at_open_segment_forces_equal_endpoints p q b c t M ht ht'
          (hmax p (sub hp) b hb c hc) (hmax q (sub hq) b hb c hc) (heq ▸ h)
        exact ⟨p,hp,K.2⟩
      · intro b hb c hc d hd e he h₁ h₂
        exact open_segment_max_base_unique S p q x b c d e t M
          (sub hp) (sub hq) hb hc hd he hxS hpq ht ht' hM heq hmax h₁ h₂
    · have impossible (b c : ErdosPurdyAreaPlane) (hb : b ∈ S) (hc : c ∈ S)
          (h : erdosPurdyTwiceArea x b c=M) : False := by
        have hbc := (posBase h).2.2
        change |signedTwiceArea x b c|=M at h
        rw [heq,signed_area_affine_combination p q r b c u v w hs] at h
        obtain ⟨e₁,e₂⟩ := max_area_at_positive_combination_forces_equal_values _ _ _ u v w M hu hv hw hs
          (hmax p (sub hp) b hb c hc) (hmax q (sub hq) b hb c hc) (hmax r (sub hr) b hb c hc) h
        exact (affineIndependent_iff_not_collinear_set.mp hi)
          (equal_signed_area_points_collinear p q r b c
            hbc
            e₁ (e₁.trans e₂))
      exact ⟨fun b hb c hc h => (impossible b c hb hc h).elim,
        fun b hb c hc _ _ _ _ h _ => (impossible b c hb hc h).elim⟩
  have hattR : ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, erdosPurdyTwiceArea a b c=M := by
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := hatt
    have hpos : 0 < erdosPurdyTwiceArea a b c := h.symm ▸ hM
    have reach {p q : ErdosPurdyAreaPlane} (hp : p ∈ S) (hq : q ∈ S)
        (h : erdosPurdyTwiceArea x p q=M) : ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, erdosPurdyTwiceArea a b c=M := by
      obtain ⟨a,ha,hea⟩ := base_data.1 p hp q hq h
      obtain ⟨h₁,h₂,_⟩ := posBase h
      exact ⟨a,ha,p,Finset.mem_erase.mpr ⟨h₁,hp⟩,q,Finset.mem_erase.mpr ⟨h₂,hq⟩,hea⟩
    by_cases ha' : a=x
    · subst a
      exact reach hb hc h
    by_cases hb' : b=x
    · subst b
      exact reach hc ha ((twice_area_cycle _ _ _).trans h)
    by_cases hc' : c=x
    · subst c
      exact reach ha hb ((twice_area_cycle _ _ _).symm.trans h)
    exact ⟨a,Finset.mem_erase.mpr ⟨ha',ha⟩,b,Finset.mem_erase.mpr ⟨hb',hb⟩,
      c,Finset.mem_erase.mpr ⟨hc',hc⟩,h⟩
  rw [maxTriangleFamily_at_global_max S M hM hmax hatt,
    maxTriangleFamily_at_global_max R M hM (fun a ha b hb c hc => hmax a (sub ha) b (sub hb) c (sub hc)) hattR]
  have inc {A : Finset ErdosPurdyAreaPlane} (hA : A ∈ T) : A ⊆ S ∧ A.card=3 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
  let affected := T.filter (fun A => x ∈ A)
  have hcard : affected.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro A hA B hB
    obtain ⟨ha,hax⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,hbx⟩ := Finset.mem_filter.mp hB
    obtain ⟨p,hp,q,hq,hAarea⟩ := maxTriangleFamily_vertex hM ha hax
    obtain ⟨r,hr,s,hs,hBarea⟩ := maxTriangleFamily_vertex hM hb hbx
    have triple {A : Finset ErdosPurdyAreaPlane} {p q : ErdosPurdyAreaPlane}
        (hA : A ∈ T) (hx : x ∈ A) (hp : p ∈ A) (hq : q ∈ A) (h : erdosPurdyTwiceArea x p q=M) :
        ({x,p,q} : Finset ErdosPurdyAreaPlane)=A := by
      obtain ⟨h₁,h₂,h₃⟩ := posBase h
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx
        · exact hp
        · exact hq
      · simp [(inc hA).2,Finset.card_insert_of_notMem,h₁.symm,h₂.symm,h₃]
    rw [← triple ha hax hp hq hAarea,← triple hb hbx hr hs hBarea]
    rcases base_data.2 p ((inc ha).1 hp) q ((inc ha).1 hq) r ((inc hb).1 hr) s ((inc hb).1 hs)
      hAarea hBarea with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂]
      ext y
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
  have cover : T ⊆ maxTriangleFamily R M ∪ affected := by
    intro A hA
    apply Finset.mem_union.mpr
    by_cases hax : x ∈ A
    · exact Or.inr (Finset.mem_filter.mpr ⟨hA,hax⟩)
    · left
      obtain ⟨ha,hrest⟩ := Finset.mem_filter.mp hA
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_,(inc hA).2⟩,hrest⟩
      intro p hp
      exact Finset.mem_erase.mpr ⟨fun h => hax (h ▸ hp),(inc hA).1 hp⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hcard _))
