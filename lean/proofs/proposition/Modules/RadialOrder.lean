import ConvexOrder

theorem radial_orientation_or_positive_combination
    (px py qx qy rx ry : ℝ) (hp : 0<py) (hq : 0<qy) (hr : 0<ry)
    (hpq : qx/qy < px/py) (hqr : rx/ry < qx/qy) :
    0 < signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) ∨
    ∃ u w : ℝ, 0<u ∧ 0<w ∧ u+w≤1 ∧
      qx=u*px+w*rx ∧ qy=u*py+w*ry := by
  let D := px*ry-py*rx
  have order {x y z t : ℝ} (hy : 0<y) (ht : 0<t) (h : z/t < x/y) :
      0<x*t-y*z := by
    have h' := (div_lt_div_iff₀ ht hy).mp h
    linarith
  have hD : 0<D := order hp hr (hqr.trans hpq)
  let u := (qx*ry-qy*rx)/D
  let w := (px*qy-py*qx)/D
  have hu : 0<u := div_pos (order hq hr hqr) hD
  have hw : 0<w := div_pos (order hp hq hpq) hD
  have xu : qx=u*px+w*rx := by
    dsimp [u,w]
    field_simp [hD.ne']
    dsimp [D]
    ring
  have yu : qy=u*py+w*ry := by
    dsimp [u,w]
    field_simp [hD.ne']
    dsimp [D]
    ring
  by_cases h : 0 < signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry)
  · exact Or.inl h
  · right
    refine ⟨u,w,hu,hw,?_,xu,yu⟩
    have he : signedTwiceArea (areaPoint px py) (areaPoint qx qy) (areaPoint rx ry) =
        D*(u+w-1) := by
      simp only [signedTwiceArea, areaPoint_zero, areaPoint_one]
      rw [xu,yu]
      dsimp [D]
      ring
    rw [he] at h
    have ht := nonpos_of_mul_nonpos_right (le_of_not_gt h) hD
    linarith


theorem exists_injective_height (S : Finset ErdosPurdyAreaPlane) :
    ∃ a : ℝ, Set.InjOn (fun p : ErdosPurdyAreaPlane => p 1+a*p 0) (S : Set ErdosPurdyAreaPlane) := by
  classical
  let bad := S.offDiag.image (fun p : ErdosPurdyAreaPlane × ErdosPurdyAreaPlane =>
    (p.2 1-p.1 1)/(p.1 0-p.2 0))
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a,?_⟩
  intro p hp q hq he
  change p 1+a*p 0=q 1+a*q 0 at he
  by_contra hne
  have hx : p 0 ≠ q 0 := by
    intro h
    have hy : p 1=q 1 := by rw [h] at he; linarith
    apply hne
    rw [← areaPoint_eta p,← areaPoint_eta q,h,hy]
  apply ha
  refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,hne⟩,?_⟩
  change (q 1-p 1)/(p 0-q 0)=a
  apply (div_eq_iff (sub_ne_zero.mpr hx)).2
  linarith only [he]


noncomputable def radialCoords (l : ℝ) (a p : ErdosPurdyAreaPlane) :=
  areaPoint (p 0-a 0) (p 1-a 1+l*(p 0-a 0))

theorem radialCoords_signed (l : ℝ) (a p q r : ErdosPurdyAreaPlane) :
    signedTwiceArea (radialCoords l a p) (radialCoords l a q) (radialCoords l a r) =
      signedTwiceArea p q r := by
  simp only [radialCoords,signedTwiceArea,areaPoint_zero,areaPoint_one]
  ring

theorem radialCoords_convex_combination (S : Set ErdosPurdyAreaPlane)
    (l u w : ℝ) (a p q r : ErdosPurdyAreaPlane)
    (ha : a ∈ S) (hp : p ∈ S) (hr : r ∈ S)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hs : u+w ≤ 1)
    (hx : radialCoords l a q 0 = u*radialCoords l a p 0+w*radialCoords l a r 0)
    (hy : radialCoords l a q 1 = u*radialCoords l a p 1+w*radialCoords l a r 1) :
    q ∈ convexHull ℝ S := by
  let weights : Fin 3 → ℝ := ![1-u-w,u,w]
  let pts : Fin 3 → ErdosPurdyAreaPlane := ![a,p,r]
  apply mem_convexHull_of_exists_fintype weights pts
  · intro i
    fin_cases i <;> simp [weights] <;> linarith
  · simp [Fin.sum_univ_succ,weights]
  · intro i
    fin_cases i <;> simp [pts,ha,hp,hr]
  · have h₀ : (1-u-w)*a 0+u*p 0+w*r 0=q 0 := by
      simp only [radialCoords,areaPoint_zero] at hx
      linarith only [hx]
    have h₁ : (1-u-w)*a 1+u*p 1+w*r 1=q 1 := by
      simp only [radialCoords,areaPoint_zero,areaPoint_one] at hx hy
      linear_combination -hy+l*hx
    have hsum : (∑ i, weights i • pts i) = (1-u-w) • a+u • p+w • r := by
      simp [Fin.sum_univ_succ,weights,pts,add_assoc]
    rw [hsum]
    have comp (i : Fin 2) :
        ((1-u-w) • a+u • p+w • r) i = (1-u-w)*a i+u*p i+w*r i := rfl
    rw [← areaPoint_eta ((1-u-w) • a+u • p+w • r), comp 0, comp 1, h₀, h₁, areaPoint_eta]


theorem radial_sort_keys_and_orientation
    (S : Finset ErdosPurdyAreaPlane) (a : ErdosPurdyAreaPlane) (ha : a ∈ S) (l : ℝ)
    (hgt : ∀ p ∈ S.erase a, 0 < radialCoords l a p 1)
    (hheight : Set.InjOn (fun p => p 1+l*p 0) (S : Set ErdosPurdyAreaPlane))
    (hext : ∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set ErdosPurdyAreaPlane)) :
    let key := fun p : ErdosPurdyAreaPlane => radialCoords l a p 0 / radialCoords l a p 1
    Set.InjOn key (↑(S.erase a) : Set ErdosPurdyAreaPlane) ∧
      (∀ p ∈ S.erase a, ∀ q ∈ S.erase a, key q < key p → 0 < signedTwiceArea a p q) ∧
      (∀ p ∈ S.erase a, ∀ q ∈ S.erase a, ∀ r ∈ S.erase a,
        key q < key p → key r < key q → 0 < signedTwiceArea p q r) := by
  let F := radialCoords l a
  let key := fun p : ErdosPurdyAreaPlane => F p 0 / F p 1
  have hFa : F a = areaPoint 0 0 := by simp [F,radialCoords]
  have hmember {p : ErdosPurdyAreaPlane} (hp : p ∈ S.erase a) : p ∈ S :=
    (Finset.mem_erase.mp hp).2
  have hnot {p : ErdosPurdyAreaPlane} (hp : p ∈ S.erase a) : p ≠ a :=
    (Finset.mem_erase.mp hp).1
  have same_ray_absurd {p q : ErdosPurdyAreaPlane} (hp : p ∈ S.erase a) (hq : q ∈ S.erase a)
      (h : key p = key q) (hy : F p 1 < F q 1) : False := by
    let u := F p 1 / F q 1
    have hu : 0 ≤ u := div_nonneg (hgt p hp).le (hgt q hq).le
    have hu1 : u ≤ 1 := (div_le_iff₀ (hgt q hq)).2 (by linarith)
    have hX : F p 0 = u*F q 0 := by
      have hprod := (div_eq_div_iff (hgt p hp).ne' (hgt q hq).ne').mp h
      have hq0 : F q 1 ≠ 0 := (hgt q hq).ne'
      change F p 0 * F q 1 = F q 0 * F p 1 at hprod
      calc
        F p 0 = (F q 0 * F p 1) / F q 1 := (eq_div_iff hq0).2 hprod
        _ = u * F q 0 := by dsimp only [u]; ring
    have hY : F p 1 = u*F q 1 := by
      have hq0 : F q 1 ≠ 0 := (hgt q hq).ne'
      exact ((div_mul_cancel₀ (F p 1) hq0)).symm
    apply hext p (hmember hp)
    apply radialCoords_convex_combination (↑(S.erase p)) l u 0 a q p a
      (Finset.mem_erase.mpr ⟨(hnot hp).symm,ha⟩)
      (Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt hy) (congrArg (fun x => F x 1) eq).symm,hmember hq⟩)
      (Finset.mem_erase.mpr ⟨(hnot hp).symm,ha⟩) hu (by norm_num)
    · simpa using hu1
    · simpa using hX
    · simpa using hY
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq hk
    rcases lt_trichotomy (F p 1) (F q 1) with hy | hy | hy
    · exact (same_ray_absurd hp hq hk hy).elim
    · apply hheight (hmember hp) (hmember hq)
      simp only [F,radialCoords,areaPoint_one] at hy
      linarith only [hy]
    · exact (same_ray_absurd hq hp hk.symm hy).elim
  · intro p hp q hq hkey
    have hk := (div_lt_div_iff₀ (hgt q hq) (hgt p hp)).mp hkey
    rw [← radialCoords_signed l a a p q]
    change 0 < signedTwiceArea (F a) (F p) (F q)
    rw [hFa, ← areaPoint_eta (F p), ← areaPoint_eta (F q)]
    simp only [signedTwiceArea,areaPoint_zero,areaPoint_one,sub_zero]
    linarith only [hk]
  · intro p hp q hq r hr hpq hqr
    have h := radial_orientation_or_positive_combination
      (F p 0) (F p 1) (F q 0) (F q 1) (F r 0) (F r 1)
      (hgt p hp) (hgt q hq) (hgt r hr) hpq hqr
    rcases h with hor | ⟨u,w,hu,hw,hs,hx,hy⟩
    · simpa only [areaPoint_eta,F,radialCoords_signed] using hor
    · exfalso
      apply hext q (hmember hq)
      apply radialCoords_convex_combination ↑(S.erase q) l u w a p q r
        (Finset.mem_erase.mpr ⟨(hnot hq).symm,ha⟩)
        (Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt hpq) (congrArg key eq).symm,hmember hp⟩)
        (Finset.mem_erase.mpr ⟨fun eq => (ne_of_lt hqr) (congrArg key eq),hmember hr⟩)
        hu.le hw.le hs hx hy
