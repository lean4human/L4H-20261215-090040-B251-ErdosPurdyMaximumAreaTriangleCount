import RadialOrder

theorem periodic_orientation_of_sorted
    (v : ℤ → ErdosPurdyAreaPlane) (n : ℤ) (hn : 0 < n)
    (hper : ∀ i k : ℤ, v (i+k*n) = v i)
    (hsorted : ∀ i j k, 0 ≤ i → i < j → j < k → k < n →
      0 < signedTwiceArea (v i) (v j) (v k)) :
    ∀ i j k, i < j → j < k → k < i+n → 0 < signedTwiceArea (v i) (v j) (v k) := by
  intro i j k hij hjk hspan
  let d := -(i/n)
  let a := i+d*n
  let b := j+d*n
  let c := k+d*n
  have haeq : a = i%n := by
    dsimp [a,d]
    have h := Int.emod_add_ediv_mul i n
    nlinarith only [h]
  have ha0 : 0 ≤ a := by rw [haeq]; exact Int.emod_nonneg _ hn.ne'
  have han : a < n := by rw [haeq]; exact Int.emod_lt_of_pos _ hn
  have hab : a < b := by dsimp only [a,b]; omega
  have hbc : b < c := by dsimp only [b,c]; omega
  have hca : c < a+n := by dsimp only [c,a]; omega
  have va : v a = v i := hper i d
  have vb : v b = v j := hper j d
  have vc : v c = v k := hper k d
  have minusPeriod (x : ℤ) : v (x-n) = v x := by
    simpa only [neg_one_mul, sub_eq_add_neg] using hper x (-1)
  rw [← va,← vb,← vc]
  by_cases hc : c<n
  · exact hsorted a b c ha0 hab hbc hc
  by_cases hb : b<n
  · have h := hsorted (c-n) a b (by omega) (by omega) hab hb
    rwa [minusPeriod, ← signed_area_cycle] at h
  · have h := hsorted (b-n) (c-n) a (by omega) (by omega) (by omega) han
    rwa [minusPeriod,minusPeriod,signed_area_cycle] at h


theorem area_count_of_linear_enumeration (S : Finset ErdosPurdyAreaPlane)
    (hn : 0<S.card) (e : Fin S.card ≃ (↑S : Type))
    (hsorted : ∀ i j k : Fin S.card, i < j → j < k →
      0 < signedTwiceArea (e i) (e j) (e k)) :
    erdosPurdyMaximumAreaCount S ≤ S.card := by
  classical
  let n := S.card
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hto (i : ℤ) : (i%(n : ℤ)).toNat < n := by
    have h0 := Int.emod_nonneg i hnZ.ne'
    have h1 := Int.emod_lt_of_pos i hnZ
    omega
  let ind := fun i : ℤ => (⟨(i%(n:ℤ)).toNat,hto i⟩ : Fin n)
  let v := fun i : ℤ => (e (ind i) : ErdosPurdyAreaPlane)
  have vMem (i : ℤ) : v i ∈ S := (e (ind i)).2
  have vPer (i k : ℤ) : v (i+k*(n:ℤ))=v i := by
    have h : ind (i+k*(n:ℤ)) = ind i := by
      apply Fin.ext
      simp [ind]
    exact congrArg (fun j => (e j : ErdosPurdyAreaPlane)) h
  have vCast (i : Fin n) : v (i.val : ℤ) = (e i : ErdosPurdyAreaPlane) := by
    have hi : ind (i.val : ℤ) = i := by
      apply Fin.ext
      change (((i.val : ℤ) % (n : ℤ)).toNat) = i.val
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)]
      simp
    exact congrArg (fun j => (e j : ErdosPurdyAreaPlane)) hi
  apply area_count_of_cyclic_enumeration S v n hn vMem vPer
  · apply periodic_orientation_of_sorted v n hnZ vPer
    intro i j k hi hij hjk hkn
    have hj : 0 ≤ j := by omega
    have hk : 0 ≤ k := by omega
    have keys (a : ℤ) (h₀ : 0≤a) (h₁ : a<n) : ((ind a).val : ℤ) = a := by
      change (((a % (n : ℤ)).toNat : ℕ) : ℤ) = a
      rw [Int.emod_eq_of_lt h₀ h₁,Int.toNat_of_nonneg h₀]
    have hi' := keys i hi (by omega)
    have hj' := keys j hj (by omega)
    have hk' := keys k hk hkn
    exact hsorted (ind i) (ind j) (ind k) (by change (ind i).val < (ind j).val; omega)
      (by change (ind j).val < (ind k).val; omega)
  · intro T hTS hT
    let emb : Fin n ↪ ErdosPurdyAreaPlane :=
      e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    let U := (Finset.univ : Finset (Fin n)).filter fun i => emb i ∈ T
    have hmap : U.map emb = T := by
      ext a
      constructor
      · intro ha
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
        exact (Finset.mem_filter.mp hi).2
      · intro ha
        let i := e.symm ⟨a,hTS ha⟩
        have he : emb i = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,hTS ha⟩)
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ ha⟩,he⟩
    have hU : U.card = 3 := by rw [← hT,← hmap,Finset.card_map]
    let s := U.orderEmbOfFin hU
    have hs : ({s 0,s 1,s 2} : Finset (Fin n)) = U := by
      have h := U.image_orderEmbOfFin_univ hU
      change Finset.univ.image s = U at h
      rwa [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide, Finset.image_insert,Finset.image_insert,Finset.image_singleton] at h
    refine ⟨((s 0).val : ℤ),((s 1).val : ℤ),((s 2).val : ℤ),?_,?_,?_,?_⟩
    · exact_mod_cast s.strictMono (by decide : (0 : Fin 3)<1)
    · exact_mod_cast s.strictMono (by decide : (1 : Fin 3)<2)
    · have := (s 2).isLt
      omega
    · rw [vCast,vCast,vCast, ← hmap,← hs, Finset.map_insert,Finset.map_insert,Finset.map_singleton]
      rfl


theorem area_count_of_only_extreme_points (S : Finset ErdosPurdyAreaPlane)
    (hext : ∀ p ∈ S, p ∉ convexHull ℝ (↑(S.erase p) : Set ErdosPurdyAreaPlane)) :
    erdosPurdyMaximumAreaCount S ≤ S.card := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨l, hl⟩ := exists_injective_height S
    let height := fun p : ErdosPurdyAreaPlane => p 1+l*p 0
    obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hS height
    have haMin {q : ErdosPurdyAreaPlane} (hq : q ∈ S.erase a) : height a < height q := by
      obtain ⟨hne,hqS⟩ := Finset.mem_erase.mp hq
      have hle := Finset.inf'_le (s := S) height hqS
      rw [hmin] at hle
      exact lt_of_le_of_ne hle (fun h => hne (hl ha hqS h).symm)
    have hgt : ∀ p ∈ S.erase a, 0 < radialCoords l a p 1 := by
      intro p hp
      have h := haMin hp
      change a 1+l*a 0 < p 1+l*p 0 at h
      simp only [radialCoords,areaPoint_one]
      linarith only [h]
    let angle := fun p : ErdosPurdyAreaPlane => radialCoords l a p 0 / radialCoords l a p 1
    obtain ⟨haInj,hbefore,htriple⟩ := radial_sort_keys_and_orientation S a ha l hgt hl hext
    change Set.InjOn angle ↑(S.erase a) at haInj
    have hbounded : BddBelow (↑((S.erase a).image fun p => -angle p) : Set ℝ) :=
      (Finset.finite_toSet _).bddBelow
    obtain ⟨b,hb⟩ := hbounded
    let key := fun p : ErdosPurdyAreaPlane => if p=a then b-1 else -angle p
    have hle {p : ErdosPurdyAreaPlane} (hp : p ∈ S.erase a) : b ≤ -angle p :=
      hb (Finset.mem_image_of_mem _ hp)
    have haFirst {p : ErdosPurdyAreaPlane} (hp : p ∈ S.erase a) : key a < key p := by
      have hne := (Finset.mem_erase.mp hp).1
      simp only [key, if_pos rfl, if_neg hne]
      linarith only [hle hp]
    have hkey : Set.InjOn key (↑S : Set ErdosPurdyAreaPlane) := by
      intro p hp q hq heq
      by_cases hpa : p=a
      · subst p
        by_contra hne
        exact (ne_of_lt (haFirst (Finset.mem_erase.mpr ⟨Ne.symm hne,hq⟩))) heq
      by_cases hqa : q=a
      · subst q
        exact False.elim ((ne_of_lt (haFirst (Finset.mem_erase.mpr ⟨hpa,hp⟩))) heq.symm)
      apply haInj (Finset.mem_erase.mpr ⟨hpa,hp⟩) (Finset.mem_erase.mpr ⟨hqa,hq⟩)
      simpa only [key,if_neg hpa,if_neg hqa,neg_inj] using heq
    let keys := S.image key
    have hc : keys.card = S.card := Finset.card_image_of_injOn hkey
    let fromS : (↑S : Type) → (↑keys : Type) := fun p => ⟨key p,Finset.mem_image_of_mem _ p.2⟩
    let equivS : (↑S : Type) ≃ (↑keys : Type) :=
      Equiv.ofBijective fromS ⟨fun x y h => Subtype.ext (hkey x.2 y.2 (congrArg Subtype.val h)),
        fun y => by
          obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp y.2
          exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩⟩
    let order := keys.orderIsoOfFin hc
    let e := order.toEquiv.trans equivS.symm
    have hsort {i j : Fin S.card} (h : i < j) : key (e i) < key (e j) := by
      have he (m : Fin S.card) : key (e m) = (order m : ℝ) := by
        have eq := equivS.apply_symm_apply (order m)
        exact congrArg Subtype.val eq
      rw [he,he]
      exact order.strictMono h
    apply area_count_of_linear_enumeration S (Finset.card_pos.mpr hS) e
    intro i j k hij hjk
    have hij' := hsort hij
    have hjk' := hsort hjk
    have notAnchor {p q : ErdosPurdyAreaPlane} (hp : p ∈ S) (h : key p < key q) :
        q ≠ a := by
      intro hq
      subst q
      by_cases hpa : p=a
      · exact (lt_irrefl _ (hpa ▸ h))
      · exact (not_lt_of_ge (haFirst (Finset.mem_erase.mpr ⟨hpa,hp⟩)).le) h
    have ej : (e j : ErdosPurdyAreaPlane) ≠ a := notAnchor (e i).2 hij'
    have ek : (e k : ErdosPurdyAreaPlane) ≠ a := notAnchor (e j).2 hjk'
    have hjS : (e j : ErdosPurdyAreaPlane) ∈ S.erase a := Finset.mem_erase.mpr ⟨ej,(e j).2⟩
    have hkS : (e k : ErdosPurdyAreaPlane) ∈ S.erase a := Finset.mem_erase.mpr ⟨ek,(e k).2⟩
    have hjkAngle : angle (e k) < angle (e j) := by
      simpa only [key,if_neg ej,if_neg ek,neg_lt_neg_iff] using hjk'
    by_cases ei : (e i : ErdosPurdyAreaPlane) = a
    · rw [ei]
      exact hbefore _ hjS _ hkS hjkAngle
    · exact htriple _ (Finset.mem_erase.mpr ⟨ei,(e i).2⟩) _ hjS _ hkS
        (by simpa only [key,if_neg ei,if_neg ej,neg_lt_neg_iff] using hij') hjkAngle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [erdosPurdyMaximumAreaCount]
