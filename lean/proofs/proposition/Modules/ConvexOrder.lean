import Caps
import CyclicLifts

theorem signed_area_swap_last (a b c : ErdosPurdyAreaPlane) :
    signedTwiceArea a b c = -signedTwiceArea a c b := by
  unfold signedTwiceArea
  ring

def positiveAreaTriples (v : ℤ → ErdosPurdyAreaPlane) (n : ℤ) (M : ℝ) :
    Set (ℤ × ℤ × ℤ) :=
  {p | p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < p.1+n ∧
    signedTwiceArea (v p.1) (v p.2.1) (v p.2.2) = M}

theorem positiveAreaTriples_ordered
    (S : Finset ErdosPurdyAreaPlane) (v : ℤ → ErdosPurdyAreaPlane) (n : ℤ) (M : ℝ)
    (hM : 0 < M) (hv : ∀ i, v i ∈ S) (hper : ∀ i, v (i+n) = v i)
    (horient : ∀ i j k, i < j → j < k → k < i+n →
      0 < signedTwiceArea (v i) (v j) (v k))
    (hmax : ∀ u ∈ S, ∀ w ∈ S, ∀ z ∈ S, erdosPurdyTwiceArea u w z ≤ M) :
    ∀ p ∈ positiveAreaTriples v n M, ∀ q ∈ positiveAreaTriples v n M,
      p ≤ q ∨ q ≤ p := by
  have norot {a b c i j k : ℤ}
      (hp : (a,b,c) ∈ positiveAreaTriples v n M)
      (hq : (i,j,k) ∈ positiveAreaTriples v n M) :
      ¬ (a < i ∧ j < b) := by
    rintro ⟨hai,hjb⟩
    obtain ⟨hab,hbc,hca,hA⟩ := hp
    obtain ⟨hij,hjk,hki,hB⟩ := hq
    have hbnd : b < a+n := hbc.trans hca
    have hi := horient a i b hai (hij.trans hjb) hbnd
    have hj := horient a j b (hai.trans hij) hjb hbnd
    rw [signed_area_swap_last (v a) (v i) (v b)] at hi
    rw [signed_area_swap_last (v a) (v j) (v b)] at hj
    change signedTwiceArea (v a) (v b) (v c) = M at hA
    apply two_max_vertices_cannot_lie_below_anchor_edge S (v a) (v b) (v c) (v i) (v j) (v k)
      (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
    · rwa [hA]
    · rwa [hA]
    · linarith
    · linarith
    · exact hB.trans hA.symm
  have rotate {i j k : ℤ} (h : (i,j,k) ∈ positiveAreaTriples v n M) :
      (j,k,i+n) ∈ positiveAreaTriples v n M ∧ (k,i+n,j+n) ∈ positiveAreaTriples v n M := by
    obtain ⟨hij,hjk,hki,harea⟩ := h
    change i < j at hij
    change j < k at hjk
    change k < i+n at hki
    constructor
    · refine ⟨hjk,hki,by change i+n < j+n; omega,?_⟩
      change signedTwiceArea (v j) (v k) (v (i+n)) = M
      rw [hper,signed_area_cycle]
      exact harea
    · refine ⟨hki,by change i+n < j+n; omega,by change j+n < k+n; omega,?_⟩
      change signedTwiceArea (v k) (v (i+n)) (v (j+n)) = M
      rw [hper,hper,← signed_area_cycle]
      exact harea
  rintro ⟨a,b,c⟩ hp ⟨i,j,k⟩ hq
  exact cyclic_triples_comparable a b c i j k n
    (norot hp hq) (norot (rotate hp).1 (rotate hq).1) (norot (rotate hp).2 (rotate hq).2)
    (norot hq hp) (norot (rotate hq).1 (rotate hp).1) (norot (rotate hq).2 (rotate hp).2)


theorem area_count_of_cyclic_enumeration (S : Finset ErdosPurdyAreaPlane)
    (v : ℤ → ErdosPurdyAreaPlane) (n : ℕ) (hn : 0<n)
    (hv : ∀ i, v i ∈ S) (hper : ∀ i (k : ℤ), v (i+k*(n : ℤ))=v i)
    (horient : ∀ i j k, i < j → j < k → k < i+(n : ℤ) →
      0 < signedTwiceArea (v i) (v j) (v k))
    (hlist : ∀ T : Finset ErdosPurdyAreaPlane, T ⊆ S → T.card=3 →
      ∃ i j k : ℤ, i < j ∧ j < k ∧ k < i+(n : ℤ) ∧
        T = {v i,v j,v k}) :
    erdosPurdyMaximumAreaCount S ≤ n := by
  classical
  unfold erdosPurdyMaximumAreaCount
  let T := (S.powersetCard 3).filter (fun A =>
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, 0 < erdosPurdyTwiceArea a b c ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
        erdosPurdyTwiceArea x y z ≤ erdosPurdyTwiceArea a b c)
  change T.card ≤ n
  by_cases hT : T.Nonempty
  · obtain ⟨A,hAmem⟩ := hT
    obtain ⟨hAp,a,ha,b,hb,c,hc,hM,hmax⟩ := Finset.mem_filter.mp hAmem
    obtain ⟨hAQ,hAc⟩ := Finset.mem_powersetCard.mp hAp
    let M := erdosPurdyTwiceArea a b c
    let C := positiveAreaTriples v n M
    let π := fun p : ℤ × ℤ × ℤ => ({v p.1,v p.2.1,v p.2.2} : Finset ErdosPurdyAreaPlane)
    have area_for_triangle (B : Finset ErdosPurdyAreaPlane) (hB : B ∈ T) :
        ∃ i j k : ℤ, (i,j,k) ∈ C ∧ π (i,j,k) = B := by
      obtain ⟨hBp,x,hx,y,hy,z,hz,hpos,hbound⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBQ,hBc⟩ := Finset.mem_powersetCard.mp hBp
      obtain ⟨i,j,k,hij,hjk,hki,heq⟩ := hlist B hBQ hBc
      have hval : erdosPurdyTwiceArea x y z = M :=
        le_antisymm (hmax x (hBQ hx) y (hBQ hy) z (hBQ hz))
          (hbound a (hAQ ha) b (hAQ hb) c (hAQ hc))
      have hnondeg : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
        have hxy : x ≠ y := by intro h; subst y; simp [erdosPurdyTwiceArea] at hpos
        have hxz : x ≠ z := by intro h; subst z; simp [erdosPurdyTwiceArea] at hpos
        have hyz : y ≠ z := by
          intro h
          subst z
          have hzero : erdosPurdyTwiceArea x y y = 0 := by unfold erdosPurdyTwiceArea; ring_nf; simp
          linarith
        exact ⟨hxy,hxz,hyz⟩
      have hcycle (x y z : ErdosPurdyAreaPlane) :
          erdosPurdyTwiceArea x y z = erdosPurdyTwiceArea z x y :=
        congrArg abs (signed_area_cycle _ _ _)
      have harea : erdosPurdyTwiceArea (v i) (v j) (v k) = M := by
        rw [heq] at hx hy hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        all_goals try solve | exfalso; exact hnondeg.1 rfl | exfalso; exact hnondeg.2.1 rfl | exfalso; exact hnondeg.2.2 rfl
        all_goals first
          | exact hval
          | exact (hcycle _ _ _).trans hval
          | exact (hcycle _ _ _).symm.trans hval
          | exact (twice_area_swap_last _ _ _).trans hval
          | exact (hcycle _ _ _).trans ((twice_area_swap_last _ _ _).trans hval)
          | exact (hcycle _ _ _).symm.trans ((twice_area_swap_last _ _ _).trans hval)
      refine ⟨i,j,k,⟨hij,hjk,hki,?_⟩,heq.symm⟩
      change |signedTwiceArea (v i) (v j) (v k)| = M at harea
      rwa [abs_of_pos (horient i j k hij hjk hki)] at harea
    obtain ⟨i,j,k,hanchor,_⟩ := area_for_triangle A hAmem
    have hperiod : ∀ i, v (i+(n : ℤ)) = v i := fun i => by simpa only [one_mul] using hper i 1
    apply cyclic_chain_count T C π (i,j,k) n hn hanchor
    · exact positiveAreaTriples_ordered S v n M hM hv hperiod horient hmax
    · rintro ⟨u,w,z⟩ hp l
      obtain ⟨hu,hw,hz,hm⟩ := hp
      change u < w at hu
      change w < z at hw
      change z < u+n at hz
      refine ⟨?_,?_,?_,?_⟩
      · change u+l*n < w+l*n
        omega
      · change w+l*n < z+l*n
        omega
      · change z+l*n < u+l*n+n
        omega
      · change signedTwiceArea (v (u+l*n)) (v (w+l*n)) (v (z+l*n)) = M
        rwa [hper,hper,hper]
    · rintro ⟨u,w,z⟩ - l
      change ({v (u+l*n),v (w+l*n),v (z+l*n)} : Finset ErdosPurdyAreaPlane) = {v u,v w,v z}
      rw [hper,hper,hper]
    · intro B hB
      obtain ⟨u,w,z,huwz,hπ⟩ := area_for_triangle B hB
      obtain ⟨hu,hw,hz,hm⟩ := huwz
      change u<w at hu
      change w<z at hw
      change z<u+n at hz
      refine ⟨u,w,z,hu,hw,hz,⟨hu,hw,hz,hm⟩,?_,?_,hπ,?_,?_⟩
      · refine ⟨hw,hz,by change u+n<w+n; omega,?_⟩
        change signedTwiceArea (v w) (v z) (v (u+n)) = M
        rw [hperiod,signed_area_cycle]
        exact hm
      · refine ⟨hz,by change u+n<w+n; omega,by change w+n<z+n; omega,?_⟩
        change signedTwiceArea (v z) (v (u+n)) (v (w+n)) = M
        rw [hperiod,hperiod,← signed_area_cycle]
        exact hm
      · change ({v w,v z,v (u+n)} : Finset ErdosPurdyAreaPlane)=B
        rw [hperiod,← hπ]
        change ({v w,v z,v u} : Finset ErdosPurdyAreaPlane) = {v u,v w,v z}
        ext t
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
      · change ({v z,v (u+n),v (w+n)} : Finset ErdosPurdyAreaPlane)=B
        rw [hperiod,hperiod,← hπ]
        change ({v z,v u,v w} : Finset ErdosPurdyAreaPlane) = {v u,v w,v z}
        ext t
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp
