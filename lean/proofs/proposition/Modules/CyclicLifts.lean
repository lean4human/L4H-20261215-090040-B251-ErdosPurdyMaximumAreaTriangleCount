import ChainCount

def tripleWeight (x : ℤ × ℤ × ℤ) : ℤ := x.1+x.2.1+x.2.2

def shiftTriple (x : ℤ × ℤ × ℤ) (s : ℤ) : ℤ × ℤ × ℤ :=
  (x.1+s,x.2.1+s,x.2.2+s)

theorem tripleWeight_strict_of_le_of_ne {x y : ℤ × ℤ × ℤ}
    (h : x ≤ y) (hne : x ≠ y) : tripleWeight x < tripleWeight y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨i,j,k⟩
  change a ≤ i ∧ b ≤ j ∧ c ≤ k at h
  obtain ⟨ha,hb,hc⟩ := h
  change a+b+c < i+j+k
  by_contra hn
  have e₁ : a=i := by omega
  have e₂ : b=j := by omega
  have e₃ : c=k := by omega
  exact hne (by simp [e₁,e₂,e₃])

theorem tripleWeight_shift (x : ℤ × ℤ × ℤ) (s : ℤ) :
    tripleWeight (shiftTriple x s) = tripleWeight x + 3*s := by
  unfold tripleWeight shiftTriple
  simp only [Prod.fst,Prod.snd]
  ring

theorem normalize_triple_in_chain (C : Set (ℤ × ℤ × ℤ)) (a x : ℤ × ℤ × ℤ)
    (n : ℤ) (hn : 0 < n) (ha : a ∈ C) (hx : x ∈ C)
    (hchain : ∀ p ∈ C, ∀ q ∈ C, p ≤ q ∨ q ≤ p)
    (hshift : ∀ p ∈ C, ∀ k : ℤ, shiftTriple p (k*n) ∈ C) :
    ∃ k : ℤ, a ≤ shiftTriple x (k*n) ∧
      shiftTriple x (k*n) ≤ shiftTriple a n ∧ shiftTriple x (k*n) ≠ shiftTriple a n := by
  let m := 3*n
  have hm : 0 < m := by dsimp [m]; omega
  let k := -((tripleWeight x - tripleWeight a) / m)
  let y := shiftTriple x (k*n)
  have hy : y ∈ C := hshift x hx k
  have hz : shiftTriple a n ∈ C := by
    simpa only [one_mul] using hshift a ha 1
  have hyEq : tripleWeight y = tripleWeight a + (tripleWeight x-tripleWeight a) % m := by
    have he := Int.emod_add_ediv_mul (tripleWeight x-tripleWeight a) m
    rw [show tripleWeight y = tripleWeight (shiftTriple x (k*n)) from rfl, tripleWeight_shift]
    dsimp only [k]
    dsimp only [m] at he ⊢
    linarith
  have hyLo : tripleWeight a ≤ tripleWeight y := by
    rw [hyEq]
    have := Int.emod_nonneg (tripleWeight x-tripleWeight a) hm.ne'
    omega
  have hyHi : tripleWeight y < tripleWeight (shiftTriple a n) := by
    rw [hyEq,tripleWeight_shift]
    have := Int.emod_lt_of_pos (tripleWeight x-tripleWeight a) hm
    dsimp [m] at this ⊢
    omega
  have hne : y ≠ shiftTriple a n := fun h => (ne_of_lt hyHi) (congrArg tripleWeight h)
  refine ⟨k,?_,?_,hne⟩
  · rcases hchain a ha y hy with h | h
    · exact h
    · by_cases he : y=a
      · exact he.ge
      · exact False.elim ((not_lt_of_ge hyLo) (tripleWeight_strict_of_le_of_ne h he))
  · exact (hchain y hy _ hz).resolve_right
      (fun h => (not_lt_of_ge (tripleWeight_strict_of_le_of_ne h hne.symm).le) hyHi)


theorem nonzero_small_sub_not_multiple (n x y k l : ℤ)
    (hxy : x < y) (hspan : y < x+n) :
    x+k*n ≠ y+l*n := by
  intro h
  rcases le_or_gt k l with hkl | hkl
  · have hmul := mul_le_mul_of_nonneg_right hkl (show 0 ≤ n by omega)
    omega
  · have hmul := mul_le_mul_of_nonneg_right (show l+1 ≤ k by omega) (show 0 ≤ n by omega)
    rw [add_mul, one_mul] at hmul
    omega

theorem normalized_three_lifts_distinct (i j k n A B D : ℤ)
    (hij : i < j) (hjk : j < k) (hk : k < i+n) :
    let p := shiftTriple (i,j,k) (A*n)
    let q := shiftTriple (j,k,i+n) (B*n)
    let r := shiftTriple (k,i+n,j+n) (D*n)
    p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have fst_ne {x y : ℤ × ℤ × ℤ} (h : x.1 ≠ y.1) : x ≠ y :=
    fun e => h (congrArg Prod.fst e)
  refine ⟨fst_ne ?_, fst_ne ?_, fst_ne ?_⟩
  · exact nonzero_small_sub_not_multiple n i j A B hij (hjk.trans hk)
  · exact nonzero_small_sub_not_multiple n i k A D (hij.trans hjk) hk
  · exact nonzero_small_sub_not_multiple n j k B D hjk (by omega)


theorem cyclic_chain_count {α : Type*} [DecidableEq α]
    (T : Finset α) (C : Set (ℤ × ℤ × ℤ)) (π : ℤ × ℤ × ℤ → α)
    (a : ℤ × ℤ × ℤ) (n : ℕ) (hn : 0 < n) (ha : a ∈ C)
    (hchain : ∀ p ∈ C, ∀ q ∈ C, p ≤ q ∨ q ≤ p)
    (hshift : ∀ p ∈ C, ∀ k : ℤ, shiftTriple p (k*n) ∈ C)
    (hπ : ∀ p ∈ C, ∀ k : ℤ, π (shiftTriple p (k*n)) = π p)
    (hrot : ∀ t ∈ T, ∃ i j k : ℤ, i < j ∧ j < k ∧ k < i+n ∧
      (i,j,k) ∈ C ∧ (j,k,i+n) ∈ C ∧ (k,i+n,j+n) ∈ C ∧
      π (i,j,k) = t ∧ π (j,k,i+n) = t ∧ π (k,i+n,j+n) = t) :
    T.card ≤ n := by
  classical
  let box := ((Finset.Icc a.1 (a.1+n)) ×ˢ
    ((Finset.Icc a.2.1 (a.2.1+n)) ×ˢ (Finset.Icc a.2.2 (a.2.2+n))))
  let window := box.filter (fun x => x ∈ C ∧ x ≠ shiftTriple a n)
  have hwindow (p : ℤ × ℤ × ℤ) :
      p ∈ window ↔ p ∈ C ∧ a ≤ p ∧ p ≤ shiftTriple a n ∧ p ≠ shiftTriple a n := by
    rcases a with ⟨i,j,k⟩
    rcases p with ⟨u,v,w⟩
    simp only [window,box, Finset.mem_filter, Finset.mem_product,Finset.mem_Icc]
    change ((i ≤ u ∧ u ≤ i + n) ∧ (j ≤ v ∧ v ≤ j + n) ∧ (k ≤ w ∧ w ≤ k + n)) ∧
      (u,v,w) ∈ C ∧ (u,v,w) ≠ (i+n,j+n,k+n) ↔ _
    change _ ↔ (u,v,w) ∈ C ∧ (i ≤ u ∧ j ≤ v ∧ k ≤ w) ∧
      (u ≤ i+n ∧ v ≤ j+n ∧ w ≤ k+n) ∧ (u,v,w) ≠ (i+n,j+n,k+n)
    tauto
  apply count_from_three_representatives T window π a.1 a.2.1 a.2.2 n
  · intro p hp q hq
    exact hchain p (hwindow p |>.1 hp).1 q (hwindow q |>.1 hq).1
  · intro p hp
    exact (hwindow p |>.1 hp).2.1
  · intro p hp
    exact (hwindow p |>.1 hp).2.2
  · intro t ht
    obtain ⟨i,j,k,hij,hjk,hki,hp,hq,hr,hπp,hπq,hπr⟩ := hrot t ht
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    obtain ⟨A,hpLo,hpHi,hpNe⟩ := normalize_triple_in_chain C a _ n hn' ha hp hchain hshift
    obtain ⟨B,hqLo,hqHi,hqNe⟩ := normalize_triple_in_chain C a _ n hn' ha hq hchain hshift
    obtain ⟨D,hrLo,hrHi,hrNe⟩ := normalize_triple_in_chain C a _ n hn' ha hr hchain hshift
    let p := shiftTriple (i,j,k) (A*n)
    let q := shiftTriple (j,k,i+n) (B*n)
    let r := shiftTriple (k,i+n,j+n) (D*n)
    have hpw : p ∈ window := (hwindow p).2 ⟨hshift _ hp A,hpLo,hpHi,hpNe⟩
    have hqw : q ∈ window := (hwindow q).2 ⟨hshift _ hq B,hqLo,hqHi,hqNe⟩
    have hrw : r ∈ window := (hwindow r).2 ⟨hshift _ hr D,hrLo,hrHi,hrNe⟩
    have ⟨hpq,hpr,hqr⟩ := normalized_three_lifts_distinct i j k n A B D hij hjk hki
    have htriple : ({p,q,r} : Finset (ℤ × ℤ × ℤ)).card = 3 := by
      change p ≠ q at hpq
      change p ≠ r at hpr
      change q ≠ r at hqr
      simp [Finset.card_insert_of_notMem,hpq,hpr,hqr]
    rw [← htriple]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hpw,(hπ _ hp A).trans hπp⟩
    · exact Finset.mem_filter.mpr ⟨hqw,(hπ _ hq B).trans hπq⟩
    · exact Finset.mem_filter.mpr ⟨hrw,(hπ _ hr D).trans hπr⟩


theorem cyclic_triples_comparable
    (a b c i j k n : ℤ)
    (h₁ : ¬ (a < i ∧ j < b)) (h₂ : ¬ (b < j ∧ k < c))
    (h₃ : ¬ (c < k ∧ i+n < a+n))
    (h₄ : ¬ (i < a ∧ b < j)) (h₅ : ¬ (j < b ∧ c < k))
    (h₆ : ¬ (k < c ∧ a+n < i+n)) :
    ((a,b,c) : ℤ × ℤ × ℤ) ≤ (i,j,k) ∨
      ((i,j,k) : ℤ × ℤ × ℤ) ≤ (a,b,c) := by
  change (a ≤ i ∧ b ≤ j ∧ c ≤ k) ∨ (i ≤ a ∧ j ≤ b ∧ k ≤ c)
  omega
