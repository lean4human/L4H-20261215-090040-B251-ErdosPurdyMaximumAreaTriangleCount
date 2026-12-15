import Mathlib

theorem bounded_integer_chain_card
    (C : Finset (ℤ × ℤ × ℤ)) (a b c n : ℤ) (hn : 0 ≤ n)
    (hchain : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (hlo : ∀ x ∈ C, (a,b,c) ≤ x)
    (hhi : ∀ x ∈ C, x ≤ (a+n,b+n,c+n) ∧ x ≠ (a+n,b+n,c+n)) :
    C.card ≤ (3*n).toNat := by
  let weight := fun x : ℤ × ℤ × ℤ => (x.1-a)+(x.2.1-b)+(x.2.2-c)
  have hmono {x y : ℤ × ℤ × ℤ} (h : x ≤ y) (he : weight x = weight y) : x = y := by
    rcases x with ⟨i,j,k⟩
    rcases y with ⟨p,q,r⟩
    change i ≤ p ∧ j ≤ q ∧ k ≤ r at h
    change (i-a)+(j-b)+(k-c) = (p-a)+(q-b)+(r-c) at he
    obtain ⟨h₁,h₂,h₃⟩ := h
    have e₁ : i=p := by omega
    have e₂ : j=q := by omega
    have e₃ : k=r := by omega
    simp [e₁,e₂,e₃]
  have hinj : Set.InjOn weight ↑C := by
    intro x hx y hy he
    exact (hchain x hx y hy).elim (fun h => hmono h he) (fun h => (hmono h he.symm).symm)
  have hweight : Set.MapsTo weight ↑C ↑(Finset.Ico (0 : ℤ) (3*n)) := by
    intro x hx
    obtain ⟨i,j,k⟩ := x
    have hl := hlo _ hx
    have ⟨hh,hne⟩ := hhi _ hx
    change a ≤ i ∧ b ≤ j ∧ c ≤ k at hl
    change i ≤ a+n ∧ j ≤ b+n ∧ k ≤ c+n at hh
    obtain ⟨h₁,h₂,h₃⟩ := hl
    obtain ⟨h₄,h₅,h₆⟩ := hh
    apply Finset.mem_Ico.mpr
    change 0 ≤ (i-a)+(j-b)+(k-c) ∧ (i-a)+(j-b)+(k-c) < 3*n
    constructor
    · omega
    · by_contra h
      have ei : i=a+n := by omega
      have ej : j=b+n := by omega
      have ek : k=c+n := by omega
      exact hne (by simp [ei,ej,ek])
  have hc := Finset.card_le_card_of_injOn weight hweight hinj
  simpa only [Int.card_Ico, sub_zero] using hc


theorem count_from_three_representatives {α : Type*} [DecidableEq α]
    (T : Finset α) (C : Finset (ℤ × ℤ × ℤ)) (π : ℤ × ℤ × ℤ → α)
    (a b c : ℤ) (n : ℕ)
    (hchain : ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x)
    (hlo : ∀ x ∈ C, (a,b,c) ≤ x)
    (hhi : ∀ x ∈ C, x ≤ (a+n,b+n,c+n) ∧ x ≠ (a+n,b+n,c+n))
    (hrep : ∀ t ∈ T, 3 ≤ (C.filter (fun x => π x = t)).card) :
    T.card ≤ n := by
  have hc := bounded_integer_chain_card C a b c n (by positivity) hchain hlo hhi
  let fibers := T.sigma (fun t => C.filter (fun x => π x = t))
  have hlow : 3*T.card ≤ fibers.card := by
    change 3*T.card ≤ (T.sigma _).card
    rw [Finset.card_sigma]
    calc
      _ = ∑ _t ∈ T, (3 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hrep
  have htop : fibers.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun p : Sigma (fun _ : α => ℤ × ℤ × ℤ) => p.2)
    · rintro ⟨t,x⟩ hp
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1
    · rintro ⟨t,x⟩ hp ⟨u,y⟩ hq h
      change x=y at h
      subst y
      have ht := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      have hu := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
      have htu := ht.symm.trans hu
      change t = u at htu
      subst u
      rfl
  have hb : (3 * (n : ℤ)).toNat = 3*n := by norm_cast
  omega
