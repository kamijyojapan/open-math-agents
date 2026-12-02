import OMAReductions.R_oeis_a359795_R1
import Mathlib

-- Credit: @kamijyojapan. Least-index argument from @jknollm, PR #126343.
/-!
Every fixed nonempty pattern of exceptional indices, translated sufficiently far, gives
an A359795 value unique in the full sequence. Adjacencies are allowed. For five adjacent
odd primes, the sufficient starting prime is 89. The ordinary support is unrestricted.
H1 leaves only small minima at each cardinality. H2 requires sufficiently large spread.
-/
namespace OMA.R_oeis_a359795_R1_H2_R4
open Finset

def H1 : Prop :=
  ∀ (s t : Finset ℕ) (r : ℕ), Odd s.card → Odd t.card →
    r ∈ t → (∀ i ∈ t, r ≤ i) →
    2^(r+1) ≤ 2^t.card * (3:ℕ).ascFactorial t.card →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

def H2 : Prop :=
  ∀ (s t : Finset ℕ) (r : ℕ), Odd s.card → Odd t.card →
    r ∈ t → (∀ i ∈ t, r ≤ i) →
    2^t.card * (3:ℕ).ascFactorial t.card < 2^(r+1) → 2^(r+1) ≤ 2 * (3:ℕ).ascFactorial t.card * 2^(∑ i ∈ t, (i-r)) →
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

theorem exclusion (s₀ t₀ : Finset ℕ) (r₀ : ℕ) (ht₀ : t₀.Nonempty)
    (hm₀ : t₀.min' ht₀ = r₀)
    (ha₀ : 2^t₀.card * (3:ℕ).ascFactorial t₀.card < 2^(r₀+1))
    (hb₀ : 2*(3:ℕ).ascFactorial t₀.card * 2^(∑ i ∈ t₀, (i-r₀)) < 2^(r₀+1)) :
    (∑ I ∈ s₀.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t₀.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
  let weighted (b : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

  have weighted_empty (b : ℕ) : weighted b ∅ = 1 := by simp [weighted]

  have weighted_insert (b i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
      weighted b (insert i S) = weighted b S + b*2^(i+1)*weighted (b+1) S := by
    dsimp only [weighted]
    rw [Finset.sum_powerset_insert hi]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hi' : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hi', Finset.prod_insert hi',
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring

  have weighted_mod_one (b k : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, k ≤ i) :
      weighted b S ≡ 1 [MOD 2^(k+1)] := by
    induction S using Finset.induction_on generalizing b with
    | empty => simp only [weighted_empty]; rfl
    | @insert i S hi ih =>
      rw [weighted_insert b i S hi]
      have hki := h i (Finset.mem_insert_self _ _)
      have hd : 2^(k+1) ∣ b*2^(i+1)*weighted (b+1) S :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
      have hh := ih b (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [add_zero] using hh.add (Nat.modEq_zero_iff_dvd.mpr hd)

  have modulo_at_least_index (b s : ℕ) (S : Finset ℕ) (hs : s ∈ S)
      (hmin : ∀ j ∈ S, s ≤ j) :
      weighted b S ≡ 1 + b*2^(s+1) [MOD 2^(s+2)] := by
    have hlarge (j : ℕ) (hj : j ∈ S.erase s) : s+1 ≤ j := by
      have hne := (Finset.mem_erase.mp hj).1
      have hle := hmin j (Finset.mem_of_mem_erase hj)
      omega
    have hErase := weighted_insert b s (S.erase s) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hs] at hErase
    rw [hErase]
    have h1 := weighted_mod_one b (s+1) (S.erase s) hlarge
    have h2 := weighted_mod_one (b+1) (s+1) (S.erase s) hlarge
    simpa only [mul_one] using h1.add (h2.mul_left (b*2^(s+1)))

  have not_modulo_one_at_least_index (b s : ℕ) (hb : Odd b) (S : Finset ℕ)
      (hs : s ∈ S) (hmin : ∀ j ∈ S, s ≤ j) :
      ¬ weighted b S ≡ 1 [MOD 2^(s+2)] := by
    intro h
    have hh := (modulo_at_least_index b s S hs hmin).symm.trans h
    have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (c := 1)
      (show 1+b*2^(s+1) ≡ 1+0 [MOD 2^(s+2)] by simpa using hh))
    rw [show s+2=(s+1)+1 by omega, pow_succ, mul_comm b, Nat.mul_dvd_mul_iff_left (by positivity)] at hd
    exact hb.not_two_dvd_nat hd

  have least_index_agrees (S T : Finset ℕ) (hS : S.Nonempty) (hT : T.Nonempty)
      (he : weighted 1 S = weighted 3 T) : S.min' hS = T.min' hT := by
    rcases lt_trichotomy (S.min' hS) (T.min' hT) with h | h | h
    · have ht := weighted_mod_one 3 (S.min' hS+1) T (fun j hj =>
        Nat.succ_le_of_lt (h.trans_le (Finset.min'_le T j hj)))
      exact False.elim (not_modulo_one_at_least_index 1 _ (by decide) S
        (Finset.min'_mem S hS) (Finset.min'_le S) (he.symm ▸ ht))
    · exact h
    · have hs := weighted_mod_one 1 (T.min' hT+1) S (fun j hj =>
        Nat.succ_le_of_lt (h.trans_le (Finset.min'_le S j hj)))
      exact False.elim (not_modulo_one_at_least_index 3 _ (by decide) T
        (Finset.min'_mem T hT) (Finset.min'_le T) (he ▸ hs))

  let exponent (s : Finset ℕ) := ∑ i ∈ s, (i+1)
  let total (b : ℕ) (s : Finset ℕ) :=
    ∑ I ∈ s.powerset, b.ascFactorial I.card * 2^(exponent I)
  let lead (b : ℕ) (s : Finset ℕ) := b.ascFactorial s.card * 2^(exponent s)

  have asc_mono {b : ℕ} (hb : 0 < b) : Monotone b.ascFactorial := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Nat.ascFactorial_succ]
    exact Nat.le_mul_of_pos_left _ (by omega)

  have bounds (b r : ℕ) (hb : 0 < b) (s : Finset ℕ) (hr : ∀ i ∈ s, r ≤ i) :
      lead b s ≤ total b s ∧
        2^(r+1) * total b s ≤ (2^(r+1)+2^s.card)*lead b s := by
    let term := fun I : Finset ℕ => b.ascFactorial I.card * 2^(exponent I)
    have hfull : s ∈ s.powerset := mem_powerset.mpr (by rfl)
    constructor
    · exact single_le_sum (f := term) (fun _ _ => Nat.zero_le _) hfull
    · have hterm : ∀ I ∈ s.powerset.erase s, 2^(r+1)*term I ≤ lead b s := by
        intro I hi
        obtain ⟨hne, hI⟩ := mem_erase.mp hi
        have hsub := mem_powerset.mp hI
        obtain ⟨j,hj,hjI⟩ : ∃ j ∈ s, j ∉ I := by
          by_contra! h
          exact hne (Subset.antisymm hsub h)
        have hsum : exponent (insert j I) ≤ exponent s :=
          sum_le_sum_of_subset (insert_subset hj hsub)
        have hpow : 2^(r+1) * 2^(exponent I) ≤ (2:ℕ)^(exponent s) := by
          dsimp only [exponent] at hsum ⊢
          rw [sum_insert hjI] at hsum
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by have := hr j hj; omega)
        calc
          _ = b.ascFactorial I.card * (2^(r+1)*2^(exponent I)) := by dsimp [term]; ring
          _ ≤ _ := Nat.mul_le_mul (asc_mono hb (card_le_card hsub)) hpow
      have hsum := sum_le_sum hterm
      rw [← mul_sum] at hsum
      simp only [sum_const, nsmul_eq_mul] at hsum
      have hcard : (s.powerset.erase s).card ≤ 2^s.card := by
        simp
      have hbound := hsum.trans (Nat.mul_le_mul_right _ hcard)
      change 2^(r+1)*(∑ I ∈ s.powerset, term I) ≤ _
      rw [← sum_erase_add _ _ hfull, Nat.mul_add, Nat.add_mul]
      change _ + 2^(r+1)*lead b s ≤ _
      omega

  have dyadic_separation {X D C P u v : ℕ}
      (hP : 0 < P) (hC : D*C < X) (hu : u ≤ C ∨ v ≤ C)
      (hl : X*(P*v) ≤ (X+D)*(P*u)) (hr : X*(P*u) ≤ (X+D)*(P*v)) : u = v := by
    have step (a b : ℕ) (ha : a ≤ C) (hab : a < b)
        (h : X*(P*b) ≤ (X+D)*(P*a)) : False := by
      have hn : D*a < X := lt_of_le_of_lt (Nat.mul_le_mul_left _ ha) hC
      have h1 : (X*b)*P ≤ ((X+D)*a)*P := by nlinarith only [h]
      have h2 := Nat.le_of_mul_le_mul_right h1 hP
      have h3 := Nat.mul_le_mul_left X (show a+1 ≤ b by omega)
      nlinarith only [h2,h3,hn]
    rcases lt_trichotomy u v with h | h | h
    · exact (step u v (by omega) h hl).elim
    · exact h
    · exact (step v u (by omega) h hr).elim

  have odd_obstruction {t s a b : ℕ} (ht : 0 < t) (hs : s ≤ t) :
      s.factorial * 2^a ≠ (3:ℕ).ascFactorial t * 2^b := by
    intro he
    have hc : 2*(3:ℕ).ascFactorial t = (t+2).factorial := by
      simpa [Nat.add_comm] using Nat.factorial_mul_ascFactorial 2 t
    obtain ⟨d,hd⟩ := Nat.factorial_dvd_factorial hs
    have hx : s.factorial * 2^(a+1) =
        s.factorial * ((t+1)*(t+2)*d*2^b) := by
      calc
        _ = 2*(s.factorial*2^a) := by rw [pow_succ]; ring
        _ = (2*(3:ℕ).ascFactorial t)*2^b := by rw [he]; ring
        _ = _ := by rw [hc, Nat.factorial_succ (t+1), Nat.factorial_succ t, hd]; ring
    have he' := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hx
    have hodd (m : ℕ) (hm : 1 < m) (ho : Odd m) (hdv : m ∣ 2^(a+1)) : False := by
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
      cases j with
      | zero => simp_all
      | succ j =>
        apply ho.not_two_dvd_nat
        rw [hj, pow_succ]
        exact dvd_mul_left _ _
    by_cases h : Odd (t+1)
    · apply hodd (t+1) (by omega) h
      rw [he']; exact ⟨(t+2)*d*2^b, by ring⟩
    · apply hodd (t+2) (by omega) (by simp only [Nat.odd_iff] at *; omega)
      rw [he']; exact ⟨(t+1)*d*2^b, by ring⟩

  let spread (r : ℕ) (t : Finset ℕ) := ∑ i ∈ t, (i-r)

  /- Explicit sufficient condition. Write X=2^(r+1), k=|t|,
  C=(k+2)!/2 and d=sum(i-r). The hypotheses are X>C*2^k and
  X>2*C*2^d. There are no restrictions on gaps within t. -/
  have shifted_window (s t : Finset ℕ) (r : ℕ) (ht : t.Nonempty)
      (hmin : t.min' ht = r)
      (hgap : 2^t.card * (3:ℕ).ascFactorial t.card < 2^(r+1))
      (hsize : 2 * (3:ℕ).ascFactorial t.card * 2^(spread r t) < 2^(r+1)) :
      total 1 s ≠ total 3 t := by
    intro he
    let X := 2^(r+1)
    let k := t.card
    let C := (3:ℕ).ascFactorial k
    let D := 2^k
    have hX : 0 < X := by dsimp [X]; positivity
    have hk : 0 < k := card_pos.mpr ht
    have hC : 0 < C := Nat.ascFactorial_pos 2 k
    change D*C < X at hgap
    change 2*C*2^(spread r t) < X at hsize
    have hminT : ∀ i ∈ t, r ≤ i := fun i hi => hmin ▸ t.min'_le i hi
    have hminS : ∀ i ∈ s, r ≤ i := by
      intro j hj
      have hs : s.Nonempty := ⟨j,hj⟩
      have he' := least_index_agrees s t hs ht
      apply le_trans _ (s.min'_le j hj)
      rw [← hmin, ← he']
      change (∑ I ∈ s.powerset, (1:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
        (∑ I ∈ t.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1))
      simpa only [Finset.prod_pow_eq_pow_sum, total, exponent] using he
    have ⟨slo,shi⟩ := bounds 1 r (by decide) s hminS
    have ⟨tlo,thi⟩ := bounds 3 r (by decide) t hminT
    have hpowT : (2:ℕ)^(exponent t) = X^k*2^(spread r t) := by
      have e : exponent t = (r+1)*k + spread r t := by
        unfold exponent spread
        calc
          _ = ∑ i ∈ t, ((r+1)+(i-r)) := sum_congr rfl (fun i hi => by have := hminT i hi; omega)
          _ = _ := by rw [sum_add_distrib]; simp [k, Nat.mul_comm]
      rw [e, pow_add, pow_mul]
    have hcard : s.card ≤ k := by
      by_contra! hn
      have heS : (r+1)*(k+1) ≤ exponent s := calc
        _ ≤ (r+1)*s.card := Nat.mul_le_mul_left _ hn
        _ = ∑ _i ∈ s, (r+1) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun i hi => Nat.succ_le_succ (hminS i hi))
      have hprod : X^(k+1) ≤ 2^(exponent s) := by
        dsimp [X]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) heS
      have hbase : X^(k+1) ≤ total 3 t :=
        hprod.trans ((Nat.le_mul_of_pos_left _ (Nat.ascFactorial_pos 0 _)).trans (slo.trans_eq he))
      have hd : D ≤ X := by
        have := Nat.le_mul_of_pos_right D hC
        omega
      have htwo : total 3 t ≤ 2 * lead 3 t := by
        apply Nat.le_of_mul_le_mul_left _ hX
        calc
          X * total 3 t ≤ (X+D)*lead 3 t := thi
          _ ≤ (X+X)*lead 3 t := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have hfinal : X^k*X ≤ X^k*(2*C*2^(spread r t)) := calc
        _ = X^(k+1) := (pow_succ _ _).symm
        _ ≤ _ := hbase.trans htwo
        _ = _ := by dsimp [lead,C,k]; rw [hpowT]; dsimp [k]; ring
      exact (not_le.mpr hsize) (Nat.le_of_mul_le_mul_left hfinal (by positivity))
    have hsD : (2:ℕ)^s.card ≤ D := Nat.pow_le_pow_right (by decide) hcard
    have hLR : X*lead 3 t ≤ (X+D)*lead 1 s := calc
      _ ≤ X*total 3 t := Nat.mul_le_mul_left _ tlo
      _ = X*total 1 s := by rw [he]
      _ ≤ _ := shi
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hRL : X*lead 1 s ≤ (X+D)*lead 3 t := calc
      _ ≤ X*total 1 s := Nat.mul_le_mul_left _ slo
      _ = X*total 3 t := by rw [he]
      _ ≤ _ := thi
    have hf : s.card.factorial ≤ C := by
      apply (Nat.factorial_le hcard).trans
      dsimp [C]
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Nat.factorial_succ, Nat.ascFactorial_succ]
        exact Nat.mul_le_mul (by omega) ih
    have hlead : lead 1 s = lead 3 t := by
      let a := exponent s
      let b := exponent t
      by_cases hab : a ≤ b
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hab
        have hl : lead 1 s = 2^a * s.card.factorial := by simp [lead,a,Nat.one_ascFactorial,Nat.mul_comm]
        have hr : lead 3 t = 2^a * (C*2^d) := by
          change C * 2^b = _
          rw [hd,pow_add]; ring
        rw [hl,hr] at hLR hRL ⊢
        rw [dyadic_separation (by positivity) hgap (Or.inl hf) hLR hRL]
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
        have hl : lead 1 s = 2^b * (s.card.factorial*2^d) := by
          change (1:ℕ).ascFactorial s.card * 2^a = _
          rw [Nat.one_ascFactorial,hd,pow_add]; ring
        have hr : lead 3 t = 2^b*C := Nat.mul_comm _ _
        rw [hl,hr] at hLR hRL ⊢
        rw [dyadic_separation (by positivity) hgap (Or.inr (le_refl C)) hLR hRL]
    apply odd_obstruction hk hcard (a := exponent s) (b := exponent t)
    simpa only [lead, Nat.one_ascFactorial] using hlead


  simpa only [total,exponent,Finset.prod_pow_eq_pow_sum,Nat.one_ascFactorial] using
    shifted_window s₀ t₀ r₀ ht₀ hm₀ ha₀ hb₀

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1.H2 := by
  intro h₁ h₂ s t hs ht
  have hn : t.Nonempty := by
    by_contra! h
    simp [h] at ht
  let r := t.min' hn
  have hm : r ∈ t := t.min'_mem hn
  have hle : ∀ i ∈ t, r ≤ i := t.min'_le
  by_cases h : 2^t.card * (3:ℕ).ascFactorial t.card < 2^(r+1)
  · by_cases hd : 2*(3:ℕ).ascFactorial t.card * 2^(∑ i ∈ t, (i-r)) < 2^(r+1)
    · exact exclusion s t r hn rfl h hd
    · exact h₂ s t r hs ht hm hle h (le_of_not_gt hd)
  · exact h₁ s t r hs ht hm hle (le_of_not_gt h)

end OMA.R_oeis_a359795_R1_H2_R4
