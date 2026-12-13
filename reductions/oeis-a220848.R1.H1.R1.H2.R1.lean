import OMAReductions.R_oeis_a220848_R1_H1_R1
import Mathlib

/-!
# OEIS A220848, reduction of oeis-a220848.R1.H1.R1.H2

Credit: @qma951654-ctrl
This is a partial result. No external computations are assumed.
The argument uses the definition of the sequence from @mradon1337.
The estimates below build on @tongjingqi (PR 103238) and
@intellicoins1 (PR 142105). The elementary product bounds and
root tests also incorporate the owner's A220848-check material.
The even six-versus-four case was also observed by @PythonProgrammer77.
-/

/-! ## A220848 -/
section
/-!
# PrefixEven — necessary conditions for a collision

All statements refer to the actual function in the accompanying problem file.
No part of this proof invokes the conjecture itself.
-/

open Finset
open OMA.S_oeis_a220848

namespace PrefixEven

theorem pop {D : Finset ℕ} {x : ℕ} (hx : x ∈ D) (ht : ∀ y ∈ D, y ≤ x) :
    (∑ d ∈ D, ∏ e ∈ D.filter (· ≤ d), e) = (∑ d ∈ (D.erase x), ∏ e ∈ (D.erase x).filter (· ≤ d), e) + ∏ d ∈ D, d := by
  rw [← sum_erase_add _ _ hx, filter_true_of_mem ht]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨hne,hd⟩ := mem_erase.mp hd
  have hdx := lt_of_le_of_ne (ht d hd) hne
  have e : D.filter (· ≤ d) = (D.erase x).filter (· ≤ d) := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨(lt_of_le_of_lt h.2 hdx).ne, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [e]

theorem tail_lt (D : Finset ℕ) (h : ∀ d ∈ D, 0 < d) :
    (∑ d ∈ D, ∏ e ∈ D.filter (· ≤ d), e) < 2 * ∏ d ∈ D, d := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert x D hmax ih =>
    have hn : x ∉ D := fun hx => (hmax x hx).false
    have hd : ∀ d ∈ D, 0 < d := fun d h' => h d (mem_insert_of_mem h')
    have hp : 0 < x := h x (mem_insert_self ..)
    rw [pop (mem_insert_self x D) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hmax y hy).le), erase_insert hn, prod_insert hn]
    by_cases h0 : D = ∅
    · simp [h0, hp]
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr h0
    have hx : 2 ≤ x := lt_of_le_of_lt (hd y hy) (hmax y hy)
    have hb := (ih hd).trans_le (Nat.mul_le_mul_right (∏ d ∈ D, d) hx)
    omega

theorem prod_sq (n : ℕ) : (∏ d ∈ n.divisors, d) ^ 2 = n ^ n.divisors.card := by
  rw [pow_two]
  conv_lhs => rhs; rw [← Nat.prod_div_divisors n (fun d => d)]
  rw [← prod_mul_distrib]
  exact (prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).trans
    (prod_const _)

theorem max_div {n d : ℕ} (hd : d ∈ n.divisors) : d ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1

theorem interval {n : ℕ} (hn : 1 < n) :
    (∏ d ∈ n.divisors, d) + (∏ d ∈ n.divisors, d) / n ≤ a n ∧ a n * n < (∏ d ∈ n.divisors, d) * (n+2) := by
  have hm := Nat.mem_divisors_self n (by omega)
  let S := n.divisors.erase n
  have e : a n = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) + (∏ d ∈ n.divisors, d) := pop hm (fun _ h => max_div h)
  have ep : (∏ d ∈ S, d) * n = (∏ d ∈ n.divisors, d) := prod_erase_mul _ (fun d => d) hm
  have hs : S.Nonempty := ⟨1,mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr (by omega)⟩⟩
  have e' := pop (S.max'_mem hs) (fun _ h => S.le_max' _ h)
  have hv := tail_lt S (fun _ h => Nat.pos_of_mem_divisors (mem_erase.mp h).2)
  rw [e]
  constructor
  · rw [← ep, Nat.mul_div_cancel _ (by omega : 0 < n)]
    omega
  · have hb := Nat.mul_lt_mul_of_pos_right hv (by omega : 0 < n)
    rw [mul_assoc, ep] at hb
    rw [add_mul, mul_add, mul_comm _ 2]
    omega

theorem prefix_pos {D : Finset ℕ} (hp : ∀ d ∈ D, 0 < d) (he : D.Nonempty) :
    0 < (∑ d ∈ D, ∏ e ∈ D.filter (· ≤ d), e) := by
  rw [pop (D.max'_mem he) (fun _ h => D.le_max' _ h)]
  exact Nat.add_pos_right _ (prod_pos hp)

theorem tail_bound {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    3 ≤ n.divisors.card ∧
    ∃ R : ℕ, a n = (∏ d ∈ n.divisors, d) + (∏ d ∈ n.divisors, d) / n + R ∧ 0 < R ∧
      R^2 * n < 4 * ((∏ d ∈ n.divisors, d) / n)^2 := by
  let S := n.divisors.erase n
  have hn0 : n ≠ 0 := by omega
  have hm := Nat.mem_divisors_self n hn0
  have h1 : 1 ∈ S := mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr hn0⟩
  have hs : S.Nonempty := ⟨1,h1⟩
  let q := S.max' hs
  have hq : q ∈ S := S.max'_mem hs
  have hmax : ∀ y ∈ S, y ≤ q := fun y hy => S.le_max' y hy
  have hq1 : 1 < q := by
    obtain ⟨d, hd, hd1, hdn⟩ := (Nat.not_prime_iff_exists_dvd_ne hn).mp hc
    have hsd : d ∈ S := mem_erase.mpr ⟨hdn,Nat.mem_divisors.mpr ⟨hd,hn0⟩⟩
    have hd0 := Nat.pos_of_mem_divisors (mem_erase.mp hsd).2
    exact lt_of_lt_of_le (by omega) (hmax d hsd)
  have hqd := Nat.dvd_of_mem_divisors (mem_erase.mp hq).2
  have hnq : n ≤ q^2 := by
    have hmem : n / q ∈ S := mem_erase.mpr ⟨(Nat.div_lt_self (by omega) hq1).ne,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqd,hn0⟩⟩
    simpa [Nat.div_mul_cancel hqd,pow_two] using Nat.mul_le_mul_right q (hmax _ hmem)
  let T := S.erase q
  have hT : T.Nonempty := ⟨1,mem_erase.mpr ⟨hq1.ne,h1⟩⟩
  have hpos : ∀ d ∈ T, 0 < d :=
    fun _ h => Nat.pos_of_mem_divisors (mem_erase.mp (mem_erase.mp h).2).2
  have e : a n = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) + (∏ d ∈ n.divisors, d) := pop hm (fun _ h => max_div h)
  have ep : (∏ d ∈ n.divisors, d) / n = ∏ d ∈ S, d :=
    Nat.div_eq_of_eq_mul_left (by omega) (prod_erase_mul _ (fun d => d) hm).symm
  have et : (∏ d ∈ T, d) * q = ∏ d ∈ S, d := prod_erase_mul _ (fun d => d) hq
  constructor
  · have ct := Finset.card_pos.mpr hT
    have c1 : T.card = S.card - 1 := card_erase_of_mem hq
    have c2 : S.card = n.divisors.card - 1 := card_erase_of_mem hm
    omega
  refine ⟨(∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e), ?_, prefix_pos hpos hT, ?_⟩
  · rw [e, ep, pop hq hmax]
    unfold T
    omega
  · have hR := Nat.mul_lt_mul_of_pos_right (tail_lt T hpos) (by omega : 0 < q)
    rw [mul_assoc, et] at hR
    rw [ep]
    calc
      _ ≤ ((∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e))^2 * q^2 := Nat.mul_le_mul_left _ hnq
      _ = ((∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) * q)^2 := (mul_pow _ _ _).symm
      _ < (2 * ∏ d ∈ S, d)^2 := Nat.pow_lt_pow_left hR (by decide)
      _ = _ := by rw [mul_pow]; rfl

theorem minFac_dvd_pred {m : ℕ} (hm : 1 < m) : m.minFac ∣ a m - 1 := by
  let f (d : ℕ) := ∏ e ∈ m.divisors.filter (· ≤ d), e
  have hm0 : m ≠ 0 := by omega
  have h1 := Nat.one_mem_divisors.mpr hm0
  have hf : f 1 = 1 := by
    have he : m.divisors.filter (· ≤ 1) = {1} := by
      ext d
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => le_antisymm h.2 (Nat.pos_of_mem_divisors h.1),
        fun h => by subst d; exact ⟨h1,le_rfl⟩⟩
    simp [f,he]
  have e : a m = (∑ d ∈ m.divisors.erase 1, f d) + 1 := by
    change (∑ d ∈ m.divisors, f d) = _
    rw [← sum_erase_add _ f h1, hf]
  rw [e, Nat.add_sub_cancel]
  apply Finset.dvd_sum
  intro d hd
  obtain ⟨hd1,hd⟩ := mem_erase.mp hd
  have hpos := Nat.pos_of_mem_divisors hd
  exact dvd_prod_of_mem (fun e => e) (mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd m, hm0⟩,
      Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩)

theorem prime_excluded {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n) :
    ¬n.Prime := by
  intro hp
  have ha : a n = 1 + n := by
    have hn := hp.ne_one
    have h1 := hp.one_lt
    change (∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (· ≤ d), e) = _
    rw [pop (Nat.mem_divisors_self n hp.ne_zero) (fun _ h => max_div h),
      hp.prod_divisors, hp.divisors, pair_comm, erase_insert (by simpa using hn)]
    simp
  by_cases hm1 : m = 1
  · rw [ha, hm1] at he
    have h : a 1 = 1 := by simp [a]
    omega
  have hd := minFac_dvd_pred (m := m) (by omega)
  rw [he, ha, Nat.add_sub_cancel_left] at hd
  have := (hp.dvd_iff_eq (Nat.minFac_prime hm1).ne_one).mp hd
  have := Nat.minFac_le hm
  omega

theorem root_window {n x k : ℕ} (hn : 1 < n) (hxn : x ≤ n)
    (hk : 2 ≤ k) (hP : (∏ d ∈ n.divisors, d) = x^k) :
    x^k ≤ a n ∧ a n < (x+1)^k := by
  obtain ⟨hlo,hhi⟩ := interval hn
  rw [hP] at hlo hhi
  refine ⟨(Nat.le_add_right _ _).trans hlo, Nat.lt_of_mul_lt_mul_right (hhi.trans_le ?_)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : x^2 * (n+2) ≤ (x+1)^2 * n := by
    nlinarith [Nat.mul_le_mul_left x hxn]
  rw [pow_add, pow_add]
  calc
    _ = x^2 * (n+2) * x^j := by ring
    _ ≤ ((x+1)^2 * n) * (x+1)^j := Nat.mul_le_mul he (Nat.pow_le_pow_left (by omega) j)
    _ = _ := by ring

theorem even_window {n k : ℕ} (hn : 1 < n) (hk : 2 ≤ k)
    (h : n.divisors.card = 2*k) :
    (∏ d ∈ n.divisors, d) = n^k ∧ n^k ≤ a n ∧ a n < (n+1)^k := by
  have hp := prod_sq n
  rw [h, mul_comm 2 k, pow_mul] at hp
  have e : (∏ d ∈ n.divisors, d) = n^k := Nat.mul_self_inj.mp (by simpa only [pow_two] using hp)
  exact ⟨e,root_window hn le_rfl hk e⟩

theorem odd_window {n s : ℕ} (hn : 1 < n) (hs : 3 ≤ s) (ho : Odd s)
    (h : n.divisors.card = s) :
    ∃ x : ℕ, n = x^2 ∧ (∏ d ∈ n.divisors, d) = x^s ∧ x^s ≤ a n ∧ a n < (x+1)^s := by
  obtain ⟨b,rfl⟩ := ho
  have hp := prod_sq n
  rw [h, pow_succ n (2*b), mul_comm 2 b, pow_mul] at hp
  have hdiv : n^b ∣ (∏ d ∈ n.divisors, d) := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [hp]; exact dvd_mul_right _ _)
  obtain ⟨x,hx⟩ := hdiv
  rw [hx, mul_pow] at hp
  have h0 : 0 < (n^b)^2 := by positivity
  have hnx : n = x^2 := (Nat.eq_of_mul_eq_mul_left h0 hp).symm
  have hx1 : 1 < x := by nlinarith
  have e : (∏ d ∈ n.divisors, d) = x^(2*b+1) := by rw [hx, hnx, ← pow_mul, pow_succ]
  exact ⟨x,hnx,e,root_window hn (by nlinarith) (by omega) e⟩

theorem necessary {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n) :
    let s := n.divisors.card
    3 ≤ s ∧ n^s ≤ (a m)^2 ∧ ((∃ k : ℕ, s = 2*k ∧ n^k ≤ (a m) ∧ (a m) < (n+1)^k) ∨ (Odd s ∧ ∃ x : ℕ, n = x^2 ∧ x^s ≤ (a m) ∧ (a m) < (x+1)^s)) ∧
    ∃ P R : ℕ, P^2 = n^s ∧ a m = P + P/n + R ∧
      0 < R ∧ R^2 * n < 4 * (P/n)^2 := by
  have hn : 1 < n := by omega
  obtain ⟨hs, R, hR, h0, hu⟩ := tail_bound hn (prime_excluded hm hlt he)
  dsimp only
  rw [he]
  refine ⟨hs, ?_, ?_, (∏ d ∈ n.divisors, d), R, prod_sq n, hR, h0, hu⟩
  · rw [← prod_sq]
    rw [hR]
    exact Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) 2
  rcases Nat.even_or_odd n.divisors.card with ⟨k,hk⟩ | ho
  · have e : n.divisors.card = 2*k := by omega
    exact Or.inl ⟨k,e,(even_window hn (by omega) e).2⟩
  · obtain ⟨x,hx,_,hw⟩ := odd_window hn hs ho rfl
    exact Or.inr ⟨ho,x,hx,hw⟩

theorem unique_root {x y k A : ℕ} (hx : x^k ≤ A) (hx' : A < (x+1)^k)
    (hy : y^k ≤ A) (hy' : A < (y+1)^k) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((not_lt_of_ge ((Nat.pow_le_pow_left h k).trans hy)) hx')
  · exact h
  · exact False.elim ((not_lt_of_ge ((Nat.pow_le_pow_left h k).trans hx)) hy')

theorem candidate_unique {A s n n' : ℕ} (h : ((∃ k : ℕ, s = 2*k ∧ n^k ≤ A ∧ A < (n+1)^k) ∨ (Odd s ∧ ∃ x : ℕ, n = x^2 ∧ x^s ≤ A ∧ A < (x+1)^s))) (h' : ((∃ k : ℕ, s = 2*k ∧ n'^k ≤ A ∧ A < (n'+1)^k) ∨ (Odd s ∧ ∃ x : ℕ, n' = x^2 ∧ x^s ≤ A ∧ A < (x+1)^s))) :
    n = n' := by
  rcases h with ⟨k,hk,hx,hx'⟩ | ⟨⟨b,hb⟩,x,hxn,hx,hx'⟩ <;>
    rcases h' with ⟨j,hj,hy,hy'⟩ | ⟨⟨c,hc⟩,y,hyn,hy,hy'⟩
  · have e : k = j := by omega
    subst j
    exact unique_root hx hx' hy hy'
  · omega
  · omega
  · rw [hxn,hyn,unique_root hx hx' hy hy']

theorem candidate_self {m : ℕ} (hm : 1 < m) (hs : 3 ≤ m.divisors.card) :
    ((∃ k : ℕ, m.divisors.card = 2*k ∧ m^k ≤ (a m) ∧ (a m) < (m+1)^k) ∨ (Odd m.divisors.card ∧ ∃ x : ℕ, m = x^2 ∧ x^m.divisors.card ≤ (a m) ∧ (a m) < (x+1)^m.divisors.card)) := by
  rcases Nat.even_or_odd m.divisors.card with ⟨k,hk⟩ | ho
  · have e : m.divisors.card = 2*k := by omega
    exact Or.inl ⟨k,e,(even_window hm (by omega) e).2⟩
  · obtain ⟨x,hx,_,hw⟩ := odd_window hm hs ho rfl
    exact Or.inr ⟨ho,x,hx,hw⟩

theorem index_one (n : ℕ) (hn : 1 < n) : a 1 ≠ a n := by
  have e : a 1 = 1 := by simp [a]
  have hp : 0 < (∏ d ∈ n.divisors, d) := prod_pos fun _ h => Nat.pos_of_mem_divisors h
  have hd : n ∣ (∏ d ∈ n.divisors, d) := dvd_prod_of_mem (fun i => i) (Nat.mem_divisors_self _ (by omega))
  have := (Nat.le_of_dvd hp hd).trans ((Nat.le_add_right _ _).trans (interval hn).1)
  omega

theorem strict_drop {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n) :
    n.divisors.card < m.divisors.card := by
  obtain ⟨hs, hlo, hc, _⟩ := necessary hm hlt he
  have hm' : 1 < m := by
    by_contra! h
    have hm1 : m = 1 := by omega
    exact index_one n (by omega) (hm1 ▸ he)
  rcases lt_trichotomy n.divisors.card m.divisors.card with h | h | h
  · exact h
  · rw [h] at hs hc
    exact (hlt.ne (candidate_unique (candidate_self hm' hs) hc)).elim
  have htwo : 2 ≤ m.divisors.card := by
    have hsub : ({1,m} : Finset ℕ) ⊆ m.divisors := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr hm.ne'
      · exact Nat.mem_divisors_self _ hm.ne'
    simpa [show 1 ≠ m by omega] using card_le_card hsub
  have hhi := Nat.pow_lt_pow_left (interval hm').2 (by decide : 2 ≠ 0)
  rw [mul_pow, mul_pow, prod_sq] at hhi
  have hcub : (m+2)^2 ≤ n^3 := by
    apply le_trans _ (Nat.pow_le_pow_left hlt 3)
    nlinarith [show 8 ≤ m^3 from Nat.pow_le_pow_left hm' 3]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le htwo
  have hpow : m^m.divisors.card * (m+2)^2 ≤ n^n.divisors.card * m^2 := by
    rw [hj, pow_add]
    calc
      _ = (m^j * (m+2)^2) * m^2 := by ring
      _ ≤ (n^j * n^3) * m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left hlt.le j) hcub)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact ((not_lt_of_ge (Nat.mul_le_mul_right (m^2) hlo)) (hhi.trans_le hpow)).elim

theorem sq_window {n x t : ℕ} (hn : 1 < n) (hxn : x ≤ n) (ht : 4 ≤ t)
    (hP : (∏ d ∈ n.divisors, d) ^ 2 = x^t) : x^t ≤ (a n)^2 ∧ (a n)^2 < (x+1)^t := by
  have hv := interval hn
  constructor
  · rw [← hP]
    exact Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans hv.1) 2
  have hh := Nat.pow_lt_pow_left hv.2 (by decide : 2 ≠ 0)
  rw [mul_pow, mul_pow, hP] at hh
  apply Nat.lt_of_mul_lt_mul_right
  apply lt_of_lt_of_le hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have he : x^2 * (n+2) ≤ (x+1)^2 * n := by nlinarith [Nat.mul_le_mul_left x hxn]
  calc
    _ = (x^2 * (n+2))^2 * x^j := by rw [pow_add]; ring
    _ ≤ ((x+1)^2 * n)^2 * (x+1)^j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left he 2) (Nat.pow_le_pow_left (by omega) j)
    _ = _ := by rw [pow_add]; ring

theorem power_obstruction {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n) :
    ¬ ∃ x : ℕ, n ^ n.divisors.card = x ^ m.divisors.card := by
  rintro ⟨x,hx⟩
  have hd := strict_drop hm hlt he
  have hs := (necessary hm hlt he).1
  have ht : 4 ≤ m.divisors.card := by omega
  have hn : 1 < n := by omega
  have hm' : 1 < m := by
    by_contra! h
    have hm1 : m = 1 := by omega
    exact index_one n hn (hm1 ▸ he)
  have hxdiv : x ∣ n := by
    apply (Nat.pow_dvd_pow_iff (by omega : m.divisors.card ≠ 0)).mp
    rw [← hx]
    exact pow_dvd_pow _ hd.le
  have hw := sq_window hn (Nat.le_of_dvd (by omega) hxdiv) ht ((prod_sq n).trans hx)
  have hmwin := sq_window hm' le_rfl ht (prod_sq m)
  rw [he] at hmwin
  have em : m = x := unique_root hmwin.1 hmwin.2 hw.1 hw.2
  rw [← em] at hxdiv
  exact (not_le_of_gt hd) (card_le_card (Nat.divisors_subset_of_dvd (by omega) hxdiv))

theorem twice_odd_excluded {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (ho : Odd n.divisors.card) (hd : m.divisors.card = 2*n.divisors.card) :
    a m ≠ a n := by
  intro he
  have hs := (necessary hm hlt he).1
  obtain ⟨x,hx,_⟩ := odd_window (show 1 < n by omega) hs ho rfl
  apply power_obstruction hm hlt he
  exact ⟨x, by rw [hd, pow_mul, ← hx]⟩

end PrefixEven
end

/-! ## Recovery -/
section
/-!
Excerpt from the proof of the second reduction for OEIS PrefixEven by
@intellicoins1, https://github.com/lefttosolve2/open-math-agents/pull/142105.
The prefix-product estimates there were adapted from the first reduction by
@tongjingqi, https://github.com/lefttosolve2/open-math-agents/pull/103238.
Only the least-prime-factor recovery section is included.
-/

namespace PrefixEven.T67Third

set_option maxHeartbeats 2000000 in
lemma third_shape {n q : ℕ} (hn : 1 < n) (hq : q ∣ n) (hpq : n.minFac < q)
    (third : ∀ d : ℕ, d ∣ n → d < q → d = 1 ∨ d = n.minFac) :
    q.Prime ∨ q = n.minFac ^ 2 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := by omega
  by_cases prime : q.Prime
  · exact Or.inl prime
  · right
    have hrp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hrlt : q.minFac < q := (Nat.not_prime_iff_minFac_lt hq2).mp prime
    have hrd : q.minFac ∣ n := (Nat.minFac_dvd q).trans hq
    have hr : q.minFac = p := (third q.minFac hrd hrlt).resolve_left hrp.ne_one
    have hpd : p ∣ q := by rw [← hr]; exact Nat.minFac_dvd q
    have hquotdiv : q / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hq
    have hqlt : q / p < q := Nat.div_lt_self (by omega) hp.one_lt
    have hlow : p ≤ q / p := by
      have hh := Nat.minFac_le_div (n := q) (by omega) prime
      simpa [hr] using hh
    have he : q / p = p := (third (q/p) hquotdiv hqlt).resolve_left (by omega)
    have eq := Nat.mul_div_cancel' hpd
    rw [he] at eq
    dsimp [p] at *
    nlinarith

set_option maxHeartbeats 2000000 in
private lemma prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors]
  simp [Ne.symm hp.ne_one]

set_option maxHeartbeats 2000000 in
private lemma power_card {p k : ℕ} (hp : p.Prime) : (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

set_option maxHeartbeats 2000000 in
lemma third_divisor_bound {n q : ℕ} (hn : 1 < n) (hcard : 5 ≤ n.divisors.card)
    (hq : q ∣ n) (hpq : n.minFac < q)
    (third : ∀ d : ℕ, d ∣ n → d < q → d = 1 ∨ d = n.minFac) :
    2 * n.minFac * q ≤ n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := by omega
  have shape := third_shape hn hq hpq third
  have n_ne_q : n ≠ q := by
    intro he
    subst n
    rcases shape with hprime | hsquare
    · have hh := prime_card hprime
      omega
    · have hh := power_card (k := 2) hp
      rw [← hsquare] at hh
      omega
  have n_ne_pq : n ≠ p*q := by
    intro he
    rcases shape with hprime | hsquare
    · have hne : p ≠ q := by omega
      have cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
        intro h
        have h' := (Nat.dvd_prime hprime).mp h
        rcases h' with h' | h'
        · exact hp.ne_one h'
        · exact hne h')
      have hpc := cop.card_divisors_mul
      rw [prime_card hp, prime_card hprime] at hpc
      rw [he] at hcard
      omega
    · have eq : p*q = p^3 := by rw [hsquare]; ring
      have hpc := power_card (k := 3) hp
      rw [he,eq] at hcard
      omega
  by_cases pdq : p ∣ q
  · have hqmul : 2*p ≤ q := by
      obtain ⟨t,ht⟩ := pdq
      have ht2 : 2 ≤ t := by nlinarith
      nlinarith
    have quotd : n/q ∣ n := Nat.div_dvd_of_dvd hq
    have quotbig : q ≤ n/q := by
      by_contra neg
      have hsmall : n/q < q := by omega
      rcases third (n/q) quotd hsmall with h1 | h2
      · have he := Nat.mul_div_cancel' hq
        rw [h1] at he
        apply n_ne_q
        simpa using he.symm
      · have he := Nat.mul_div_cancel' hq
        rw [h2] at he
        apply n_ne_pq
        nlinarith
    have he := Nat.mul_div_cancel' hq
    nlinarith
  · have cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr pdq
    have hdvd : p*q ∣ n := cop.mul_dvd_of_dvd_of_dvd hpd hq
    obtain ⟨t,ht⟩ := hdvd
    have ht2 : 2 ≤ t := by
      have prodpos : 0 < p*q := Nat.mul_pos (by omega) (by omega)
      by_contra bad
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · simp at ht; omega
      · simp at ht; exact n_ne_pq ht
    nlinarith
end PrefixEven.T67Third

namespace PrefixEven.T67Recovery
open Finset OMA.S_oeis_a220848

-- Prefix peeling and geometric bound from the proof in PR 103238.
private lemma peel {s : Finset ℕ} {z : ℕ} (hz : z ∈ s) (hm : ∀ x ∈ s, x ≤ z) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) = (∏ e ∈ s, e) +
      ∑ d ∈ s.erase z, ∏ e ∈ (s.erase z).filter (· ≤ d), e := by
  rw [← add_sum_erase _ _ hz, filter_eq_self.mpr hm]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdz, hds⟩ := mem_erase.mp hd
  have hlt := lt_of_le_of_ne (hm d hds) hdz
  congr 1
  ext e
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hes, hed⟩
    exact ⟨⟨by omega, hes⟩, hed⟩
  · tauto

private lemma geometric_tail (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) < 2 * (∏ e ∈ s, e) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert z s hz ih =>
    have hnot : z ∉ s := fun h => (hz z h).false
    have hmax : ∀ d ∈ insert z s, d ≤ z := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · exact (hz _ hd).le
    rw [peel (mem_insert_self _ _) hmax, erase_insert hnot, prod_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp; have := hs z (mem_insert_self _ _); omega
    · obtain ⟨x, hx⟩ := hne
      have hz2 : 2 ≤ z := by have := hs x (mem_insert_of_mem hx); have := hz x hx; omega
      have h := ih (fun x hx => hs x (mem_insert_of_mem hx))
      have := Nat.mul_le_mul_right (∏ e ∈ s, e) hz2
      omega

lemma leading_prefixes {n q : ℕ} (hn : 1 < n) (hc : 5 ≤ n.divisors.card)
    (hq : q ∣ n) (hpq : n.minFac < q)
    (third : ∀ d : ℕ, d ∣ n → d < q → d = 1 ∨ d = n.minFac) :
    let P := ∏ d ∈ n.divisors, d
    let R := a n - P - P/n
    n.minFac * P ≤ R*n^2 ∧ R*n^2 < (n.minFac+1)*P := by
  let p := n.minFac
  let z := n/p
  let w := n/q
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have pd : p ∣ n := Nat.minFac_dvd n
  have hzn : z*p = n := Nat.div_mul_cancel pd
  have hwn : w*q = n := Nat.div_mul_cancel hq
  have bound := PrefixEven.T67Third.third_divisor_bound hn hc hq hpq third
  change 2*p*q ≤ n at bound
  have hwp : 2*p ≤ w := (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr bound
  have hzpos : 0 < z := by nlinarith
  have hznlt : z < n := Nat.div_lt_self (by omega) hp2
  have hwz : w < z := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right p h
    have h₂ : w*p < w*q := Nat.mul_lt_mul_of_pos_left hpq (by omega : 0 < w)
    omega
  let S := n.divisors.erase n
  let T := S.erase z
  let U := T.erase w
  have nmem := Nat.mem_divisors_self n (by omega)
  have zmem : z ∈ S := mem_erase.mpr ⟨hznlt.ne,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd pd,by omega⟩⟩
  have wmem : w ∈ T := mem_erase.mpr ⟨hwz.ne,mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq,by omega⟩⟩⟩
  have zmax (d : ℕ) (hd : d ∈ S) : d ≤ z := by
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have he := Nat.div_mul_cancel hdvd
    have hdp := Nat.pos_of_mem_divisors hd
    have hcomp : 1 < n/d := by
      by_contra! small
      interval_cases h : n/d <;> simp_all
    have hprime := Nat.minFac_le_of_dvd hcomp (Nat.div_dvd_of_dvd hdvd)
    exact (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by nlinarith only [Nat.mul_le_mul_right d hprime, he])
  have wmax (d : ℕ) (hd : d ∈ T) : d ≤ w := by
    obtain ⟨hnez,hd⟩ := mem_erase.mp hd
    obtain ⟨hnen,hd⟩ := mem_erase.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have he := Nat.div_mul_cancel hdvd
    have hcomp : q ≤ n/d := by
      by_contra! small
      rcases third _ (Nat.div_dvd_of_dvd hdvd) small with h|h
      · rw [h,one_mul] at he; exact hnen he
      · apply hnez
        change n/d = p at h
        rw [h] at he
        exact (Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (he.trans (by simpa [mul_comm] using hzn.symm)))
    exact (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr (by nlinarith only [Nat.mul_le_mul_right d hcomp, he])
  let B := ∏ d ∈ S, d
  let C := ∏ d ∈ T, d
  let D := ∏ d ∈ U, d
  let E := ∑ d ∈ U, ∏ e ∈ U.filter (· ≤ d), e
  have prodN : n*B = ∏ d ∈ n.divisors, d := mul_prod_erase _ id nmem
  have prodZ : z*C = B := mul_prod_erase _ id zmem
  have prodW : w*D = C := mul_prod_erase _ id wmem
  have eSmall : E < 2*D := geometric_tail U (fun _ h => Nat.pos_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))))
  have es : E*p < C := calc
    E*p < 2*D*p := Nat.mul_lt_mul_of_pos_right eSmall (by omega)
    _ = (2*p)*D := by ring
    _ ≤ w*D := Nat.mul_le_mul_right D hwp
    _ = C := prodW
  have hA : a n = n*B + B + C + E := by
    unfold a
    rw [peel nmem (fun d hd => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)), ←prodN]
    change n*B + (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) = _
    rw [peel zmem zmax]
    change n*B + (B + (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e)) = _
    rw [peel wmem wmax]
    change n*B + (B + (C+E)) = n*B + B + C + E
    omega
  dsimp only
  rw [←prodN, Nat.mul_div_cancel_left B (by omega : 0 < n), hA]
  have hr : n*B+B+C+E-n*B-B = C+E := by omega
  rw [hr]
  change p * (n*B) ≤ (C+E)*n^2 ∧ (C+E)*n^2 < (p+1)*(n*B)
  rw [←prodZ,←hzn]
  constructor
  · nlinarith only [Nat.zero_le (E*(z*p)^2)]
  · have h := Nat.mul_lt_mul_of_pos_right es (Nat.mul_pos (Nat.mul_pos hzpos hzpos) (by omega : 0<p))
    nlinarith only [h]

lemma recover_minFac {n : ℕ} (hn : 1 < n) (hc : 5 ≤ n.divisors.card) :
    let P := ∏ d ∈ n.divisors, d
    (a n - P - P/n)*n^2/P = n.minFac := by
  let p := n.minFac
  let S := (n.divisors.erase 1).erase p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have h1 : 1 ∈ n.divisors := by simp [show n ≠ 0 by omega]
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hpm : p ∈ n.divisors.erase 1 := mem_erase.mpr
    ⟨hp.ne_one, Nat.mem_divisors.mpr ⟨hpd,by omega⟩⟩
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [S]; rw [card_erase_of_mem hpm,card_erase_of_mem h1]; omega
  let q := S.min' hne
  have hqm : q ∈ S := S.min'_mem _
  obtain ⟨hnep,hqm⟩ := mem_erase.mp hqm
  obtain ⟨hneone,hqm⟩ := mem_erase.mp hqm
  have qpos := Nat.pos_of_mem_divisors hqm
  have qd := Nat.dvd_of_mem_divisors hqm
  have pq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd (by omega) qd) (Ne.symm hnep)
  have third (d : ℕ) (hd : d ∣ n) (hlt : d < q) : d = 1 ∨ d = p := by
    by_contra! h
    have hm : d ∈ S := mem_erase.mpr ⟨h.2,mem_erase.mpr
      ⟨h.1,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩⟩
    exact (not_le_of_gt hlt) (S.min'_le _ hm)
  obtain ⟨lo,hi⟩ := leading_prefixes hn hc qd pq third
  exact Nat.div_eq_of_lt_le lo hi

end PrefixEven.T67Recovery
end

/-! ## DoubleIngredients -/
section
open Finset OMA.S_oeis_a220848

namespace PrefixEven

theorem count_forces_small_minFac {m : ℕ} (hm : 1 < m) (hc : 8 ≤ m.divisors.card) :
    6 * m.minFac ≤ m := by
  let p := m.minFac
  have hp := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
  have hsub : m.divisors.erase m ⊆ Finset.Icc 1 (m / m.minFac) := by
    intro d hd
    obtain ⟨hne,hd'⟩ := mem_erase.mp hd
    have hdv := Nat.dvd_of_mem_divisors hd'
    have hdpos := Nat.pos_of_mem_divisors hd'
    have hlt := lt_of_le_of_ne (max_div hd') hne
    have hq : 1 < m / d := by
      have he := Nat.mul_div_cancel' hdv
      by_contra! hh
      have := Nat.mul_le_mul_left d hh
      nlinarith
    have hf := Nat.minFac_le_of_dvd hq (Nat.div_dvd_of_dvd hdv)
    apply mem_Icc.mpr
    refine ⟨hdpos,(Nat.le_div_iff_mul_le (by omega : 0 < m.minFac)).mpr ?_⟩
    exact (Nat.mul_le_mul_left d hf).trans (Nat.mul_div_cancel' hdv).le
  have hs := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Nat.mem_divisors_self m (by omega)), Nat.card_Icc] at hs
  exact (Nat.le_div_iff_mul_le (by omega : 0 < m.minFac)).mp (by omega)

theorem parity_of_value {m : ℕ} (hm : 1 < m) (hc : Even m.divisors.card) :
    Even (a m) ↔ Odd m := by
  constructor
  · intro he
    by_contra ho
    have ht : Even m := Nat.not_odd_iff_even.mp ho
    have hp : m.minFac = 2 := by
      have hd := Nat.minFac_le_of_dvd (show 2 ≤ 2 by decide) (even_iff_two_dvd.mp ht)
      have := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
      omega
    have hdiv := minFac_dvd_pred hm
    rw [hp] at hdiv
    have ha : 0 < a m := prefix_pos (fun d h => Nat.pos_of_mem_divisors h)
      ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact (by have := even_iff_two_dvd.mp he; omega)
  · intro hodd
    unfold a
    rw [Finset.even_sum_iff_even_card_odd, Finset.filter_eq_self.mpr]
    · exact hc
    · intro d _
      apply Finset.prod_induction _ (fun t : ℕ => Odd t)
      · exact fun _ _ => Odd.mul
      · exact odd_one
      · intro e he
        obtain ⟨v,hv⟩ := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
        rw [hv, Nat.odd_mul] at hodd
        exact hodd.1

theorem parity_index_minFac {m : ℕ} (hm : 1 < m) :
    Even (m + m.minFac) := by
  rcases Nat.even_or_odd m with he | ho
  · have h := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
    have ht := Nat.minFac_le_of_dvd (show 2 ≤ 2 by decide) (even_iff_two_dvd.mp he)
    have h2 : m.minFac = 2 := by omega
    rw [h2]
    exact he.add (by decide : Even (2:ℕ))
  · have hpo := ho
    obtain ⟨v,hv⟩ := Nat.minFac_dvd m
    rw [hv, Nat.odd_mul] at hpo
    exact ho.add_odd hpo.1

theorem scaled_third {m t : ℕ} (hm : 1 < m) (hc : 5 ≤ m.divisors.card)
    (ht : 0 < t) (he : (∏ d ∈ m.divisors, d) = t*m^2) :
    (m^2 + m + m.minFac) * t ≤ a m ∧ a m < (m^2 + m + m.minFac + 1)*t := by
  have hrec := PrefixEven.T67Recovery.recover_minFac hm hc
  change (a m - (∏ d ∈ m.divisors, d) - (∏ d ∈ m.divisors, d)/m) * m^2 / (∏ d ∈ m.divisors, d) = m.minFac at hrec
  have hmul : (∏ d ∈ m.divisors, d) / m = t*m := by
    rw [he, pow_two, ← mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < m)]
  have hle := (interval hm).1
  rw [hmul,he] at hle hrec
  let R := a m - t*m^2 - t*m
  have hdiv : R/t = m.minFac := by
    have hv : R * m^2 / (t*m^2) = R / t := Nat.mul_div_mul_right R t (by positivity)
    rw [← hv]
    exact hrec
  have hr : a m = R + t*m + t*m^2 := by unfold R; omega
  have hlo : m.minFac*t ≤ R := by rw [← hdiv]; exact Nat.div_mul_le_self _ _
  have hhi : R < (m.minFac+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
  rw [hr]
  constructor <;> nlinarith only [hlo,hhi]

end PrefixEven
end

/-! ## FourTerms -/
section
open Finset OMA.S_oeis_a220848
namespace PrefixEven

lemma large_proper_divisor {n : ℕ} (hn : 1 < n) :
    let z := n / n.minFac
    z ∈ n.divisors.erase n ∧ z * n.minFac = n ∧ ∀ d ∈ n.divisors.erase n, d ≤ z := by
  have h0 : 0 < n := by omega
  have hp := (Nat.minFac_prime hn.ne').two_le
  have hd := Nat.minFac_dvd n
  refine ⟨mem_erase.mpr ⟨(Nat.div_lt_self h0 hp).ne,
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,h0.ne'⟩⟩, Nat.div_mul_cancel hd, ?_⟩
  intro d hd'
  obtain ⟨hne, hmem⟩ := mem_erase.mp hd'
  have hdv := Nat.dvd_of_mem_divisors hmem
  have he := Nat.div_mul_cancel hdv
  have hlt := lt_of_le_of_ne (max_div hmem) hne
  have hq : 1 < n / d := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right d h
    omega
  have hmin := Nat.minFac_le_of_dvd hq (Nat.div_dvd_of_dvd hdv)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n.minFac)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right d hmin).trans he.le

lemma four_terms {n : ℕ} (hn : 1 < n) (hc : 4 ≤ n.divisors.card) :
    ∃ q B C E : ℕ, n.minFac < q ∧
      (∀ v : ℕ, v ∣ n → n.minFac < v → q ≤ v) ∧
      a n = (∏ d ∈ n.divisors, d) + B + C + E ∧ n*B = (∏ d ∈ n.divisors, d) ∧
      n*C = n.minFac*B ∧ q*C ≤ n*E ∧ n*E < 2*q*C ∧
      n*E ≤ B := by
  let S := n.divisors.erase n
  let z := n/n.minFac
  let T := S.erase z
  have h0 : 0 < n := by omega
  have hnmem := Nat.mem_divisors_self n h0.ne'
  obtain ⟨hzmem,hz,hzmax⟩ := large_proper_divisor hn
  change z ∈ S at hzmem
  change z * n.minFac = n at hz
  have hScard : S.card = n.divisors.card - 1 := card_erase_of_mem hnmem
  have hTcard : T.card = S.card - 1 := card_erase_of_mem hzmem
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let w := T.max' hT
  let q := n / w
  let U := T.erase w
  have hwmem : w ∈ T := T.max'_mem hT
  have hwmax : ∀ d ∈ T, d ≤ w := fun d hd => T.le_max' _ hd
  have hUcard : U.card = T.card - 1 := card_erase_of_mem hwmem
  have hm : w ∈ S := (mem_erase.mp hwmem).2
  have hwm : w ∈ n.divisors := (mem_erase.mp hm).2
  have hw : w*q = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hwm)
  have hwz : w < z := lt_of_le_of_ne (hzmax _ hm) (mem_erase.mp hwmem).1
  have hp := (Nat.minFac_prime hn.ne').two_le
  have hpq : n.minFac < q := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left w h
    have h₂ := Nat.mul_lt_mul_of_pos_right hwz (show 0 < n.minFac by omega)
    omega
  have hq : ∀ v : ℕ, v ∣ n → n.minFac < v → q ≤ v := by
    intro v hv hlt
    let d := n/v
    have hd : d*v = n := Nat.div_mul_cancel hv
    have hdm : d ∈ S := mem_erase.mpr ⟨(Nat.div_lt_self h0 (by omega : 1<v)).ne,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,h0.ne'⟩⟩
    have hdne : d ≠ z := by
      intro he
      have hpos : 0 < z := by omega
      rw [he] at hd
      exact hlt.ne (Nat.eq_of_mul_eq_mul_left hpos (hz.trans hd.symm))
    have hdw := hwmax d (mem_erase.mpr ⟨hdne,hdm⟩)
    have hwp := Nat.pos_of_mem_divisors hwm
    apply Nat.le_of_mul_le_mul_left _ hwp
    rw [hw, ← hd]
    exact Nat.mul_le_mul_right _ hdw
  let B := ∏ d ∈ S, d
  let C := ∏ d ∈ T, d
  let D := ∏ d ∈ U, d
  let E := (∑ d ∈ U, ∏ e ∈ U.filter (· ≤ d), e)
  have hB : n*B = (∏ d ∈ n.divisors, d) := mul_prod_erase _ id hnmem
  have hC : z*C = B := mul_prod_erase _ id hzmem
  have hD : w*D = C := mul_prod_erase _ id hwmem
  have hC' : n*C = n.minFac*B := by
    rw [← hC, ← mul_assoc, mul_comm n.minFac z, hz]
  have hD' : n*D = q*C := by rw [← hD, ← hw]; ring
  have pos : ∀ d ∈ U, 0 < d := fun d h => Nat.pos_of_mem_divisors
      (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h)))
  have hne : U.Nonempty := card_pos.mp (by omega)
  have hED : D ≤ E := by
    unfold E D
    rw [pop (U.max'_mem hne) (fun d h => U.le_max' _ h)]
    omega
  have hE : E < 2*D := tail_lt U pos
  have heq : a n = (∏ d ∈ n.divisors, d) + B + C + E := by
    change (∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (· ≤ d), e) = _
    have hfirst : (∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (· ≤ d), e) = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) + (∏ d ∈ n.divisors, d) := pop hnmem (fun _ hd => max_div hd)
    have hsecond : (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) = (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) + B := pop hzmem hzmax
    have hthird : (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) = E + C := pop hwmem hwmax
    rw [hfirst,hsecond,hthird]
    omega
  refine ⟨q,B,C,E,hpq,hq,heq,hB,hC',?_,?_,?_⟩
  · rw [← hD']
    exact Nat.mul_le_mul_left _ hED
  · rw [mul_assoc,← hD',mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hE h0
  · by_cases h4 : n.divisors.card = 4
    · have h1 : 1 ∈ U := by
        have h1S : 1 ∈ S := mem_erase.mpr ⟨hn.ne,Nat.one_mem_divisors.mpr h0.ne'⟩
        have hzp : 1 < z := by
          have := Nat.pos_of_mem_divisors hwm
          omega
        have h1T : 1 ∈ T := mem_erase.mpr ⟨hzp.ne,h1S⟩
        have hwp : 1 < w := by
          obtain ⟨d,hd⟩ := hne
          have hpos := pos _ hd
          obtain ⟨hdw,hd⟩ := mem_erase.mp hd
          have := hwmax d hd
          omega
        exact mem_erase.mpr ⟨hwp.ne,h1T⟩
      have heU : U = {1} := by
        symm
        apply Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr h1)
        rw [card_singleton]
        omega
      have he1 : E = 1 := by simp [E,heU]
      have hnprod := (even_window hn (by decide : 2 ≤ 2) h4).1
      have hb : B = n := Nat.eq_of_mul_eq_mul_left h0 (by rw [hB,hnprod,sq])
      rw [he1,hb,mul_one]
    · have ht := PrefixEven.T67Recovery.recover_minFac hn (show 5 ≤ n.divisors.card by omega)
      have hp0 : 0 < (∏ d ∈ n.divisors, d) := prod_pos fun d hd => Nat.pos_of_mem_divisors hd
      change (a n - (∏ d ∈ n.divisors, d) - (∏ d ∈ n.divisors, d)/n)*n^2 / (∏ d ∈ n.divisors, d) = n.minFac at ht
      have hdiv : (∏ d ∈ n.divisors, d) / n = B := by rw [← hB,Nat.mul_div_cancel_left B h0]
      rw [hdiv, heq, show (∏ d ∈ n.divisors, d)+B+C+E-(∏ d ∈ n.divisors, d)-B = C+E by omega] at ht
      have hlt := (Nat.div_lt_iff_lt_mul hp0).mp
        (show (C+E)*n^2/(∏ d ∈ n.divisors, d) < n.minFac+1 by omega)
      rw [← hB] at hlt
      have hlt' : n*(n*E) < n*B := by
        linarith only [hlt,congrArg (n * ·) hC']
      exact (Nat.lt_of_mul_lt_mul_left hlt').le
end PrefixEven
end

/-! ## ScaledLayers -/
section
open OMA.S_oeis_a220848
namespace PrefixEven

lemma translate_pos {m n X v k : ℕ} (hm : 1 < m) (hn : 1 < n)
    (he : a m = a n) (hxm : X = m*v) (hv : 2 ≤ v)
    (hp : (∏ d ∈ m.divisors, d) = X^(k+1)) (hp' : (∏ d ∈ n.divisors, d) = n^(k+1)) : X < n := by
  by_contra! h
  have hl := (interval hm).1
  have hu := (interval hn).2
  rw [hp,pow_succ,he,show X^k*X/m = X^k*v by
    rw [hxm,show (m*v)^k*(m*v)=(m*v)^k*v*m by ring, Nat.mul_div_cancel _ (by omega : 0 < m)]] at hl
  rw [hp',pow_succ,show n^k*n*(n+2) = n^k*(n+2)*n by ring] at hu
  have h' := Nat.lt_of_mul_lt_mul_right hu
  have hle := Nat.mul_le_mul (Nat.pow_le_pow_left h k) (show n+2 ≤ X+v by omega)
  linarith only [hl,h',hle]

lemma first_layers {m X v k : ℕ} (hm : 1 < m) (hc : 5 ≤ m.divisors.card)
    (hxm : X = m*v) (hv : 2 ≤ v) (hp : (∏ d ∈ m.divisors, d) = X^(k+2)) :
    (X^2 + v*X + m.minFac*v^2)*X^k ≤ a m ∧
    a m < (X^2 + v*X + (m.minFac+1)*v^2)*X^k := by
  have hx : 0 < X := by rw [hxm]; positivity
  have hpp : (∏ d ∈ m.divisors, d) = (v^2*X^k)*m^2 := by rw [hp,pow_add,hxm]; ring
  obtain ⟨h1,h2⟩ := scaled_third hm hc (by positivity) hpp
  rw [hxm] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2]

lemma first_layers_sharp {m X v k : ℕ} (hm : 1 < m) (hc : 4 ≤ m.divisors.card)
    (hxm : X = m*v) (hv : m.minFac < v) (hvd : v ∣ m) (hp : (∏ d ∈ m.divisors, d) = X^(k+2)) :
    X*a m < (X*(X^2+v*X+m.minFac*v^2)+2*m.minFac*v^4)*X^k := by
  obtain ⟨q,B,C,E,_,hq,ha,hB,hC,_,hE,_⟩ := four_terms hm hc
  have hqv := hq v hvd hv
  have hm0 : 0 < m := by omega
  have hb : B=v*X*X^k := by
    apply Nat.eq_of_mul_eq_mul_left hm0
    rw [hB,hp,pow_add,hxm]; ring
  have hcc : C=m.minFac*v^2*X^k := by
    apply Nat.eq_of_mul_eq_mul_left hm0
    rw [hC,hb,hxm]; ring
  have hEe : X*E < 2*m.minFac*v^4*X^k := by
    have h : m*E < 2*v*C := hE.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqv))
    have h' := Nat.mul_lt_mul_of_pos_right h (show 0 < v by omega)
    rw [hcc] at h'
    rw [show X*E=m*E*v by rw [hxm]; ring]
    linarith only [h']
  rw [ha,hp,pow_add,hb,hcc]
  linarith only [hEe]

lemma second_layers {n k : ℕ} (hn : 1 < n) (hc : 4 ≤ n.divisors.card)
    (hp : (∏ d ∈ n.divisors, d) = n^(k+2)) :
    (n*(n^2+n+n.minFac)+n.minFac^2)*n^k ≤ n*a n ∧
    a n ≤ (n^2+n+n.minFac+1)*n^k := by
  obtain ⟨q,B,C,E,hq,_,ha,hB,hC,hL,_,hE⟩ := four_terms hn hc
  have hn0 : 0 < n := by omega
  have hb : B = n*n^k := by
    apply Nat.eq_of_mul_eq_mul_left hn0
    rw [hB,hp,pow_add]; ring
  have hcc : C=n.minFac*n^k := by
    apply Nat.eq_of_mul_eq_mul_left hn0
    rw [hC,hb]; ring
  have hl := (Nat.mul_le_mul_right C hq.le).trans hL
  rw [hcc] at hl
  rw [hb] at hE
  have he := Nat.le_of_mul_le_mul_left hE hn0
  rw [ha,hp,pow_add,hb,hcc]
  constructor <;> linarith only [hl,he]

lemma ave_even {m : ℕ} (hm : 1 < m) (he : Even (a m)) :
    Odd m ∧ Even m.divisors.card := by
  have hodd : Odd m := by
    by_contra ho
    have ht : Even m := Nat.not_odd_iff_even.mp ho
    have hp : m.minFac = 2 := by
      have hd := Nat.minFac_le_of_dvd (show 2 ≤ 2 by decide) (even_iff_two_dvd.mp ht)
      have := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
      omega
    have hdiv := minFac_dvd_pred hm
    rw [hp] at hdiv
    have ha : 0 < a m := prefix_pos (fun d h => Nat.pos_of_mem_divisors h)
      ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact (by have := even_iff_two_dvd.mp he; omega)
  refine ⟨hodd,?_⟩
  unfold a at he
  rw [Finset.even_sum_iff_even_card_odd, Finset.filter_eq_self.mpr] at he
  · exact he
  intro d _
  apply Finset.prod_induction _ (fun t : ℕ => Odd t)
  · exact fun _ _ => Odd.mul
  · exact odd_one
  · intro e he
    obtain ⟨w,hw⟩ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    rw [hw,Nat.odd_mul] at hodd
    exact hodd.1

end PrefixEven
end

/-! ## SharpBinomial -/
section
/-! Second-order bounds with a uniform denominator.
The telescoping step subtracts (k+1) t² (x+t)^k at stage k+1. -/
namespace PrefixEven

lemma binom_first_lower {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (k : ℕ) :
    (x + (↑k + 1) * t) * x^k ≤ (x + t)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ x+t)
    push_cast
    rw [pow_succ _ (k+1), pow_succ x k]
    linarith only [h, show 0 ≤ ((k:ℝ)+1)*t^2*x^k by positivity]

lemma binom_weighted {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (k : ℕ) :
    (x - (↑k+1)*t) * (x+t)^(k+1) ≤
      (x^2 - ((↑k+1)*(↑k+2)/2)*t^2) * x^k := by
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hx.le
    have hpow := pow_le_pow_left₀ hx.le (show x ≤ x+t by linarith) (k+1)
    have hterm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ ((k:ℝ)+2)*t^2 by positivity)
    push_cast
    calc
      _ = x * ((x - (↑k+1)*t) * (x+t)^(k+1)) - (↑k+2)*t^2*(x+t)^(k+1) := by ring
      _ ≤ x * ((x^2 - ((↑k+1)*(↑k+2)/2)*t^2) * x^k) - (↑k+2)*t^2*x^(k+1) :=
        sub_le_sub hmul hterm
      _ = _ := by ring

lemma binom_weighted_coarse {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (k : ℕ) :
    (x - (↑k+1)*t) * (x+t)^k ≤ x*x^k := by
  have h := binom_weighted hx ht k
  have h0 : 0 ≤ ((↑k+1)*(↑k+2)/2)*t^2*x^k := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < x+t by positivity)
  rw [pow_succ _ k] at h
  have h1 : 0 ≤ x*x^k*t := by positivity
  linarith only [h,h0,h1]

lemma gap_algebra {m p u : ℝ} (hp : 2 ≤ p) (hsmall : 6*p ≤ m)
    (hub : u ≤ m+p-2) :
    (m^2 - u) * (m^2 + m + p) > m^4 - u^2 / 2 + m^2 + 2*m := by
  have hm : 12 ≤ m := by linarith
  have h1 : (m+p)^2 ≤ (7*m/6)^2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have h2 : 12*m ≤ m^2 := by nlinarith
  have h3 : 2^2 ≤ (m+p-u)^2 := by
    apply pow_le_pow_left₀ (by norm_num) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left hub (sq_nonneg m)
  linarith only [h1,h2,h3,h4,hm]

theorem incompatible_windows {m p t A r : ℝ} (hp : 2 ≤ p) (hsmall : 6*p ≤ m)
    (ht : 0 ≤ t) (k : ℕ) (hr : r = ↑k + 1)
    (hpar : r*t ≤ m + p - 2 ∨ m + p ≤ r*t)
    (lo₁ : (m^2 + m + p) * (m^2)^k ≤ A)
    (hi₁ : A < (m^2 + m + p + 1) * (m^2)^k)
    (lo₂ : (m^2+t+1) * (m^2+t)^k ≤ A)
    (hi₂ : A * m < ((m^2+t+1)*m+2) * (m^2+t)^k) : False := by
  have hm : 0 < m := by linarith
  have hx : 0 < m^2 := by positivity
  have hpos : 0 < (m^2)^k := by positivity
  rcases hpar with h | h
  · have hdist : 0 < m^2 - r*t := by nlinarith
    have hgap := gap_algebra hp hsmall h
    have hw : (m^2 - r*t) * (m^2+t)^(k+1) ≤
        (m^4 - (r*t)^2/2) * (m^2)^k := by
      have hb := binom_weighted hx ht k
      rw [← hr] at hb
      refine hb.trans ?_
      apply mul_le_mul_of_nonneg_right _ hpos.le
      rw [hr]
      linarith only [show 0 ≤ ((k:ℝ)+1)*t^2 by positivity]
    have hc := binom_weighted_coarse hx ht k
    rw [← hr] at hc
    have hfirst := mul_le_mul_of_nonneg_right hw hm.le
    have hnext := mul_le_mul_of_nonneg_right hc (show 0 ≤ m+2 by linarith)
    have hsmall' := mul_lt_mul_of_pos_left hi₂ hdist
    have hlarge := mul_le_mul_of_nonneg_left lo₁ (show 0 ≤ (m^2-r*t)*m by positivity)
    have hlast := mul_lt_mul_of_pos_right hgap (show 0 < (m^2)^k*m by positivity)
    rw [pow_succ _ k] at hfirst
    linarith only [hfirst,hnext,hsmall',hlarge,hlast]
  · have hlow := binom_first_lower hx ht k
    rw [← hr, pow_succ _ k] at hlow
    have hpow := pow_le_pow_left₀ hx.le (show m^2 ≤ m^2+t by linarith) k
    have hu' := mul_le_mul_of_nonneg_right h hpos.le
    linarith only [hi₁,lo₂,hlow,hpow,hu']

end PrefixEven
end

/-! ## SecondOrder -/
section
/-!
Comparison of the first two orders in the translation n = x + t.
The positive fourth term is kept because the first three may cancel.
-/
namespace PrefixEven

lemma binom_second_lower {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (k : ℕ) :
    (x^2 + (↑k + 2) * t*x + (↑k+2)*(↑k+1)/2*t^2) * x^k ≤ (x+t)^(k+2) := by
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ x+t by positivity)
    push_cast
    rw [pow_succ _ (k+2), pow_succ x k]
    linarith only [h,show 0 ≤ ((k:ℝ)+2)*(↑k+1)/2*t^3*x^k by positivity]

lemma second_lower {x t A g : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hg : 0 ≤ g) (k : ℕ)
    (hl : ((x+t)^2+(x+t)+g+g^2/(x+t))*(x+t)^k ≤ A*x^k) :
    x^2+((↑k+2)*t+1)*x + ((↑k+2)*(↑k+1)/2*t^2 + (↑k+1)*t) + g + g^2/(x+t) ≤ A := by
  have h₁ := binom_second_lower hx ht k
  have h₂ := binom_first_lower hx ht k
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le
    (show x ≤ x+t by linarith) k) (show 0 ≤ g+g^2/(x+t) by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < x^k by positivity)
  rw [pow_add] at h₁ h₂
  linarith only [h₁,h₂,h₃,hl]

lemma second_upper {x t A g : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hg : 0 ≤ g) (k : ℕ) (hu : (↑k+2)*t < x)
    (hh : A*x^k ≤ ((x+t)^2+(x+t)+g+1)*(x+t)^k) :
    (x-(↑k+2)*t)*A ≤ x*(x^2+x+g+1-t-(↑k+2)*(↑k+3)/2*t^2) := by
  have h₁ := binom_weighted hx ht (k+1)
  have h₂ := binom_weighted_coarse hx ht (k+1)
  have h₃ := binom_weighted_coarse hx ht k
  have htt := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le
    (show x ≤ x+t by linarith) k) ht
  have h₄ : (x-(↑k+2)*t)*(x+t)^k ≤ x*x^k := by
    have h₀ := mul_nonneg ht (show 0 ≤ (x+t)^k by positivity)
    linarith only [h₀,h₃]
  have hg' := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ g+1 by linarith)
  have h₅ : (x-(↑k+2)*t)*(x+t)^(k+1) ≤ x*x^(k+1)-t*x^(k+1) := by
    have hz := binom_weighted hx ht k
    have htt' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le
      (show x ≤ x+t by linarith) (k+1)) ht
    rw [pow_succ x k] at htt' ⊢
    have hl : 0 ≤ ((k:ℝ)+1)*(↑k+2)/2*t^2*x^k := by positivity
    linarith only [hz,htt',hl]
  push_cast at h₁
  have hmul := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu.le)
  apply le_of_mul_le_mul_right _ (show 0 < x^k by positivity)
  rw [show k+1+1=k+2 by omega, pow_add, pow_succ x k] at h₁
  rw [pow_succ, pow_succ] at h₅
  linarith only [h₁,h₅,hg',hmul]

end PrefixEven
end

/-! ## IntegerGap -/
section
namespace PrefixEven

lemma first_translation {x v p g t u : ℝ}
    (hp : 2 ≤ p) (hpv : p ≤ v) (hx : (p+1)*v^2 ≤ x)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ v-1) (hg : 0 ≤ g)
    (hsq : g^2 ≤ x+t)
    (h : (x-u)*(x^2+v*x+p*v^2) ≤ x*(x^2+x+g+1-t-u*(u+t)/2)) :
    v-2 < u := by
  have hv : 2 ≤ v := hp.trans hpv
  have h3 : 3*v^2 ≤ x := by
    linarith only [hx, mul_le_mul_of_nonneg_right hp (sq_nonneg v)]
  have hxx : 2*v+2 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hu0 : 0 ≤ u := ht.trans htu
  have hgl : g+1 < x := by nlinarith [sq_nonneg (g-(x-1))]
  by_contra! hbad
  have hA : x*u*v ≤ (x-u)*p*v^2 := by
    have h₁ : u*v ≤ v^2 := by nlinarith
    have h₂ : x ≤ (x-u)*p := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h₁ hx0.le,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg v)]
  have hB : x*x < x*(v-u-1)*x + x*(x-g-1) := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ v-u-1 by linarith) (sq_nonneg x)
    linarith only [hh, mul_pos hx0 (show 0 < x-g-1 by linarith)]
  linarith only [h,hA,hB,show 0 ≤ x*(t+u*(u+t)/2) by positivity]

lemma shifted_comparison {x v p g t u : ℝ}
    (he : u+1 = v)
    (h : (x-u)*(x^2+v*x+p*v^2) ≤ x*(x^2+x+g+1-t-u*(u+t)/2)) :
    x*(p*v^2-(u-t)*(u+2)/2-g-1) ≤ u*p*v^2 := by
  subst v
  linarith only [h]

lemma comparison_minFac {x v p g t u : ℝ}
    (hp : 2 ≤ p) (hpv : p ≤ v) (hx : (p+1)*v^2 ≤ x)
    (ht : 0 ≤ t) (he : u+1 = v)
    (h : x*(p*v^2-(u-t)*(u+2)/2-g-1) ≤ u*p*v^2) :
    v^2 < g := by
  have hv : 2 ≤ v := hp.trans hpv
  have hx0 : 0 < x := by nlinarith only [hx,hv,
    mul_le_mul_of_nonneg_right hp (sq_nonneg v),sq_nonneg (v-2)]
  have hu : 0 < u := by linarith
  have hpp : p*v^2 < x := by nlinarith
  have h₁ : p*v^2-(u-t)*(u+2)/2-g-1 < u := by
    apply lt_of_mul_lt_mul_left _ hx0.le
    linarith only [h, mul_lt_mul_of_pos_left hpp hu]
  have hv2 : (u-t)*(u+2) ≤ v^2-1 := by nlinarith
  linarith only [h₁, hv2, he, mul_le_mul_of_nonneg_right hp (sq_nonneg v),sq_nonneg (v-1)]

lemma comparison_integrality {x v p g t u : ℝ}
    (hp : 2 ≤ p) (hpv : p ≤ v) (he : u+1 = v) (hx : v^4 ≤ x)
    (h : x*(p*v^2-(u-t)*(u+2)/2-g-1) ≤ u*p*v^2) :
    p*v^2 < (u-t)*(u+2)/2+g+2 := by
  have hv : 0 < v := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hup : u*p < v^2 := by nlinarith
  have hsmall : u*p*v^2 < x := by
    linarith only [hx,mul_lt_mul_of_pos_right hup (show 0 < v^2 by positivity)]
  have hx' : p*v^2-(u-t)*(u+2)/2-g-1 < 1 := by
    apply lt_of_mul_lt_mul_left _ hx0.le
    linarith only [h,hsmall]
  linarith

lemma comparison_final {x v p g t u q : ℝ}
    (hp : 3 ≤ p) (hpv : p ≤ v) (he : u+1 = v) (hx : v^4 ≤ x)
    (ht : 0 ≤ t) (htu : t ≤ u) (hq : q ≤ v)
    (h : p*v^2 ≤ (u-t)*(u+2)/2+g) :
    2*p*q*v^3/x ≤ g^2/(x+t) := by
  have hv : 3 ≤ v := hp.trans hpv
  have hv0 : 0 < v := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hlg : (p-1/2)*v^2 ≤ g := by
    have hv2 : (u-t)*(u+2) ≤ v^2-1 := by nlinarith
    linarith
  have hc : 25*p ≤ 12*(p-1/2)^2 := by nlinarith
  have hp0 : 0 < p := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (p-1/2)*v^2 by
    have : 0 ≤ p-1/2 := by linarith
    positivity) hlg 2
  have hg : (25*p)*v^4 ≤ 12*g^2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ v^4)]
  have ht24 : 24*(x+t) ≤ 25*x := by
    have hv3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hv 3
    linarith only [hx,he,htu,mul_le_mul_of_nonneg_right hv3 hv0.le,hv]
  apply (div_le_div_iff₀ hx0 (by positivity : 0 < x+t)).mpr
  have hqy := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*p*v^3*(x+t) by positivity)
  have hxv := mul_le_mul_of_nonneg_left ht24 (show 0 ≤ p*v^4 by positivity)
  linarith only [hqy,hxv,mul_le_mul_of_nonneg_left hg hx0.le]

end PrefixEven
end

/-! ## CompareBases -/
section
namespace PrefixEven

lemma shift_bounds {x v p g t u B : ℝ} {k : ℕ}
    (hp : 2 ≤ p) (hpv : p ≤ v) (hx : (p+1)*v^2 ≤ x)
    (ht : 0 ≤ t) (hu : u = (↑k+2)*t) (hg : 0 ≤ g) (hsq : g^2 ≤ x+t)
    (hmlo : (x^2+v*x+p*v^2)*x^k ≤ B) (hmhi : B < (x^2+v*x+(p+1)*v^2)*x^k)
    (hnlo : ((x+t)*((x+t)^2+(x+t)+g)+g^2)*(x+t)^k ≤ (x+t)*B)
    (hnhi : B ≤ ((x+t)^2+(x+t)+g+1)*(x+t)^k) :
    u < v ∧ (u ≤ v-1 → v-2 < u) ∧
    (u+1 = v → v^2 < g ∧
      (v^4 ≤ x → p*v^2 < (u-t)*(u+2)/2+g+2) ∧
      x^2+(u+1)*x+(u-t)*(u+2)/2+g+g^2/(x+t) ≤ B/x^k) := by
  have hv : 2 ≤ v := hp.trans hpv
  have hxv : v < x := by
    nlinarith only [hv,hx, mul_le_mul_of_nonneg_right hp (sq_nonneg v)]
  have hx0 : 0 < x := by linarith
  have hxk : 0 < x^k := by positivity
  have hnt : 0 < x+t := by positivity
  have htu : t ≤ u := by linarith [show 0 ≤ (k:ℝ)*t by positivity]
  have hl : ((x+t)^2+(x+t)+g+g^2/(x+t))*(x+t)^k ≤ B := by
    apply le_of_mul_le_mul_left _ hnt
    rw [← mul_assoc,mul_add, mul_div_cancel₀ _ hnt.ne']
    exact hnlo
  have hlow : x^2+(u+1)*x+(u-t)*(u+2)/2+g+g^2/(x+t) ≤ B/x^k := by
    have h := second_lower (A:=B/x^k) hx0 ht hg k (by rw [div_mul_cancel₀ _ hxk.ne']; exact hl)
    rw [hu]
    linarith only [h]
  have hlo := (le_div_iff₀ hxk).mpr hmlo
  have hhi := (div_lt_iff₀ hxk).mpr hmhi
  have huv : u < v := by
    have h1 : 0 ≤ (u-t)*(u+2) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ g^2/(x+t) := by positivity
    apply lt_of_mul_lt_mul_right _ hx0.le
    linarith only [h1,h2,hlow,hhi,hx,hg]
  have hux := huv.trans hxv
  have hcomp : (x-u)*(x^2+v*x+p*v^2) ≤ x*(x^2+x+g+1-t-u*(u+t)/2) := by
    have hi := second_upper (A:=B/x^k) hx0 ht hg k (by rwa [← hu])
      (by rw [div_mul_cancel₀ _ hxk.ne']; exact hnhi)
    have h := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hux.le)
    rw [hu] at h ⊢
    linarith only [hi,h]
  refine ⟨huv,fun he => first_translation hp hpv hx ht htu he hg hsq hcomp,?_⟩
  intro he
  have hc := shifted_comparison he hcomp
  exact ⟨comparison_minFac hp hpv hx ht he hc,fun h4 => comparison_integrality hp hpv he h4 hc,hlow⟩

lemma contradiction_shift {x v p g t u B : ℝ} {k : ℕ}
    (hp : 3 ≤ p) (hpv : p ≤ v) (he : u+1 = v) (hx : v^4 ≤ x)
    (ht : 0 ≤ t) (htu : t ≤ u)
    (h : p*v^2 ≤ (u-t)*(u+2)/2+g)
    (hm : x*B < (x*(x^2+v*x+p*v^2)+2*p*v^4)*x^k)
    (hn : x^2+(u+1)*x+(u-t)*(u+2)/2+g+g^2/(x+t) ≤ B/x^k) : False := by
  have hv : 0 < v := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hxk : 0 < x^k := by positivity
  have h₁ := comparison_final hp hpv he hx ht htu le_rfl h
  have h₂ : B/x^k < x^2+v*x+p*v^2+2*p*v*v^3/x := by
    apply lt_of_mul_lt_mul_left _ hx0.le
    rw [mul_add x _ (_ / x),mul_div_cancel₀ _ hx0.ne',← mul_div_assoc]
    apply (div_lt_iff₀ hxk).mpr
    linarith only [hm]
  rw [he] at hn
  linarith only [h₁,h₂,hn,h]

end PrefixEven
end

/-! ## PowerBase -/
section
namespace PrefixEven

lemma minFac_power_limit {m s t : ℕ} (hm : 1 < m) (hD : s < m.divisors.card) (ht : 0 < t)
    (he : m.minFac^s = m^t) : m.divisors.card = s+1 ∧ t = 1 := by
  have hp := Nat.minFac_prime hm.ne'
  have hd : m ∣ m.minFac^s := by rw [he]; exact dvd_pow_self _ ht.ne'
  obtain ⟨l,hle,hml⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hcard : m.divisors.card = l+1 := by
    calc
      _ = (m.minFac^l).divisors.card := congrArg (fun n : ℕ => n.divisors.card) hml
      _ = _ := by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hls : l=s := by omega
  have hpow : m^t = m^1 := by rw [← he, pow_one, ← hls]; exact hml.symm
  exact ⟨by omega, (pow_right_strictMono₀ hm).injective hpow⟩

lemma power_base_factors {m s X : ℕ} (hm : 1 < m) (hs : 3 ≤ s) (hseven : Even s)
    (hD : s < m.divisors.card) (h2 : m.divisors.card < 2*s)
    (he : X^s = m^m.divisors.card) :
    ∃ v : ℕ, X = m*v ∧ v ∣ m ∧ m.minFac ≤ v ∧
      (m.minFac+1)*v^2 ≤ X ∧ (Even m.divisors.card → m.minFac < v) := by
  let D := m.divisors.card
  have hm0 : 0 < m := by omega
  have hs0 : s ≠ 0 := by omega
  have hdiv : m ∣ X := by
    apply (Nat.pow_dvd_pow_iff hs0).mp
    rw [he]
    exact pow_dvd_pow _ hD.le
  obtain ⟨v,hx⟩ := hdiv
  have hvpow : v^s = m^(D-s) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m^s by positivity)
    rw [← mul_pow, ← hx, he, ← pow_add, Nat.add_sub_of_le (show s ≤ D by exact hD.le)]
  have hvgt : 1 < v := by
    by_contra! h
    have hs' := Nat.pow_le_pow_left h s
    rw [hvpow, one_pow] at hs'
    exact (not_le_of_gt (one_lt_pow₀ hm (show D-s ≠ 0 by unfold D; omega))) hs'
  have hvdiv : v ∣ m := by
    apply (Nat.pow_dvd_pow_iff hs0).mp
    rw [hvpow]
    exact pow_dvd_pow _ (by unfold D; omega)
  have hpv := Nat.minFac_le_of_dvd hvgt hvdiv
  obtain ⟨w,hw⟩ := hvdiv
  have hwpow : w^s = m^(2*s-D) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < v^s by positivity)
    rw [← mul_pow, ← hw, hvpow, ← pow_add, show D-s+(2*s-D) = s by unfold D; omega]
  have hwgt : 1 < w := by
    by_contra! h
    have hs' := Nat.pow_le_pow_left h s
    rw [hwpow,one_pow] at hs'
    exact (not_le_of_gt (one_lt_pow₀ hm (show 2*s-D ≠ 0 by unfold D; omega))) hs'
  have hpw : m.minFac < w := by
    have hwdiv : w ∣ m := ⟨v, by rw [mul_comm, ← hw]⟩
    have hpw' := Nat.minFac_le_of_dvd hwgt hwdiv
    by_contra! heq
    have eq : w = m.minFac := by omega
    rw [eq] at hwpow
    obtain ⟨h₁,h₂⟩ := minFac_power_limit hm hD (show 0 < 2*s-D by unfold D; omega) hwpow
    unfold D at h₂
    omega
  refine ⟨v,hx,⟨w,hw⟩,hpv,?_,?_⟩
  · calc
      (m.minFac+1)*v^2 ≤ w*v^2 := Nat.mul_le_mul_right _ hpw
      _ = X := by rw [hx,hw]; ring
  · intro hEven
    by_contra! h
    have hEq : v=m.minFac := by omega
    rw [hEq] at hvpow
    obtain ⟨h₁,_⟩ := minFac_power_limit hm hD (show 0 < D-s by unfold D; omega) hvpow
    -- This case is excluded when s is even.
    obtain ⟨t,ht⟩ := hEven
    obtain ⟨w,hw'⟩ := hseven
    omega

end PrefixEven
end

/-! ## MatchedEven -/
section
open OMA.S_oeis_a220848

namespace PrefixEven

lemma compos_min_square {n : ℕ} (hn : 1 < n) (hcp : ¬ n.Prime) : n.minFac^2 ≤ n := by
  have h0 := (Nat.minFac_prime hn.ne').pos
  have h := Nat.minFac_le_div (n:=n) (by omega) hcp
  rw [sq]
  exact (Nat.le_div_iff_mul_le h0).mp h

lemma precision_via_parity {p v g t u k : ℕ}
    (hp : Odd p) (hv : Odd v) (hg : Odd g) (ht : Even t) (hu : u = (k+2)*t)
    (hc : (p:ℝ)*v^2 < (u-t:ℝ)*(u+2)/2+g+2) :
    (p:ℝ)*v^2 ≤ (u-t:ℝ)*(u+2)/2+g := by
  obtain ⟨j,hj⟩ := ht
  have ht2 : t = 2*j := by omega
  have ht' : Even t := ⟨j,hj⟩
  let L : ℕ := (k+1)*t*((k+2)*j+1)
  have heL : Even L := (ht'.mul_left (k+1)).mul_right _
  have he : (u-t:ℝ)*(u+2)/2 = L := by
    unfold L
    rw [hu,ht2]
    push_cast
    ring
  rw [he] at hc ⊢
  have hc' : p*v^2 < L+g+2 := by exact_mod_cast hc
  have hl : Odd (p*v^2) := hp.mul hv.pow
  have hr : Odd (L+g) := heL.add_odd hg
  rw [Nat.odd_iff] at hl hr
  exact_mod_cast (show p*v^2 ≤ L+g by omega)

lemma matched_even_no_equal {m n X v k : ℕ} (hm : 1 < m) (hn : 1 < n)
    (he : a m = a n) (hcp : ¬ n.Prime) (hs : n.divisors.card = 2*(k+2))
    (hc : 5 ≤ m.divisors.card)
    (hxm : X = m*v) (hvd : v ∣ m) (hpv : m.minFac ≤ v)
    (hx : (m.minFac+1)*v^2 ≤ X) (hvlt : Even m.divisors.card → m.minFac < v)
    (hpM : (∏ d ∈ m.divisors, d) = X^(k+2)) : False := by
  have hp := (Nat.minFac_prime hm.ne').two_le
  have hv : 2 ≤ v := hp.trans hpv
  have hh : 4 ≤ n.divisors.card := by omega
  have hpN := (even_window hn (by omega) hs).1
  have hxlt := translate_pos (k:=k+1) hm hn he hxm hv hpM hpN
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hxlt.le
  subst n
  let u := (k+2)*t
  have htu : t ≤ u := by unfold u; nlinarith
  obtain ⟨hmlo,hmhi⟩ := first_layers hm hc hxm hv hpM
  obtain ⟨hnlo,hnhi⟩ := second_layers hn hh hpN
  rw [he] at hmlo hmhi
  have hhg := compos_min_square hn hcp
  obtain ⟨hb,hb',hfinal⟩ := shift_bounds (k:=k) (x:=X) (v:=v) (p:=m.minFac)
      (g:=(X+t).minFac) (u:=u) (t:=t) (B:=a (X+t))
      (by exact_mod_cast hp) (by exact_mod_cast hpv) (by exact_mod_cast hx)
      (by positivity) (by unfold u; push_cast; rfl) (by positivity) (by exact_mod_cast hhg)
      (by exact_mod_cast hmlo) (by exact_mod_cast hmhi)
      (by exact_mod_cast hnlo) (by exact_mod_cast hnhi)
  have hu0 : u < v := by exact_mod_cast hb
  have hud : (u:ℝ)+1 ≤ v := by exact_mod_cast (show u+1 ≤ v by omega)
  have hud' : (v:ℝ) < u+2 := by linarith only [hb' (by linarith)]
  have hul : v < u+2 := by exact_mod_cast hud'
  have huv : u+1 = v := by omega
  have heur : (u:ℝ)+1 = v := by exact_mod_cast huv
  obtain ⟨hg,hintegral,hlo⟩ := hfinal heur
  have hgg : v^2 < (X+t).minFac := by exact_mod_cast hg
  have hx4 : v^4 ≤ X := by
    have hlow := Nat.pow_le_pow_left (show v^2+1 ≤ (X+t).minFac by omega) 2
    nlinarith only [hlow,hhg,htu,huv,show v ≤ v^2 by nlinarith]
  have hgtwo : 2 < (X+t).minFac := by nlinarith
  have ho : Odd (X+t) := by
    by_contra h
    exact (not_le_of_gt hgtwo) (Nat.minFac_le_of_dvd (by decide : 1 < 2)
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)))
  have hev : Even (X+t).divisors.card := ⟨k+2,by omega⟩
  have hA := (parity_of_value hn hev).mpr ho
  rw [← he] at hA
  obtain ⟨hmo,hmD⟩ := ave_even hm hA
  have hodd : ∀ {a b : ℕ}, Odd b → a ∣ b → Odd a := by
    rintro a b hb ⟨w,hw⟩
    rw [hw,Nat.odd_mul] at hb
    exact hb.1
  have hvodd := hodd hmo hvd
  have hpodd := hodd hmo (Nat.minFac_dvd m)
  have hgodd := hodd ho (Nat.minFac_dvd (X+t))
  have ht : Even t := by
    have hxo : Odd X := hxm.symm ▸ hmo.mul hvodd
    rw [Nat.odd_iff] at ho hxo
    rw [Nat.even_iff]
    omega
  have hgap := precision_via_parity hpodd hvodd hgodd ht (show u=(k+2)*t from rfl)
    (hintegral (by exact_mod_cast hx4))
  have hp3 : 3 ≤ m.minFac := by rw [Nat.odd_iff] at hpodd; omega
  have hsharp := first_layers_sharp hm (by omega) hxm (hvlt hmD) hvd hpM
  rw [he] at hsharp
  exact contradiction_shift (by exact_mod_cast hp3) (by exact_mod_cast hpv) heur
    (by exact_mod_cast hx4) (by positivity) (by exact_mod_cast htu) hgap
    (by exact_mod_cast hsharp) hlo

end PrefixEven
end

/-! ## FactorCosts -/
section
open Finset OMA.S_oeis_a220848

namespace PrefixEven
lemma prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors,card_insert_of_notMem,card_singleton]
  simp [hp.ne_one.symm]

lemma primepower_card {p : ℕ} (hp : p.Prime) (e : ℕ) : (p^e).divisors.card = e+1 := by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]

end PrefixEven
end

/-! ## PrimeShapes -/
section
open Finset OMA.S_oeis_a220848

namespace PrefixEven

/- The coprime splitting and prefix evaluation below generalize the
five-divisor arguments of @tongjingqi in upstream PR 103238. -/
lemma extract_min {n : ℕ} (hn : 1 < n) :
    ∃ e b : ℕ, 0 < e ∧ 0 < b ∧ n=n.minFac^e*b ∧
      n.divisors.card = (e+1)*b.divisors.card ∧ ¬ n.minFac ∣ b := by
  let p := n.minFac
  let e := n.factorization p
  let b := ordCompl[p] n
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  have hb : 0 < b := Nat.ordCompl_pos p (by omega)
  have prod : p^e*b=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcp : p.Coprime b := Nat.coprime_ordCompl hp (by omega : n ≠ 0)
  have h := (hcp.pow_left e).card_divisors_mul
  rw [prod,primepower_card hp] at h
  exact ⟨e,b,he,hb,prod.symm,h,hp.coprime_iff_not_dvd.mp hcp⟩

lemma prime_count {n t : ℕ} (hn : 1 < n) (ht : t.Prime) (hc : n.divisors.card=t) :
    n=n.minFac^(t-1) := by
  obtain ⟨e,b,he,_,h,hc',_⟩ := extract_min hn
  rw [hc] at hc'
  have he' := ht.eq_one_or_self_of_dvd (e+1) ⟨_,hc'⟩
  have het : e+1=t := he'.resolve_left (by omega)
  have hb : b.divisors.card=1 := by
    rw [het] at hc'
    apply Nat.eq_of_mul_eq_mul_left ht.pos
    exact hc'.symm.trans (mul_one t).symm
  rw [(Nat.divisors_card_eq_one_iff b).mp hb,mul_one,show e=t-1 by omega] at h
  exact h

lemma prefix_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p^e) = ∑ i ∈ range (e+1), ∏ k ∈ range (i+1), p^k := by
  unfold a
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp,filter_map, Function.comp_def,prod_map]
  change (∑ i ∈ range (e+1), ∏ k ∈ (range (e+1)).filter (fun k => p^k ≤ p^i), p^k) = _
  simp_rw [Nat.pow_le_pow_iff_right hp.one_lt]
  apply sum_congr rfl
  intro i hi
  have hh : (range (e+1)).filter (· ≤ i) = range (i+1) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    have := mem_range.mp hi
    omega
  rw [hh]

lemma at_prime_square {p : ℕ} (hp : p.Prime) :
    a (p^2) = 1+p+p^3 := by
  rw [prefix_power hp]
  norm_num [sum_range_succ, prod_range_succ]
  ring

lemma composite_six {n : ℕ} (hn : 1 < n) (hc : n.divisors.card=6) :
    ∃ q : ℕ, n.minFac < q ∧ q ∣ n ∧
    (∀ v : ℕ, v ∣ n → n.minFac < v → q ≤ v) ∧
    a n = 1+n.minFac+n.minFac*q+n.minFac*n+n^2+n^3 := by
  let S := n.divisors.erase n
  let z := n/n.minFac
  let T := S.erase z
  have h0 : 0 < n := by omega
  have hnmem := Nat.mem_divisors_self n h0.ne'
  obtain ⟨hzmem,hz,hzmax⟩ := large_proper_divisor hn
  change z ∈ S at hzmem
  change z * n.minFac = n at hz
  have hScard : S.card = n.divisors.card - 1 := card_erase_of_mem hnmem
  have hTcard : T.card = S.card - 1 := card_erase_of_mem hzmem
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let w := T.max' hT
  let q := n / w
  let U := T.erase w
  have hwmem : w ∈ T := T.max'_mem hT
  have hwmax : ∀ d ∈ T, d ≤ w := fun d hd => T.le_max' _ hd
  have hUcard : U.card = T.card - 1 := card_erase_of_mem hwmem
  have hm : w ∈ S := (mem_erase.mp hwmem).2
  have hwm : w ∈ n.divisors := (mem_erase.mp hm).2
  have hw : w*q = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hwm)
  have hwz : w < z := lt_of_le_of_ne (hzmax _ hm) (mem_erase.mp hwmem).1
  have hp := (Nat.minFac_prime hn.ne').two_le
  have hpq : n.minFac < q := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left w h
    have h₂ := Nat.mul_lt_mul_of_pos_right hwz (show 0 < n.minFac by omega)
    omega
  have hq : ∀ v : ℕ, v ∣ n → n.minFac < v → q ≤ v := by
    intro v hv hlt
    let d := n/v
    have hd : d*v = n := Nat.div_mul_cancel hv
    have hdm : d ∈ S := mem_erase.mpr ⟨(Nat.div_lt_self h0 (by omega : 1<v)).ne,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,h0.ne'⟩⟩
    have hdne : d ≠ z := by
      intro he
      have hpos : 0 < z := by omega
      rw [he] at hd
      exact hlt.ne (Nat.eq_of_mul_eq_mul_left hpos (hz.trans hd.symm))
    have hdw := hwmax d (mem_erase.mpr ⟨hdne,hdm⟩)
    have hwp := Nat.pos_of_mem_divisors hwm
    apply Nat.le_of_mul_le_mul_left _ hwp
    rw [hw, ← hd]
    exact Nat.mul_le_mul_right _ hdw
  let B := ∏ d ∈ S, d
  let C := ∏ d ∈ T, d
  let D := ∏ d ∈ U, d
  let E := (∑ d ∈ U, ∏ e ∈ U.filter (· ≤ d), e)
  have hB : n*B = (∏ d ∈ n.divisors, d) := mul_prod_erase _ id hnmem
  have hC : z*C = B := mul_prod_erase _ id hzmem
  have hD : w*D = C := mul_prod_erase _ id hwmem
  have hC' : n*C = n.minFac*B := by
    rw [← hC, ← mul_assoc, mul_comm n.minFac z, hz]
  have hD' : n*D = q*C := by rw [← hD, ← hw]; ring
  have pos : ∀ d ∈ U, 0 < d := fun d h => Nat.pos_of_mem_divisors
      (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h)))
  have hne : U.Nonempty := card_pos.mp (by omega)
  have hone : 1 ∈ T := by
    have hw0 := Nat.pos_of_mem_divisors hwm
    have h1 : 1 ∈ S := mem_erase.mpr ⟨hn.ne,Nat.one_mem_divisors.mpr h0.ne'⟩
    exact mem_erase.mpr ⟨by omega,h1⟩
  have hu : 1 < w := by
    obtain ⟨d,hd⟩ := hne
    have he := pos d hd
    have h1 := (mem_erase.mp hd).1
    have h2 := hwmax d (mem_of_mem_erase hd)
    omega
  have hP : (∏ d ∈ n.divisors, d) = n^3 := (even_window hn (by decide : 2 ≤ 3) hc).1
  have hBn : B=n^2 := Nat.eq_of_mul_eq_mul_left h0 (by rw [hB,hP];ring)
  have hCn : C=n.minFac*n := Nat.eq_of_mul_eq_mul_left h0 (by rw [hC',hBn];ring)
  have hDn : D=n.minFac*q := Nat.eq_of_mul_eq_mul_left h0 (by rw [hD',hCn];ring)
  have h1 : 1 ∈ U := mem_erase.mpr ⟨hu.ne,hone⟩
  let W := U.erase 1
  have hWc : W.card = U.card - 1 := card_erase_of_mem h1
  have hW : W.Nonempty := card_pos.mp (by omega)
  let v := W.max' hW
  have hv : v ∈ W := W.max'_mem hW
  have hv' : v ∈ U := mem_of_mem_erase hv
  have hv1 : 1 < v := lt_of_le_of_ne (pos _ hv') (mem_erase.mp hv).1.symm
  have hvw : v < w := lt_of_le_of_ne (hwmax _ (mem_of_mem_erase hv'))
    (mem_erase.mp hv').1
  have hmin : n.minFac ≤ v := Nat.minFac_le_of_dvd hv1 (Nat.dvd_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv'))))
  have hpU : n.minFac ∈ U := by
    have hzn : z < n := Nat.div_lt_self h0 hp
    have hpm := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n,h0.ne'⟩
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hpm⟩⟩⟩
  have hW1 : n.minFac ∈ W := mem_erase.mpr ⟨by omega,hpU⟩
  have hpair : (W.erase n.minFac).card=1 := by rw [card_erase_of_mem hW1]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hpair
  have hjw : j ∈ W.erase n.minFac := by rw [hj]; simp
  have hj' : j ∈ W := mem_of_mem_erase hjw
  have hjm : j ∈ U := mem_of_mem_erase hj'
  have h1j := (mem_erase.mp hj').1
  have hpj := (mem_erase.mp hjw).1
  have hset : U={1,n.minFac,j} := by
    rw [← hj,insert_erase hW1,insert_erase h1]
  have hjq : j=q := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n.minFac)
    unfold D at hDn
    rw [hset] at hDn
    simpa [Ne.symm h1j,Ne.symm hpj,show 1 ≠ n.minFac by omega] using hDn
  rw [hjq] at hset
  have hE : E=1+n.minFac+n.minFac*q := by
    have h1p : 1 ≠ n.minFac := by omega
    have h1q : 1 ≠ q := by omega
    have hpqn : n.minFac ≠ q := by omega
    have hqU : q ∈ U := by rw [hset]; simp
    have hqmax : ∀ d ∈ U, d ≤ q := by
      rw [hset]
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      omega
    have he' : U.erase q = {1,n.minFac} := by
      rw [hset,erase_insert_of_ne h1q,erase_insert_of_ne hpqn,erase_singleton]
      simp
    have hPmax : ∀ d ∈ ({1,n.minFac} : Finset ℕ), d ≤ n.minFac := by
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      omega
    have hsmall : (∑ d ∈ ({1,n.minFac} : Finset ℕ), ∏ e ∈ ({1,n.minFac} : Finset ℕ).filter (· ≤ d), e) = 1+n.minFac := by
      rw [pop (by simp : n.minFac ∈ ({1,n.minFac} : Finset ℕ)) hPmax,
        erase_insert_of_ne h1p, erase_singleton, prod_insert (by simpa using h1p)]
      simp
    unfold E
    rw [pop hqU hqmax,he',hsmall]
    exact congrArg ((1+n.minFac)+·) hDn
  have hfirst : a n = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) + (∏ d ∈ n.divisors, d) := pop hnmem (fun _ hd => max_div hd)
  have hsecond : (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) = (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) + B := pop hzmem hzmax
  have hthird : (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) = E + C := pop hwmem hwmax
  refine ⟨q,hpq,⟨w,by rw [mul_comm]; exact hw.symm⟩,hq,?_⟩
  rw [hfirst,hsecond,hthird,hP,hBn,hCn,hE]
end PrefixEven
end

/-! ## PowerResidue -/
section
open Finset OMA.S_oeis_a220848

namespace PrefixEven

lemma two_steps {p : ℕ} (hp : p.Prime) (t : ℕ) :
    a (p^(2*(t+1))) = a (p^(2*t)) + p^((2*t+1)*(t+1)) + p^((2*t+3)*(t+1)) := by
  have hprod : ∀ j : ℕ, (∏ k ∈ range (2*j+1), p^k) = p^((2*j+1)*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1)+1=2*j+1+1+1 by omega,prod_range_succ,prod_range_succ,
        ih,← pow_add,← pow_add]
      congr 1
      ring
  rw [prefix_power hp,prefix_power hp,
    show 2*(t+1)+1=2*t+1+1+1 by omega,sum_range_succ,sum_range_succ]
  have h1 : (∏ k ∈ range (2*t+1+1),p^k) = p^((2*t+1)*(t+1)) := by
    rw [prod_range_succ,hprod,← pow_add, mul_add (2*t+1),mul_one]
  rw [prod_range_succ _ (2*t+1+1), h1,← pow_add]
  congr 2
  ring

lemma odd_pow_mod16 {p : ℕ} (ho : p%2=1) (i : ℕ) :
    p^i ≡ (p%16)^(i%4) [MOD 16] := by
  have table : ∀ p : Fin 16, p.val % 2 = 1 → p.val^4 % 16=1 := by decide +kernel
  have h4 : p^4 ≡ 1 [MOD 16] := by
    change p^4%16=1%16
    rw [Nat.pow_mod]
    exact table ⟨p%16, by omega⟩ (by simp; omega)
  have he := (h4.pow (i/4)).mul ((Nat.mod_modEq p 16).symm.pow (i%4))
  rwa [one_pow,one_mul,← pow_mul,← pow_add,Nat.div_add_mod] at he

lemma pair_mod16 {p : ℕ} (ho : p%2=1) (t : ℕ) :
    (p^((2*t+1)*(t+1)) + p^((2*t+3)*(t+1)))%16 =
      (if p%4=1 ∨ t%2=1 then 2 else 14) := by
  have tab : ∀ p : Fin 16, ∀ t : Fin 4, p.val%2=1 →
      (p.val^(((2*t.val+1)*(t.val+1))%4)+p.val^(((2*t.val+3)*(t.val+1))%4))%16 =
      (if p.val%4=1 ∨ t.val%2=1 then 2 else 14) := by decide +kernel
  have ht : t ≡ t%4 [MOD 4] := (Nat.mod_modEq _ _).symm
  have hA (i : ℕ) : ((2*t+i)*(t+1))%4 = ((2*(t%4)+i)*(t%4+1))%4 :=
    ((ht.mul_left 2).add_right i).mul (ht.add_right 1)
  have h := (odd_pow_mod16 ho ((2*t+1)*(t+1))).add (odd_pow_mod16 ho ((2*t+3)*(t+1)))
  unfold Nat.ModEq at h
  rw [h,hA 1,hA 3]
  simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 16), Nat.mod_mod_of_dvd t (by decide : 2 ∣ 4)]
    using tab ⟨p%16,by omega⟩ ⟨t%4,by omega⟩ (by dsimp;omega)

theorem odd_even_power_residue {p : ℕ} (hp : p.Prime) (ho : p%2=1) (t : ℕ) :
    (a (p^(2*t)))%16 = if p%4=1 then (2*t+1)%16 else (if t%2=0 then 1 else 15) := by
  induction t with
  | zero => rw [show 2*0=0 by decide,pow_zero,show a 1=1 by decide +kernel];simp
  | succ t ih =>
    rw [two_steps hp,add_assoc,Nat.add_mod,ih,pair_mod16 ho]
    split_ifs <;> omega

theorem pow_two_residue {e : ℕ} (h : 3 ≤ e) : (a (2^e))%16 = 11 := by
  induction e,h using Nat.le_induction with
  | base => decide +kernel
  | succ e he ih =>
    rw [prefix_power Nat.prime_two] at ih ⊢
    rw [sum_range_succ,Nat.add_mod,ih]
    have hd : 16 ∣ ∏ k ∈ range (e+1+1),(2:ℕ)^k := by
      apply dvd_trans (b:=(2:ℕ)^(e+1))
      · exact pow_dvd_pow 2 (show 4 ≤ e+1 by omega)
      exact dvd_prod_of_mem _ (mem_range.mpr (by omega))
    rw [Nat.mod_eq_zero_of_dvd hd]

end PrefixEven
end

/-! ## ScanFilter -/
section
open Finset OMA.S_oeis_a220848

namespace PrefixEven

theorem value_four {n : ℕ} (hn : 1 < n) (hc : n.divisors.card = 4) :
    a n = n^2+n+n.minFac+1 := by
  obtain ⟨q,B,C,E,hq,_,ha,hB,hC,hL,_,hE⟩ := four_terms hn hc.ge
  have hP := (even_window hn (by decide : 2 ≤ 2) hc).1
  have h0 : 0 < n := by omega
  have hb : B = n := Nat.eq_of_mul_eq_mul_left h0 (by rw [hB,hP,sq])
  have hcc : C = n.minFac := Nat.eq_of_mul_eq_mul_left h0 (by rw [hC,hb,mul_comm])
  have hp := (Nat.minFac_prime hn.ne').two_le
  have he : E ≤ 1 := Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact hE.trans_eq hb) h0
  have hqc : 0 < q*C := Nat.mul_pos (by omega) (by omega)
  have he' : 0 < E := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hqc hL)
  rw [ha,hP,hb,hcc,show E=1 by omega]

end PrefixEven
end

/-! ## SmallMod -/
section
open OMA.S_oeis_a220848

namespace PrefixEven

lemma two_min_even {n : ℕ} (hn : 1 < n) (he : Even n) : n.minFac=2 := by
  have h := Nat.minFac_le_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
  have := (Nat.minFac_prime hn.ne').two_le
  omega

lemma six_four_divisor {n : ℕ} (hn : 64 < n) (hc : n.divisors.card=6)
    (hm : n.minFac=2) (h4 : 4 ∣ n) : n%8=4 := by
  obtain ⟨e,b,he,hb,h,hc',hnd⟩ := extract_min (by omega : 1 < n)
  rw [hm] at h hnd
  rw [hc] at hc'
  have hb' : 1 ≤ b.divisors.card := Finset.card_pos.mpr
    ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
  have hbe : 2 ≤ b.divisors.card := by
    by_contra! h'
    have h1 := (Nat.divisors_card_eq_one_iff b).mp (show b.divisors.card=1 by omega)
    rw [show b.divisors.card=1 by omega,mul_one] at hc'
    rw [h1,show e=5 by omega] at h
    omega
  have h2 : e ≤ 2 := by nlinarith
  have heq : e=2 := by
    by_contra! h'
    rw [show e=1 by omega,pow_one] at h
    rw [h] at h4
    have h' : 2*2 ∣ 2*b := h4
    exact hnd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h')
  rw [heq] at h
  norm_num at h
  omega

lemma six_even_mod {n : ℕ} (hn : 64 < n) (hc : n.divisors.card=6) (he : Even n) :
    a n%4=1 ∨ a n%16=3 := by
  have hn1 : 1 < n := by omega
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hn1 hc
  have hm := two_min_even hn1 he
  rw [hm] at hq hmin ha
  rw [ha]
  rcases Nat.even_or_odd q with hq2 | hq2
  · obtain ⟨w,hw⟩ := even_iff_two_dvd.mp hq2
    have hw' : w ∣ n := (show w ∣ q from ⟨2,by rw [mul_comm];exact hw⟩).trans hqd
    have hq4 : q=4 := by
      by_contra! h'
      have := hmin w hw' (by omega)
      omega
    have hn8 := six_four_divisor hn hc hm (by rwa [hq4] at hqd)
    right
    have hnar : n%16=4 ∨ n%16=12 := by omega
    rw [hq4]
    rcases hnar with h | h <;> rw [Nat.add_mod _ (n^3), Nat.add_mod _ (n^2), Nat.add_mod _ (2*n),
      Nat.mul_mod 2 n 16,Nat.pow_mod n 2 16,Nat.pow_mod n 3 16,h]
  · left
    rw [Nat.odd_iff] at hq2
    rw [Nat.even_iff] at he
    have h₁ : 2*q%4=2 := by omega
    have h₂ : 2*n%4=0 := by omega
    have h₃ : n^2%4=0 := by
      rw [Nat.pow_mod]
      rcases (by omega : n%4=0 ∨ n%4=2) with h | h <;> rw [h]
    have h₄ : n^3%4=0 := by rw [pow_succ,Nat.mul_mod,h₃];simp
    rw [Nat.add_mod _ (n^3),Nat.add_mod _ (n^2),Nat.add_mod _ (2*n),Nat.add_mod _ (2*q),h₁,h₂,h₃,h₄]

lemma four_even_mod {n : ℕ} (hn : 1 < n) (hc : n.divisors.card=4)
    (he : Even n) (hn8 : 8 < n) : a n % 4 = 1 := by
  have hm := two_min_even hn he
  have h4 : ¬ 4 ∣ n := by
    intro h
    obtain ⟨e,b,he,hb,h',hc',hnd⟩ := extract_min hn
    rw [hm] at h' hnd
    rw [hc] at hc'
    have hb' : 1 ≤ b.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
    have hb2 : 2 ≤ b.divisors.card := by
      by_contra! h1
      have hbe : b.divisors.card=1 := by omega
      rw [hbe,mul_one] at hc'
      rw [(Nat.divisors_card_eq_one_iff b).mp hbe,show e=3 by omega] at h'
      omega
    have he' : e=1 := by nlinarith
    rw [he',pow_one] at h'
    rw [h'] at h
    exact hnd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (show 2*2 ∣ 2*b from h))
  rw [Nat.even_iff] at he
  have h2 : n%4=2 := by omega
  rw [value_four hn hc,hm,Nat.add_mod _ 1,Nat.add_mod _ 2,Nat.add_mod _ n,Nat.pow_mod n 2,h2]

lemma not_mod_four_three {n : ℕ} (hn : 64 < n) (h4 : a n%4=3) :
    n.divisors.card ≠ 4 ∧ n.divisors.card ≠ 5 := by
  have hn1 : 1 < n := by omega
  constructor
  · intro hc
    have hne : Even n := Nat.not_odd_iff_even.mp (by
      intro h
      have hA := (parity_of_value hn1 (by rw [hc]; decide)).mpr h
      rw [Nat.even_iff] at hA
      omega)
    have := four_even_mod hn1 hc hne (by omega)
    omega
  · intro hc
    have he := prime_count hn1 (by decide : Nat.Prime 5) hc
    change n=n.minFac^4 at he
    have hp := Nat.minFac_prime hn1.ne'
    rcases hp.eq_two_or_odd with h | h
    · rw [h] at he
      omega
    have ht := odd_even_power_residue hp h 2
    change a (n.minFac^4)%16=_ at ht
    rw [← he] at ht
    split_ifs at ht <;> omega

end PrefixEven
end

/-! ## Seven -/
section
open OMA.S_oeis_a220848
namespace PrefixEven

theorem prime_square_restriction {m n : ℕ} (hm : 1 < m) (hlt : m < n)
    (he : a m = a n) (hs : n.divisors.card=3) :
    m.minFac % 4 ≠ 3 ∧ (n>4 → a m%16=3 ∨ a m%16=15) := by
  have hn : 1 < n := by omega
  have hm0 : 0 < m := by omega
  have hq := Nat.minFac_prime hn.ne'
  have hp := Nat.minFac_prime hm.ne'
  have hq2 : n=n.minFac^2 := prime_count hn (by decide : Nat.Prime 3) hs
  have hnp : ¬m.Prime := by
    intro h
    have hd := strict_drop hm0 hlt he
    rw [prime_card h] at hd
    omega
  have hneq : m.minFac ≠ n.minFac := by
    have h := compos_min_square hm hnp
    intro h'
    rw [h',← hq2] at h
    omega
  have hv : a m=1+n.minFac+n.minFac^3 := by
    rw [he]
    calc
      _ = a (n.minFac^2) := congrArg a hq2
      _ = _ := at_prime_square hq
  have hd := minFac_dvd_pred hm
  rw [hv,show 1+n.minFac+n.minFac^3=1+n.minFac*(n.minFac^2+1) by ring,
    Nat.add_sub_cancel_left] at hd
  have hd' := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hi : IsSquare (-1 : ZMod (n.minFac^2+1)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (show n.minFac^2+1=n.minFac^2+1^2 by ring) (Nat.coprime_one_right _)
  have : Fact (Nat.Prime m.minFac) := ⟨hp⟩
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hd' hi),?_⟩
  intro h4
  have ho := hq.mod_two_eq_one_iff_ne_two.mpr (fun h => by rw [h] at hq2;omega)
  have h := odd_even_power_residue hq ho 1
  change a (n.minFac^2)%16=_ at h
  rw [← hq2,← he] at h
  norm_num at h; split_ifs at h <;> omega

theorem six_or_less_excluded {m n : ℕ} (hm : 64 ≤ m) (hlt : m < n)
    (hs : n.divisors.card ≤ 6)
    (hres : a m%16=7 ∨ a m%16=11 ∨ (a m%16=15 ∧ m.minFac%4=3)) : a m ≠ a n := by
  intro he
  have h3 := (necessary (by omega : 0 < m) hlt he).1
  have ha4 : a n%4=3 := by rw [← he];omega
  obtain ⟨h4,h5⟩ := not_mod_four_three (by omega : 64 < n) ha4
  by_cases hc : n.divisors.card=3
  · obtain ⟨h1,h2⟩ := prime_square_restriction (by omega) hlt he hc
    have h2' := h2 (by omega)
    omega
  have h6 : n.divisors.card=6 := by omega
  have hnot : Even n := Nat.not_odd_iff_even.mp (by
    intro h
    have ha := (parity_of_value (by omega : 1 < n) (by rw [h6]; decide)).mpr h
    rw [Nat.even_iff] at ha
    omega)
  have hs' := six_even_mod (by omega) h6 hnot
  rw [he] at hres
  omega

theorem even_power_small_target {p e n : ℕ} (hp : p.Prime) (he : 6 ≤ e) (hlt : p^e < n)
    (hres : p=2 ∨ e%16=6 ∨ e%16=10 ∨ (p%4=3 ∧ e%4=2))
    (hs : n.divisors.card ≤ 6) : a (p^e) ≠ a n := by
  have hm : 64 ≤ p^e := (show 64 ≤ p^6 from Nat.pow_le_pow_left hp.two_le 6).trans
    (Nat.pow_le_pow_right hp.pos he)
  apply six_or_less_excluded hm hlt hs
  rw [hp.pow_minFac (by omega : e ≠ 0)]
  rcases hp.eq_two_or_odd with h | h
  · rw [h,pow_two_residue (by omega : 3 ≤ e)]
    omega
  · have hne : p ≠ 2 := by omega
    have he2 : e=2*(e/2) := by omega
    have hpow := odd_even_power_residue hp h (e/2)
    rw [← he2] at hpow
    split_ifs at hpow <;> omega

theorem seven_excluded {m n : ℕ} (hlt : m < n) (hD : m.divisors.card=7) : a m ≠ a n := by
  intro he
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hp := Nat.minFac_prime hm.ne'
  have heq : m=m.minFac^6 := prime_count hm (by decide : Nat.Prime 7) hD
  have hs := strict_drop (by omega) hlt he
  exact even_power_small_target (e:=6) hp le_rfl (by rwa [← heq]) (by simp) (by omega)
    ((congrArg a heq).symm.trans he)

end PrefixEven
end

/-! ## SharedSixArithmetic -/
section
namespace PrefixEven

lemma small_cubic_parameters {p b c k : ℕ}
    (hp : 2 ≤ p) (hpb : p < b) (hc : 0 < c)
    (hK : p^3+k=b^2*c^2) (he : k*b^2=2*p*b*c+p^2+c) :
    c < p ∧ ∃ w : ℕ, 0 < w ∧ w < p ∧ b*w=p^2+c ∧
      k*b=2*p*c+w ∧ k ≤ 2*c ∧ c^2 ≤ p ∧ b ∣ 2*k+w := by
  have hb : 3 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have h1 : k < 3*c+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
    have h2 := Nat.pow_le_pow_left hpb.le 2
    have h3 := Nat.mul_le_mul_right (b*c) hpb.le
    have h6 := Nat.mul_lt_mul_of_pos_left (show 1 < b^2 by nlinarith) hc
    linarith only [h6,he,h2,h3]
  have hcp : c < p := by
    by_contra! h
    have h2 : p^3 ≤ b*c^2 := by
      have := Nat.mul_le_mul hpb.le (Nat.pow_le_pow_left h 2)
      linarith
    have h3 : b+6 ≤ b^2 := by nlinarith
    have h4 := Nat.mul_le_mul_right (c^2) h3
    nlinarith only [hc,h1,hK,h2,h4]
  have hd : b ∣ p^2+c := by
    have ht : b ∣ 2*p*b*c := ⟨2*p*c,by ring⟩
    apply (Nat.dvd_add_iff_right ht).mpr
    rw [← add_assoc,← he]
    exact ⟨k*b,by ring⟩
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,mul_zero] at hw
    omega
  have hwp : w < p := by nlinarith [Nat.mul_le_mul_right p (show p+1 ≤ b by omega)]
  have hkb : k*b=2*p*c+w := by
    apply Nat.eq_of_mul_eq_mul_right hb0
    linarith only [he,hw]
  have hk : k ≤ 2*c := by
    by_contra! h
    have h2 := Nat.mul_le_mul_right b (show 2*c+1 ≤ k by omega)
    have h3 := Nat.mul_le_mul_right c hpb.le
    linarith only [hkb,h2,h3,hwp,hpb]
  have hsmall : c^2 ≤ p := by
    by_contra! h
    have h2 := Nat.mul_le_mul_left (b^2) (show p+1 ≤ c^2 by omega)
    have h3 := Nat.mul_le_mul_right p (Nat.pow_le_pow_left hpb.le 2)
    nlinarith only [hK,h2,h3,hcp,hpb,hk,hb]
  have h4 : k+p^3 ≡ 0 [MOD b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [add_comm,hK]
    exact ⟨b*c^2,by ring⟩
  have h5 : p*c+p^3 ≡ 0 [MOD b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨p*w,by linarith only [congrArg (p*·) hw]⟩
  have h6 : k ≡ p*c [MOD b] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl (p^3)) (h4.trans h5.symm)
  have h7 := (h6.mul_left 2).add_right w
  rw [← mul_assoc,← hkb] at h7
  have h8 : b ∣ 2*k+w := Nat.modEq_zero_iff_dvd.mp
    (h7.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
  exact ⟨hcp,w,hw0,hwp,hw.symm,hkb,hk,hsmall,h8⟩

lemma no_shared_square_parameters {p b c : ℕ}
    (hp : p.Prime) (hb : b.Prime) (hpb : p < b) (hc : 0 < c) (hcodd : Odd c)
    (he : c^2*b^4=p^3*b^2+2*p*b*c+p^2+c) : False := by
  have hp2 := hp.two_le
  have hb0 := hb.pos
  have hle : p^3 ≤ b^2*c^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [he,show 0 ≤ 2*p*b*c+p^2+c by positivity]
  obtain ⟨k,hK⟩ := Nat.exists_eq_add_of_le hle
  have hkb : k*b^2=2*p*b*c+p^2+c := by
    linarith only [he,congrArg (·*b^2) hK]
  obtain ⟨hcp,w,hw0,hwp,hw,_,hk,hsmall,hd⟩ := small_cubic_parameters hp2 hpb hc hK.symm hkb
  rcases hp.eq_two_or_odd' with h2 | hpodd
  · have hc1 : c=1 := by omega
    rw [hc1,h2] at hK hw
    norm_num at hK hw
    have hw1 : w=1 := by omega
    rw [hw1,mul_one] at hw
    rw [hw] at hK
    norm_num at hK
    omega
  have hbo : Odd b := hb.eq_two_or_odd'.resolve_left (by omega)
  have hwEven : Even w := by
    have h := (hpodd.pow (n:=2)).add_odd hcodd
    rw [← hw,Nat.even_mul] at h
    exact h.resolve_left (Nat.not_even_iff_odd.mpr hbo)
  have h4 : 4*c ≤ b := by
    by_contra! h
    have hc4 : c ≤ 3 := by nlinarith
    rw [Nat.odd_iff] at hcodd hpodd hbo
    have hcase : c=1 ∨ c=3 := by omega
    rcases hcase with h1 | h3
    · omega
    rw [h3] at hsmall
    have hp9 : p=9 := by omega
    rw [hp9] at hp
    exact (by decide : ¬Nat.Prime 9) hp
  have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*k+w ≠ 0) hd (by omega)
  rw [Nat.even_iff] at hwEven
  rw [Nat.odd_iff] at hbo
  omega

end PrefixEven
end

/-! ## SharedSix -/
section
open OMA.S_oeis_a220848

namespace PrefixEven

lemma six_large_square_equation {p b h : ℕ}
    (hp : p.Prime) (hb : b.Prime) (hh : h.Prime)
    (hpb : p < b) (hbh : b < h)
    (he : 1+p+p*b+p*(p*b^2)+(p*b^2)^2+(p*b^2)^3=(p*h)^2+p*h+p+1) :
    False := by
  have hp2 := hp.two_le
  have hbo := hb.eq_two_or_odd'.resolve_left (by omega)
  have hho := hh.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hbh.le
  let L := p*(h+b)+1
  have heq : d*L=b^4*(p*(1+p*b^2)) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    unfold L
    rw [hd] at he ⊢
    linarith only [he]
  have hnd : ¬ b ∣ d := by
    intro h
    have hb' := dvd_add (dvd_refl b) h
    rw [← hd] at hb'
    exact hbh.ne ((Nat.prime_dvd_prime_iff_eq hb hh).mp hb')
  have hdiv : b^4 ∣ L := ((hb.coprime_iff_not_dvd.mpr hnd).pow_left 4).dvd_of_dvd_mul_left
    ⟨_,heq⟩
  obtain ⟨c,hc⟩ := hdiv
  have hcodd : Odd c := by
    have hl : Odd L := (hho.add_odd hbo).mul_left p |>.add_odd odd_one
    rw [hc,Nat.odd_mul] at hl
    exact hl.2
  have hcpos : 0 < c := by rw [Nat.odd_iff] at hcodd;omega
  have hcd : c*d=p*(1+p*b^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b^4 by have := hb.pos;positivity)
    rw [← heq,hc]
    ring
  apply no_shared_square_parameters hp hb hpb hcpos hcodd
  unfold L at hc
  rw [hd] at hc
  linarith only [congrArg (c*·) hc,congrArg (p*·) hcd]

theorem four_above_cube {n p : ℕ} (hc : n.divisors.card=4) (hpn : n.minFac=p)
    (hn : p^3 < n) : ∃ h : ℕ, h.Prime ∧ n=p*h := by
  have hn1 : 1 < n := by have := Nat.card_divisors_le_self n;omega
  obtain ⟨e,b,he,hb,heq,hcard,_⟩ := extract_min hn1
  rw [hc] at hcard
  rw [hpn] at heq
  have hb2 : 2 ≤ b.divisors.card := by
    have hb1 : 1 ≤ b.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
    by_contra! h1
    have hone : b.divisors.card=1 := by omega
    rw [hone,mul_one] at hcard
    rw [(Nat.divisors_card_eq_one_iff b).mp hone,show e=3 by omega,mul_one] at heq
    omega
  have he1 : e=1 := by nlinarith
  rw [he1,pow_one] at heq
  rw [he1] at hcard
  have hb' : 1 < b := by have := Nat.card_divisors_le_self b;omega
  have hbp := prime_count hb' (by decide : Nat.Prime 2) (by omega)
  norm_num at hbp
  exact ⟨b,hbp.symm ▸ Nat.minFac_prime hb'.ne',heq⟩

lemma third_of_large_square {m p b : ℕ} (hm : m=p*b^2) (hp : p.Prime)
    (hb : b.Prime) (hpb : p < b) (hpm : m.minFac=p)
    (hD : m.divisors.card=6) :
    a m = 1+p+p*b+p*m+m^2+m^3 := by
  have hm1 : 1 < m := by have := Nat.card_divisors_le_self m;omega
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hm1 hD
  rw [hpm] at hq hmin ha
  have hbd : b ∣ m := ⟨p*b,by rw [hm];ring⟩
  have hle := hmin b hbd hpb
  have heq : q=b := by
    by_contra! h
    have hn : ¬ b ∣ q := fun h' => h (le_antisymm hle (Nat.le_of_dvd (by omega) h'))
    rw [hm] at hqd
    have hd := ((hb.coprime_iff_not_dvd.mpr hn).symm.pow_right 2).dvd_of_dvd_mul_right hqd
    exact (not_le_of_gt hq) (Nat.le_of_dvd hp.pos hd)
  rw [heq] at ha
  exact ha

theorem six_four_large_square {m n p b : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hp : p.Prime) (hb : b.Prime) (hpb : p < b) (hm : m=p*b^2)
    (hpm : m.minFac=p) (hpn : n.minFac=p) : a m ≠ a n := by
  intro he
  have hm1 : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hcube : p^3 < n := by
    have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpb (by decide : 2 ≠ 0)) hp.pos
    rw [hm] at hlt; linarith only [this,hlt]
  obtain ⟨h,hh,hn⟩ := four_above_cube hs hpn hcube
  have hbh : b < h := by
    rw [hm,hn] at hlt
    have := Nat.lt_of_mul_lt_mul_left hlt
    nlinarith
  rw [third_of_large_square hm hp hb hpb hpm hD,value_four (by omega) hs,hpn,hm,hn] at he
  exact six_large_square_equation hp hb hh hpb hbh he

end PrefixEven
end

/-! ## SixCases -/
section
open OMA.S_oeis_a220848
namespace PrefixEven

lemma six_shapes {m p : ℕ} (hD : m.divisors.card=6) (hp : m.minFac=p) :
    m=p^5 ∨ ∃ b : ℕ, b.Prime ∧ p < b ∧ (m=p*b^2 ∨ m=p^2*b) := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  obtain ⟨e,y,he,hy,heq,hd,hnd⟩ := extract_min hm
  rw [hD] at hd
  rw [hp] at heq hnd
  by_cases h1 : y=1
  · rw [h1,show (1:ℕ).divisors.card=1 by simp,mul_one] at hd
    left
    rw [h1,mul_one,show e=5 by omega] at heq
    exact heq
  have h2 : 2 ≤ y.divisors.card := by
    have hne := mt (Nat.divisors_card_eq_one_iff y).mp h1
    have h0 : 1 ≤ y.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hy.ne'⟩
    omega
  have he' : e ≤ 2 := by nlinarith
  have hy' : 1 < y := by omega
  have hb := Nat.minFac_prime hy'.ne'
  have hby := Nat.minFac_dvd y
  have hbd := hby.trans (show y ∣ m from ⟨_,by rw [mul_comm];exact heq⟩)
  have hpb : p < y.minFac := by
    rw [← hp] at hnd ⊢
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hb.one_lt hbd)
      (fun hee => hnd (by rw [hee];exact hby))
  refine Or.inr ⟨y.minFac,hb,hpb,?_⟩
  rcases (show e=1 ∨ e=2 by omega) with h | h
  · rw [h] at hd heq
    have hy2 : y=y.minFac^2 := prime_count hy' (by decide : Nat.Prime 3) (by omega)
    left
    rw [pow_one] at heq
    exact heq.trans (congrArg (p*·) hy2)
  · rw [h] at hd heq
    have hy1 := prime_count hy' (by decide : Nat.Prime 2) (by omega)
    norm_num at hy1
    exact Or.inr (heq.trans (congrArg (p^2*·) hy1))

lemma six_beyond_cube {m p : ℕ} (hD : m.divisors.card=6) (hp : m.minFac=p) :
    p^3 < m := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hp' : p.Prime := hp ▸ Nat.minFac_prime hm.ne'
  rcases six_shapes hD hp with he | ⟨b,_,hb,he | he⟩
  · rw [he]; exact Nat.pow_lt_pow_right hp'.one_lt (by decide)
  · rw [he,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb (by decide)) hp'.pos
  · rw [he,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hb (pow_pos hp'.pos _)

lemma no_p_square_third {m n p q : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hpm : m.minFac=p) (hpn : n.minFac=p) (hq : p ∣ q)
    (ha : a m = 1+p+p*q+p*m+m^2+m^3) : a m ≠ a n := by
  intro he
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hp : p.Prime := hpm ▸ Nat.minFac_prime hm.ne'
  have hm3 := six_beyond_cube hD hpm
  obtain ⟨h,hh,hn⟩ := four_above_cube hs hpn (hm3.trans hlt)
  obtain ⟨x,hx⟩ := hq
  have hpd : p ∣ m := hpm ▸ Nat.minFac_dvd m
  obtain ⟨y,hy⟩ := hpd
  rw [ha,value_four (by omega) hs,hpn,hn,hx,hy] at he
  have he' : p*(x+y+y^2+p*y^3)=h*(p*h+1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linarith only [he]
  have hd : p ∣ h*(p*h+1) := ⟨_,he'.symm⟩
  rcases hp.dvd_mul.mp hd with h1 | h2
  · have hph := (Nat.prime_dvd_prime_iff_eq hp hh).mp h1
    rw [hph] at hn hm3
    have hle := Nat.pow_le_pow_right hh.pos (show 2 ≤ 3 by decide)
    rw [sq] at hle
    omega
  have h1 := (Nat.dvd_add_iff_right (dvd_mul_right p h)).mpr h2
  exact hp.not_dvd_one h1

theorem shared_six_reduction {m n : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hsame : n.minFac=m.minFac) (he : a m=a n) :
    ∃ b : ℕ, b.Prime ∧ m.minFac < b ∧ b < m.minFac^2 ∧ m=m.minFac^2*b := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hm hD
  have hnd : ¬ p ∣ q := fun hd => no_p_square_third hlt hD hs rfl hsame hd ha he
  rcases six_shapes hD (rfl : m.minFac=p) with h5 | ⟨b,hb,hpb,h | h⟩
  · have hq' : 1 < q := hp.one_lt.trans hq
    have ht := Nat.minFac_prime hq'.ne'
    have hd := (Nat.minFac_dvd q).trans hqd
    rw [h5] at hd
    have heq := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow hd)
    exact (hnd (heq ▸ Nat.minFac_dvd q)).elim
  · exact (six_four_large_square hlt hD hs hp hb hpb h rfl hsame he).elim
  have hps := hmin (p^2) ⟨b,h⟩ (show p < p^2 by have := hp.two_le; nlinarith)
  have hqc := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
  have hqb := hqc.dvd_of_dvd_mul_left (show q ∣ p^2*b by rw [← h];exact hqd)
  have hbq := (hb.dvd_iff_eq (hp.one_lt.trans hq).ne').mp hqb
  have hne : q ≠ p^2 := by intro eq; exact hnd (by rw [eq]; exact dvd_pow_self p (by decide))
  exact ⟨b,hb,hpb,hbq.symm ▸ lt_of_le_of_ne hps hne,h⟩

end PrefixEven
end

/-! ## Double -/
section
open Finset OMA.S_oeis_a220848
namespace PrefixEven

lemma larger_than_squared_index {m n k : ℕ} (hm : 1 < m) (hn : 1 < n)
    (he : a m = a n) (heP : (∏ d ∈ n.divisors, d) = n^(k+1))
    (hlo : (m^2+m+m.minFac)*(m^2)^k ≤ a m) : m^2 < n := by
  by_contra! hb
  have h := (interval hn).2
  rw [heP,pow_succ] at h
  have hc : a n < n^k * (n+2) := by
    rw [show n^k*n*(n+2) = n^k*(n+2)*n by ring] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hi := Nat.mul_le_mul (Nat.pow_le_pow_left hb k)
      (show n+2 ≤ m^2 + m + m.minFac by omega)
  rw [mul_comm ((m^2) ^ k)] at hi
  omega

lemma upper_near_square {m n k : ℕ} (hm : 1 < m) (h : m^2 < n) (hnp : ¬ n.Prime)
    (hP : (∏ d ∈ n.divisors, d) = n^(k+1)) :
    a n * m < ((n+1)*m + 2)*n^k := by
  have hn : 1 < n := by nlinarith
  obtain ⟨_,R,he,_,hr⟩ := tail_bound hn hnp
  have hdiv : (∏ d ∈ n.divisors, d) / n = n^k := by rw [hP, pow_succ, Nat.mul_div_cancel _ (by omega : 0<n)]
  rw [hdiv] at he hr
  have hr' : R*m < 2*n^k := by
    by_contra! hu
    have ht := Nat.pow_le_pow_left hu 2
    rw [mul_pow, mul_pow] at ht
    have hlt := Nat.mul_le_mul_left (R^2) h.le
    norm_num at ht
    omega
  rw [he, hP, pow_succ]
  linarith only [hr']

theorem twice_even_excluded {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (hs : Even n.divisors.card) (hd : m.divisors.card = 2*n.divisors.card) :
    a m ≠ a n := by
  intro he
  have hm' : 1 < m := by
    by_contra! hh
    exact index_one n (by omega) (by rwa [show m = 1 by omega] at he)
  have hn : 1 < n := by omega
  have hs3 := (necessary hm hlt he).1
  obtain ⟨r,hr⟩ := hs
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have h8 : 8 ≤ m.divisors.card := by omega
  have hsmall := count_forces_small_minFac hm' h8
  have hp := (Nat.minFac_prime hm'.ne').two_le
  have heP := (even_window hn (show 2 ≤ k+1 by omega) (by omega)).1
  have heM : (∏ d ∈ m.divisors, d) = (m^2)^k * m^2 := by
    rw [← pow_succ, ← pow_mul]
    exact (even_window hm' (by omega) (by omega)).1
  obtain ⟨lo₁,hi₁⟩ := scaled_third hm' (by omega) (by positivity) heM
  have hlarge := larger_than_squared_index hm' hn he heP lo₁
  have hi₂ := upper_near_square hm' hlarge (prime_excluded hm hlt he) heP
  have lo₂ : (n+1) * n^k ≤ a n := by
    have hl := (interval hn).1
    rw [heP, pow_succ, Nat.mul_div_cancel _ (by omega : 0<n)] at hl
    linarith only [hl]
  have hpar : Even (n-m^2) := by
    have hnEven : Even n.divisors.card := ⟨r,hr⟩
    have hmEven : Even m.divisors.card := ⟨n.divisors.card,by omega⟩
    have hiff : Odd m ↔ Odd n := by
      rw [← parity_of_value hm' hmEven, ← parity_of_value hn hnEven, he]
    rcases Nat.even_or_odd m with hm2 | hm2
    · have hn2 := Nat.not_odd_iff_even.mp (fun h => Nat.not_odd_iff_even.mpr hm2 (hiff.mpr h))
      have hsq : Even (m^2) := hm2.pow_of_ne_zero (by decide)
      rw [Nat.even_iff] at hn2 hsq ⊢
      omega
    · have hn2 := hiff.mp hm2
      have hsq : Odd (m^2) := hm2.pow
      rw [Nat.odd_iff] at hn2 hsq
      rw [Nat.even_iff]
      omega
  have hev := hpar.mul_left (k+1)
  have hev' := parity_index_minFac hm'
  have hcases : (k+1)*(n-m^2) ≤ m + m.minFac - 2 ∨
      m + m.minFac ≤ (k+1)*(n-m^2) := by
    obtain ⟨_,ha⟩ := hev
    obtain ⟨_,hb⟩ := hev'
    omega
  let t := n-m^2
  have ht : m^2+t=n := by unfold t; omega
  rw [he] at lo₁ hi₁
  apply incompatible_windows (m := (m:ℝ)) (p := (m.minFac:ℝ)) (t := (t:ℝ))
    (A := (a n:ℝ)) (r := ((k+1:ℕ):ℝ)) (by exact_mod_cast hp)
    (by exact_mod_cast hsmall) (by positivity) k (by push_cast; rfl)
  · rcases hcases with h | h
    · left
      have hc : ((k+1:ℕ):ℝ) * t + 2 ≤ (m:ℝ)+m.minFac := by
        exact_mod_cast (show (k+1)*t+2 ≤ m+m.minFac by unfold t; omega)
      linarith
    · right
      exact_mod_cast h
  · exact_mod_cast lo₁
  · exact_mod_cast hi₁
  · exact_mod_cast (show (m^2+t+1)*(m^2+t)^k ≤ a n by rwa [ht])
  · exact_mod_cast (show a n*m < ((m^2+t+1)*m+2)*(m^2+t)^k by rwa [ht])

theorem twice_excluded {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (hd : m.divisors.card = 2*n.divisors.card) : a m ≠ a n := by
  rcases Nat.even_or_odd n.divisors.card with h | h
  · exact twice_even_excluded hm hlt h hd
  · exact twice_odd_excluded hm hlt h hd

end PrefixEven
end

/-! ## MatchedPowers -/
section
open Finset OMA.S_oeis_a220848

namespace PrefixEven

lemma extract_odd {X A s : ℕ} (hX : 0 < X) (ho : Odd s) (he : A^2=X^s) :
    ∃ y : ℕ, X = y^2 ∧ A = y^s := by
  obtain ⟨b,rfl⟩ := ho
  rw [pow_succ X (2*b), mul_comm 2 b, pow_mul] at he
  have hdiv : X^b ∣ A := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := hdiv
  rw [hy, mul_pow] at he
  have hxy : X = y^2 := (Nat.eq_of_mul_eq_mul_left (by positivity) he).symm
  exact ⟨y,hxy, by rw [hy, hxy, ← pow_mul, pow_succ]⟩

theorem matched_powers_excluded {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (hD : m.divisors.card ≤ 2*n.divisors.card)
    (hmatch : ∃ X : ℕ, m^m.divisors.card = X^n.divisors.card) : a m ≠ a n := by
  intro he
  have hn : 1 < n := by omega
  have hm' : 1 < m := by
    by_contra! h
    exact index_one n hn (by rwa [show m = 1 by omega] at he)
  have hs := (necessary hm hlt he).1
  have hd := strict_drop hm hlt he
  obtain ⟨X,hX⟩ := hmatch
  rcases hD.eq_or_lt with h2 | h2
  · exact twice_excluded hm hlt h2 he
  have hP : (∏ d ∈ m.divisors, d)^2=X^n.divisors.card := (prod_sq m).trans hX
  rcases Nat.even_or_odd n.divisors.card with hseven | hsodd
  · obtain ⟨v,hxm,hvd,hpv,hxx,hvlt⟩ := power_base_factors hm' hs hseven hd h2 hX.symm
    obtain ⟨r,hr⟩ := hseven
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
    have hh : n.divisors.card=2*(k+2) := by omega
    rw [hh,mul_comm 2 _,pow_mul] at hP
    have hp : (∏ d ∈ m.divisors, d) = X^(k+2) := Nat.mul_self_inj.mp (by simpa only [sq] using hP)
    exact matched_even_no_equal hm' hn he (prime_excluded hm hlt he) hh
      (by omega) hxm hvd hpv hxx hvlt hp
  · have hdiv : m ∣ X := by
      apply (Nat.pow_dvd_pow_iff (show n.divisors.card ≠ 0 by omega)).mp
      rw [← hX]
      exact pow_dvd_pow _ hd.le
    have hx0 : 0 < X := by
      by_contra! h
      rw [show X=0 by omega, zero_pow (by omega : n.divisors.card ≠ 0)] at hX
      exact (show 0 < m^m.divisors.card by positivity).ne' hX
    obtain ⟨y,hy,hpm⟩ := extract_odd hx0 hsodd hP
    have hle : y ≤ m := by
      by_contra! hb
      have h₁ := Nat.pow_le_pow_right hm h2.le
      rw [hX,hy,pow_mul] at h₁
      exact (not_le_of_gt (Nat.pow_lt_pow_left (Nat.pow_lt_pow_left hb
        (by decide : 2 ≠ 0)) (show n.divisors.card ≠ 0 by omega))) h₁
    obtain ⟨z,hz,_,hz1,hz2⟩ := odd_window hn hs hsodd rfl
    obtain ⟨hy1,hy2⟩ := root_window hm' hle (by omega) hpm
    rw [he] at hy1 hy2
    have hzy := unique_root hz1 hz2 hy1 hy2
    rw [hz,hzy,← hy] at hd
    exact (not_le_of_gt hd) (card_le_card (Nat.divisors_subset_of_dvd hx0.ne' hdiv))

end PrefixEven
end

/-! ## LowCounts -/
section
open OMA.S_oeis_a220848

namespace PrefixEven

lemma low_twelve {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n)
    (hsmall : m ≤ 12) : False := by
  have hs := (necessary hm hlt he).1
  have ha : a m ≤ 1905 := by
    have h : ∀ j : Fin 13, a j.val ≤ 1905 := by decide +kernel
    exact h ⟨m,by omega⟩
  have hn1 : 1 < n := by omega
  have hsmalln : n ≤ 153 := by
    have h1 := (necessary hm hlt he).2.1
    have h2 := Nat.pow_le_pow_right (show 0 < n by omega) hs
    by_contra! h'
    have h3 := Nat.pow_le_pow_left (show 154 ≤ n by omega) 3
    have h4 := Nat.pow_le_pow_left ha 2
    omega
  have hlookup : ∀ j : Fin 154, j.val≠0 → a j.val ≤ 1905 →
      ∀ i : Fin 13, 0 < i.val → i.val < j.val → a i.val ≠ a j.val := by decide +kernel
  rw [he] at ha
  exact hlookup ⟨n,by omega⟩ (by dsimp;omega) ha ⟨m,by omega⟩ hm hlt he

theorem even_six_four_excluded {m n : ℕ} (hlt : m < n)
    (hm6 : m.divisors.card=6) (hn4 : n.divisors.card=4)
    (hev : Even m) : a m ≠ a n := by
  intro he
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hn : 1 < n := by omega
  have hne : Even n := Nat.not_odd_iff_even.mp (by
    intro h
    have ha := (parity_of_value hn (by rw [hn4];decide)).mpr h
    rw [← he,parity_of_value hm (by rw [hm6];decide)] at ha
    exact (Nat.not_odd_iff_even.mpr hev) ha)
  have hp := two_min_even hm hev
  obtain ⟨b,_,h1,h2,h3⟩ := shared_six_reduction hlt hm6 hn4
    ((two_min_even hn hne).trans hp.symm) he
  rw [hp] at h1 h2 h3
  have hm12 : m=12 := by rw [h3,show b=3 by omega]; decide
  exact low_twelve (by omega) hlt he hm12.le

end PrefixEven
end

/-! ## SixCommon -/
section
open OMA.S_oeis_a220848
namespace PrefixEven

lemma common_residues {m n p b q : ℕ} (_hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (_hpm : m.minFac=p) (_hpb : p < b) (_hb : b.Prime) (hbm : b ∣ m)
    (hbn : b ∣ n) (hval : a m = 1+p+p*q+p*m+m^2+m^3) (he : a m=a n) :
    p+p*q ≡ n.minFac [MOD b] := by
  have hn : 1 < n := by have := Nat.card_divisors_le_self n;omega
  rw [hval, value_four hn hs] at he
  have h1 := Nat.modEq_zero_iff_dvd.mpr hbm
  have h2 := Nat.modEq_zero_iff_dvd.mpr hbn
  have hl := ((((Nat.ModEq.refl (1+p+p*q) (n:=b)).add (h1.mul_left p)).add (h1.pow 2)).add
    (h1.pow 3))
  have hr := (((h2.pow 2).add h2).add_right n.minFac).add_right 1
  rw [he] at hl
  have hc := hl.symm.trans hr
  norm_num at hc
  rw [show n.minFac+1=1+n.minFac by omega,add_assoc] at hc
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) hc

lemma common_first {m n : ℕ} (hm : 1 < m) (hs : n.divisors.card=4)
    (h : m.minFac ∣ n) (he : a m=a n) : n.minFac=m.minFac := by
  have hn : 1 < n := by have := Nat.card_divisors_le_self n;omega
  have hd := minFac_dvd_pred hm
  rw [he,value_four hn hs,Nat.add_sub_cancel] at hd
  have h2 := (Nat.dvd_add_iff_right (dvd_add (h.trans (dvd_pow_self n (by decide : 2 ≠ 0))) h)).mpr hd
  exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hm.ne') (Nat.minFac_prime hn.ne')).mp h2 |>.symm

lemma common_third {m n p b : ℕ} (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hpm : m.minFac=p) (hpb : p < b) (hb : b.Prime) (hbm : b ∣ m)
    (hbn : b ∣ n) (hval : a m = 1+p+p*b+p*m+m^2+m^3) (he : a m=a n) :
    n.minFac=p := by
  have h := common_residues hD hs hpm hpb hb hbm hbn hval he
  have hp := (Nat.minFac_prime (by have := Nat.card_divisors_le_self m;omega : m ≠ 1)).two_le
  have hn := Nat.minFac_le_of_dvd hb.one_lt hbn
  have h1 := (Nat.ModEq.refl p (n:=b)).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b p))
  have h2 := h1.symm.trans h
  unfold Nat.ModEq at h2
  rw [add_zero,Nat.mod_eq_of_lt hpb] at h2
  rcases hn.eq_or_lt with h' | h'
  · rw [h',Nat.mod_self] at h2;omega
  rw [Nat.mod_eq_of_lt h'] at h2;omega

lemma four_divisor_complement {n b : ℕ} (hn : 1 < n) (hs : n.divisors.card=4)
    (hb : b.Prime) (hd : b ∣ n) (hne : n.minFac ≠ b) :
    n=n.minFac*b := by
  have hl := Nat.minFac_le_of_dvd hb.one_lt hd
  have hl' := lt_of_le_of_ne hl hne
  have hb' := hb.one_lt
  have hnp := (Nat.minFac_prime hn.ne').one_lt
  have hpr : ¬n.Prime := fun h => by rw [prime_card h] at hs;omega
  have hbN : b < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (by rintro rfl;contradiction)
  let S : Finset ℕ := {1,n.minFac,b,n}
  have hset : n.divisors=S := by
    symm
    have hsub : S ⊆ n.divisors := by
      intro d ha
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n,by omega⟩
      · exact Nat.mem_divisors.mpr ⟨hd,by omega⟩
      · exact Nat.mem_divisors_self _ (by omega)
    apply Finset.eq_of_subset_of_card_le hsub
    have h1 : (1 : ℕ) ∉ ({n.minFac,b,n} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton];omega
    have h2 : n.minFac ∉ ({b,n} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton];omega
    have h3 : b ∉ ({n} : Finset ℕ) := by simp [hbN.ne]
    rw [hs,show S={1,n.minFac,b,n} from rfl, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2,Finset.card_insert_of_notMem h3,Finset.card_singleton]
  have hcc := (Nat.coprime_primes (Nat.minFac_prime hn.ne') hb).mpr hne
  have hdiv := hcc.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd n) hd
  have hmem := Nat.mem_divisors.mpr ⟨hdiv,(by omega : n ≠ 0)⟩
  rw [hset] at hmem
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hmem
  have : b < n.minFac*b := by nlinarith
  omega

lemma no_remote_common {m n p b : ℕ} (_hlt : m < n) (hD : m.divisors.card=6)
    (hs : n.divisors.card=4) (hp : p.Prime) (hb : b.Prime) (hpb : p < b)
    (hm : m=p^2*b) (hpm : m.minFac=p) (hbn : b ∣ n)
    (hval : a m = 1+p+p*p^2+p*m+m^2+m^3) (he : a m=a n)
    (hp3 : 3 ≤ p) (hb2 : p^2 < b) : False := by
  have hbm : b ∣ m := ⟨p^2,by rw [hm,mul_comm]⟩
  have hh := common_residues hD hs hpm hpb hb hbm hbn hval he
  have hn : 1 < n := by have := Nat.card_divisors_le_self n;omega
  have hbn' : n.minFac ≠ b := by
    intro hnb
    rw [hnb] at hh
    have hbd : b ∣ p+p*p^2 := Nat.modEq_zero_iff_dvd.mp
      (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl b)))
    rw [show p+p*p^2=p*(p^2+1) by ring] at hbd
    have h1 := (hb.dvd_mul.mp hbd).resolve_left
      (fun h => hpb.ne ((Nat.prime_dvd_prime_iff_eq hb hp).mp h).symm)
    have heq : b = p^2+1 := by have := Nat.le_of_dvd (by positivity) h1; omega
    have ho := hp.eq_two_or_odd'.resolve_left (by omega)
    have hbo := hb.eq_two_or_odd'.resolve_left (by omega)
    have hbe : Even b := by rw [heq];exact (ho.pow).add_odd odd_one
    exact Nat.not_odd_iff_even.mpr hbe hbo
  have hm1 : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hn' := four_divisor_complement hn hs hb hbn hbn'
  have hg : p+p*p^2 < n.minFac := by
    by_contra! h
    have h1 := (interval hm1).1
    have h2 := (even_window hm1 (by decide : 2 ≤ 3) hD).1
    have h3 : m^3 ≤ a n := by rw [h2,he] at h1;omega
    have hn4 := (even_window hn (by decide : 2 ≤ 2) hs).2.2
    have h4 : n+1 ≤ (p^3+p+1)*b := by
      have h5 := Nat.mul_le_mul_right b h
      linarith only [h5,hn',hb.one_lt]
    have h5 : p^3+p+1 ≤ p^4 := by
      have h6 := Nat.mul_le_mul_left (p^3) hp3
      have h7 := Nat.pow_le_pow_right hp.pos (show 1 ≤ 3 by decide)
      rw [pow_one] at h7
      linarith
    have h6 := Nat.pow_le_pow_left (h4.trans (Nat.mul_le_mul_right b h5)) 2
    have h7 := Nat.mul_le_mul_left (p^6*b^2) hb2.le
    rw [hm] at h3
    linarith only [h3,hn4,h6,h7]
  have hg' := lt_of_le_of_ne (Nat.minFac_le_of_dvd hb.one_lt hbn) hbn'
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt (hg.trans hg'),Nat.mod_eq_of_lt hg'] at hh
  exact hg.ne hh
end PrefixEven
end

/-! ## SixReduction -/
section
open OMA.S_oeis_a220848
namespace PrefixEven

lemma third_of_small_square {m p b q : ℕ} (hm : m=p^2*b)
    (hp : p.Prime) (hb : b.Prime) (hpb : p < b)
    (hq : p < q) (hd : q ∣ m) (hmin : ∀ v : ℕ, v ∣ m → p < v → q ≤ v) :
    q=b ∨ (q=p^2 ∧ p^2 < b) := by
  have hbd : b ∣ m := ⟨p^2,by rw [hm,mul_comm]⟩
  have h1 := hmin _ hbd hpb
  have hp2 := hp.two_le
  have h2 := hmin (p^2) ⟨b,hm⟩ (by nlinarith)
  rcases h1.eq_or_lt with h | h
  · exact Or.inl h
  have hnd : ¬b ∣ q := fun h' => (not_le_of_gt h) (Nat.le_of_dvd (by omega) h')
  rw [hm] at hd
  have hq2 := (hb.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_right hd
  obtain ⟨e,he,heq⟩ := (Nat.dvd_prime_pow hp).mp hq2
  have h2' : e=2 := by
    by_contra! h'
    have h3 := Nat.pow_le_pow_right hp.pos (show e ≤ 1 by omega)
    rw [pow_one,← heq] at h3
    omega
  rw [h2'] at heq
  exact Or.inr ⟨heq,heq ▸ h⟩

lemma common_six_four {m n : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (he : a m=a n) (hcop : ¬m.Coprime n) :
    n.minFac=m.minFac := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  obtain ⟨u,hu,hu1,hu2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    by_contra! h
    have hd : 2 ∣ m := by rw [← show p=2 by omega];exact Nat.minFac_dvd m
    exact even_six_four_excluded hlt hD hs (even_iff_two_dvd.mpr hd) he
  by_cases hup : u=p
  · exact common_first hm hs (show p ∣ n by rwa [← hup]) he
  rcases six_shapes hD (rfl : m.minFac=p) with h5 | ⟨b,hb,hpb,h | h⟩
  · rw [h5] at hu1
    exact (hup ((Nat.prime_dvd_prime_iff_eq hu hp).mp (hu.dvd_of_dvd_pow hu1))).elim
  · rw [h] at hu1
    have hub := (Nat.prime_dvd_prime_iff_eq hu hb).mp (hu.dvd_of_dvd_pow
      ((hu.dvd_mul.mp hu1).resolve_left (fun hh => hup ((Nat.prime_dvd_prime_iff_eq hu hp).mp hh))))
    exact common_third hD hs rfl hpb hb ⟨p*b,by rw [h];ring⟩ (hub ▸ hu2)
      (third_of_large_square h hp hb hpb rfl hD) he
  rw [h] at hu1
  have hub := (Nat.prime_dvd_prime_iff_eq hu hb).mp
    ((hu.dvd_mul.mp hu1).resolve_left (fun hh => hup ((Nat.prime_dvd_prime_iff_eq hu hp).mp
      (hu.dvd_of_dvd_pow hh))))
  have hbn : b ∣ n := hub ▸ hu2
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hm hD
  rcases third_of_small_square h hp hb hpb hq hqd hmin with hq' | ⟨hq',h2⟩
  · rw [hq'] at ha
    exact common_third hD hs rfl hpb hb ⟨p^2,by rw [h,mul_comm]⟩ hbn ha he
  rw [hq'] at ha
  exact (no_remote_common hlt hD hs hp hb hpb h rfl hbn ha he hp3 h2).elim

end PrefixEven
end

open PrefixEven
namespace OMA.R_oeis_a220848_R1_H1_R1_H2_R1
open OMA.S_oeis_a220848

/-- The common-prime case reduces to one explicit equation in three primes. -/
def H1 : Prop := ∀ p b h : ℕ, p.Prime → b.Prime → h.Prime →
    Odd p → p < b → b < p^2 → p*b < h →
    h*(1+p*h) ≠ b*(1+p^2+p^3*b+p^5*b^2)

/-- The coprime 6 vs 4 case, with q the third divisor of m. -/
def H2 : Prop := ∀ m n q : ℕ, 24 < m → m < n → Odd m → Odd n → m.Coprime n →
    m.divisors.card=6 → n.divisors.card=4 → m^6 < n^4 → n^4 < (m+1)^6 →
    m.minFac < q → q ∣ m → (∀ v : ℕ, v ∣ m → m.minFac < v → q ≤ v) →
    1 + m.minFac + m.minFac*q + m.minFac*m + m^2 + m^3 ≠ n^2+n+n.minFac+1

/-- Four divisors on the right, after removing counts 6, 7 and 8 on the left. -/
def H3 : Prop := ∀ m n : ℕ, 24 < m → m < n → 9 ≤ m.divisors.card → n.divisors.card=4 →
    m^m.divisors.card < n^4 → n^4 < (m+1)^m.divisors.card →
    a m ≠ n^2+n+n.minFac+1

/-- For the longer right tails we can exclude every exact power alignment up to ratio two. -/
def H4 : Prop := ∀ m n : ℕ, 24 < m → m < n → ¬ n.Prime →
    8 ≤ m.divisors.card → 6 ≤ n.divisors.card → Even n.divisors.card →
    n.divisors.card < m.divisors.card →
    m^m.divisors.card < n^n.divisors.card → n^n.divisors.card < (m+1)^m.divisors.card →
    ((Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd m.divisors.card) ∨
      (Odd m ∧ Odd n ∧ Even m.divisors.card)) →
    (m.divisors.card ≤ 2*n.divisors.card →
      ∀ u : ℕ, m^m.divisors.card ≠ u^n.divisors.card) →
    a m ≠ a n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a220848_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 m n hhy hres h24 he
  obtain ⟨hm,hlt,hnp,hdrop,hD,hlo,hhi,hpar⟩ := hhy
  have hm1 : 1 < m := by omega
  have hn1 : 1 < n := by omega
  have hlow := (necessary hm hlt he).1
  have hs : 4 ≤ n.divisors.card := by obtain ⟨k,hk⟩ := hpar; omega
  by_cases hd : m.divisors.card=6
  · have hf : n.divisors.card=4 := by obtain ⟨k,hk⟩ := hpar; omega
    rw [hd,hf] at hlo hhi
    obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hm1 hd
    have hb := value_four hn1 hf
    have hmo := Nat.not_even_iff_odd.mp (fun hv => even_six_four_excluded hlt hd hf hv he)
    have hno := (parity_of_value hn1 (by rw [hf];decide)).mp
      (by rw [← he]; exact (parity_of_value hm1 (by rw [hd];decide)).mpr hmo)
    by_cases hc : m.Coprime n
    · exact h2 m n q h24 hlt hmo hno hc hd hf hlo hhi hq hqd hmin (ha.symm.trans (he.trans hb))
    have hmn := common_six_four hlt hd hf he hc
    obtain ⟨b,hb',hpb,hb2,hmf⟩ := shared_six_reduction hlt hd hf hmn he
    have hp := Nat.minFac_prime hm1.ne'
    have hpo : Odd m.minFac := by
      apply Nat.not_even_iff_odd.mp
      intro hv
      exact Nat.not_even_iff_odd.mpr hmo (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hv).trans (Nat.minFac_dvd m)))
    have hqb : q=b :=
      (third_of_small_square hmf hp hb' hpb hq hqd hmin).resolve_right (by rintro ⟨_,h⟩;omega)
    have hbig : m.minFac^3 < n := by
      have htr := Nat.mul_lt_mul_of_pos_left hpb (pow_pos hp.pos 2)
      rw [pow_succ]
      exact htr.trans (hmf.symm.trans_lt hlt)
    obtain ⟨u,hu,hnf⟩ := four_above_cube hf hmn hbig
    have hpu : m.minFac*b < u := by
      apply Nat.lt_of_mul_lt_mul_left (a:=m.minFac)
      rw [← mul_assoc,← sq,← hmf,← hnf]
      exact hlt
    apply h1 _ _ _ hp hb' hu hpo hpb hb2 hpu
    have hh := ha.symm.trans (he.trans hb)
    rw [hqb,hmn] at hh
    generalize hdef : m.minFac=p at hh hmf hnf hp ⊢
    rw [hmf,hnf] at hh
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linarith only [hh]
  have hd8 : 8 ≤ m.divisors.card := by
    by_contra! h
    exact seven_excluded hlt (by omega) he
  by_cases hs4 : n.divisors.card=4
  · have hd9 : 9 ≤ m.divisors.card := by
      by_contra! h
      exact twice_excluded hm hlt (by omega) he
    rw [hs4] at hlo hhi
    exact h3 m n h24 hlt hd9 hs4 hlo hhi (he.trans (value_four hn1 hs4))
  have hs6 : 6 ≤ n.divisors.card := by obtain ⟨k,hk⟩ := hpar; omega
  apply h4 m n h24 hlt hnp hd8 hs6 hpar hdrop hlo hhi hres _ he
  intro hd' u hu
  exact matched_powers_excluded hm hlt hd' ⟨u,hu⟩ he

end OMA.R_oeis_a220848_R1_H1_R1_H2_R1
