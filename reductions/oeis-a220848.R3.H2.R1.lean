import OMAReductions.R_oeis_a220848_R3
import Mathlib

/-!
# OEIS A220848, smaller input with at least two prime factors

Credit: @qma951654-ctrl. Parent split by @hafidh561. Sequence by @mradon1337.

H1 supplies a divisor-free arithmetic test in the six-divisor case.
For larger counts it determines the partner by a count and an integer
root. The remaining exclusions distinguish small common factors from the
range where a rational approximation forces a lower bound involving
only short initial products. All exclusions are open.
-/

namespace OMA.R_oeis_a220848_R3_H2_R1
open Finset OMA.S_oeis_a220848

def H1 : Prop :=
  (∀ m : ℕ, (
    let B := m^3 + m^2
    let N := B.sqrt
    let K := N*(N+1) - B
    let p := (2*K+(m+1))/(2*(m+1))
    let L := (K:ℤ) - (p:ℤ)*(m+1)
    let T := if p^2 ∣ m then p * min (p^2) (m/(p^2)) else p*(m/p).sqrt
    let g := ((T:ℤ)-L).toNat
    (m<N ∧
      (p.Prime ∧ (m=p^5 ∨
        (let b := (m/p).sqrt; b.Prime ∧ p<b ∧ m=p*b^2) ∨
        (let b := m/(p^2); b.Prime ∧ p<b ∧ m=p^2*b))) ∧
      (g.Prime ∧ (N/g).Prime ∧ g<N/g ∧ N=g*(N/g))) ∧ B≤N*(N+1)) ↔
    m.divisors.card=6 ∧ ∃ n : ℕ, m<n ∧ a m=a n) ∧
  (∀ m n : ℕ, 0 < m → m < n → a m=a n →
    let Z := a m
    let D := m.divisors.card
    let s := n.divisors.card
    let h := Nat.gcd D s
    D=6 ∨ (n=(if s=3 then (Nat.nthRoot 3 Z)^2 else Nat.nthRoot s (Z^2)) ∧
      8 ≤ D ∧ 3 ≤ s ∧ s<D ∧ m+2*n.sqrt < n ∧
      m^D < n^s ∧ m*n^s < m^D*(m+6) ∧ n.minFac ∣ Z-1 ∧
      (¬∃ x : ℕ, n^s=x^D) ∧
      (∀ x : ℕ, m=x^2 ∨ n=x^2 → x+1 ∣ Z+1) ∧
      ((h=1 → (∃ x : ℕ, m=x^2) ∨ ∃ x : ℕ, n=x^2) ∧
      (h=2 → (∃ p e y : ℕ, p.Prime ∧ p.Coprime y ∧ m=p^(4*e+1)*y^2) ∨
          ∃ p e y : ℕ, p.Prime ∧ p.Coprime y ∧ n=p^(4*e+1)*y^2)) ∧
      (3 ≤ h → ∀ k l b : ℕ, 1 ≤ l → l < k → D=k*h → s=l*h →
        let d := h / Nat.gcd h 2
        let P := ∏ j ∈ range (k+1), (if h0 : j < m.divisors.card then
          m.divisors.orderEmbOfFin rfl ⟨j,h0⟩ else 0)
        let Q := ∏ j ∈ range (l+1), (if h0 : j < n.divisors.card then
          n.divisors.orderEmbOfFin rfl ⟨j,h0⟩ else 0)
        d.Coprime b → b ∣ k.factorial →
        b*(m*n) ≤ d^k*k.factorial*(n*(2*P) + m*(2*Q)))))

/-- A one-variable test in the six-divisor case. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 < m → (∀ p : ℕ, p.Prime → m≠p^5) → ¬(
    let B := m^3 + m^2
    let N := B.sqrt
    let K := N*(N+1) - B
    let p := (2*K+(m+1))/(2*(m+1))
    let L := (K:ℤ) - (p:ℤ)*(m+1)
    let T := if p^2 ∣ m then p * min (p^2) (m/(p^2)) else p*(m/p).sqrt
    let g := ((T:ℤ)-L).toNat
    (m<N ∧
      (p.Prime ∧ (m=p^5 ∨
        (let b := (m/p).sqrt; b.Prime ∧ p<b ∧ m=p*b^2) ∨
        (let b := m/(p^2); b.Prime ∧ p<b ∧ m=p^2*b))) ∧
      (g.Prime ∧ (N/g).Prime ∧ g<N/g ∧ N=g*(N/g))) ∧ B≤N*(N+1))

/-- The common factor is one or two. -/
def H3 : Prop :=
  ∀ m s : ℕ, 10 < m → ¬(∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ m=p^i) →
    let Z := a m
    let n := (if s=3 then (Nat.nthRoot 3 Z)^2 else Nat.nthRoot s (Z^2))
    let D := m.divisors.card
    let h := Nat.gcd D s
    n.divisors.card=s →
    (8 ≤ D ∧ 3 ≤ s ∧ s<D ∧ m+2*n.sqrt < n ∧
      m^D < n^s ∧ m*n^s < m^D*(m+6) ∧ n.minFac ∣ Z-1 ∧
      (¬∃ x : ℕ, n^s=x^D) ∧
      (∀ x : ℕ, m=x^2 ∨ n=x^2 → x+1 ∣ Z+1)) →
    h ≤ 2 →
    ((h=1 → (∃ x : ℕ, m=x^2) ∨ ∃ x : ℕ, n=x^2) ∧
      (h=2 → (∃ p e y : ℕ, p.Prime ∧ p.Coprime y ∧ m=p^(4*e+1)*y^2) ∨
          ∃ p e y : ℕ, p.Prime ∧ p.Coprime y ∧ n=p^(4*e+1)*y^2)) → Z ≠ a n

/-- The common factor is at least three. -/
def H4 : Prop :=
  ∀ m s : ℕ, 10 < m → ¬(∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ m=p^i) →
    let Z := a m
    let n := (if s=3 then (Nat.nthRoot 3 Z)^2 else Nat.nthRoot s (Z^2))
    let D := m.divisors.card
    let h := Nat.gcd D s
    n.divisors.card=s →
    (8 ≤ D ∧ 3 ≤ s ∧ s<D ∧ m+2*n.sqrt < n ∧
      m^D < n^s ∧ m*n^s < m^D*(m+6) ∧ n.minFac ∣ Z-1 ∧
      (¬∃ x : ℕ, n^s=x^D) ∧
      (∀ x : ℕ, m=x^2 ∨ n=x^2 → x+1 ∣ Z+1)) →
    3 ≤ h →
    (∀ k l b : ℕ, 1 ≤ l → l < k → D=k*h → s=l*h →
        let d := h / Nat.gcd h 2
        let P := ∏ j ∈ range (k+1), (if h0 : j < m.divisors.card then
          m.divisors.orderEmbOfFin rfl ⟨j,h0⟩ else 0)
        let Q := ∏ j ∈ range (l+1), (if h0 : j < n.divisors.card then
          n.divisors.orderEmbOfFin rfl ⟨j,h0⟩ else 0)
        d.Coprime b → b ∣ k.factorial →
        b*(m*n) ≤ d^k*k.factorial*(n*(2*P) + m*(2*Q))) → Z ≠ a n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a220848_R3.H2 := by
  intro h1 h2 h3 h4 m n hm hlt _ hnp he
  have hb := h1.2 m n (by omega) hlt he
  dsimp only at hb
  rcases hb with h6|⟨hr,hD,hs,hd,hsep,hpow,hu,hmin,hne,hsq,hlo,hhi⟩
  · apply h2 m hm (fun p hp heq => hnp ⟨p,5,hp,by decide,heq⟩)
    exact (h1.1 m).mpr ⟨h6,n,hlt,he⟩
  by_cases hc : Nat.gcd m.divisors.card n.divisors.card ≤ 2
  · have hx := h3 m n.divisors.card hm hnp
    dsimp only at hx
    rw [←hr] at hx
    exact hx rfl ⟨hD,hs,hd,hsep,hpow,hu,hmin,hne,hsq⟩ hc hlo he
  have hx := h4 m n.divisors.card hm hnp
  dsimp only at hx
  simp only [←hr] at hx
  exact hx True.intro ⟨hD,hs,hd,hsep,hpow,hu,hmin,hne,hsq⟩ (by omega) (hhi (by omega)) he

end OMA.R_oeis_a220848_R3_H2_R1
