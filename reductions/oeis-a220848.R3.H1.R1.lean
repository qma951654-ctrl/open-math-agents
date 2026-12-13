import OMAReductions.R_oeis_a220848_R3
import Mathlib

/-!
# OEIS A220848, the smaller input is a power of a prime

Credit: @qma951654-ctrl. Parent split by @hafidh561. Sequence by @mradon1337.

The first step derives two explicit alternatives. The next two are
arithmetic exclusions. In each, only one right input has to be tested for
each proposed exponent or divisor count. In the pure power case the
common factor of the two doubled triangular exponents is bounded by a
square root, uniformly in the prime bases.
-/

namespace OMA.R_oeis_a220848_R3_H1_R1
open Finset OMA.S_oeis_a220848

/-- Recover the partner, with a power-gap test and a moving modulus. -/
def H1 : Prop :=
    ∀ p i n : ℕ, p.Prime → 2 ≤ i → p^i < n → a (p^i) = a n →
    let Z := ∑ h ∈ range (i+1), p^(h*(h+1)/2)
    (∃ j : ℕ, let q := Nat.nthRoot (j*(j+1)/2) Z
              let g := Nat.gcd (i*(i+1)) (j*(j+1))
              n=q^j ∧ 7 ≤ i ∧ 2 ≤ j ∧ j+2 ≤ i ∧ p < q ∧ q.Prime ∧ p^i < q^j ∧
              2*g < i+1 ∧ g^2 ≤ 95*(i+1) ∧ q^3 ∣ Z-(1+q) ∧
              Z = ∑ h ∈ range (j+1), q^(h*(h+1)/2)) ∨
    ∃ s : ℕ, let N := Nat.nthRoot s (Z^2)
             n=N ∧ 5 ≤ i ∧ i ≠ 6 ∧ 4 ≤ s ∧ s ≤ i ∧ ¬s.Prime ∧ (i=5 → s=4) ∧
             (i+1 ≤ 2*s → ¬ s ∣ i*(i+1)) ∧ p^i < N ∧
             p^(i*(i+1)) < N^s ∧ p^i*N^s < p^(i*(i+1))*(p^i+6) ∧
             N.divisors.card = s ∧ N.minFac ∣ Z-1 ∧
             ¬(∃ q j : ℕ, q.Prime ∧ 2 ≤ j ∧ N=q^j) ∧ Z=a N

/-- The remaining pairs of prime powers. All tests use only p, i and j. -/
def H2 : Prop :=
  ∀ p i j : ℕ, p.Prime →
    let Z := ∑ h ∈ range (i+1), p^(h*(h+1)/2)
    let q := Nat.nthRoot (j*(j+1)/2) Z
    let g := Nat.gcd (i*(i+1)) (j*(j+1))
    7 ≤ i → 2 ≤ j → j+2 ≤ i → p < q → q.Prime → p^i < q^j →
    2*g < i+1 → g^2 ≤ 95*(i+1) → q^3 ∣ Z-(1+q) →
    Z ≠ ∑ h ∈ range (j+1), q^(h*(h+1)/2)

/-- The other partner is determined by a composite divisor count. -/
def H3 : Prop :=
  ∀ p i s : ℕ, p.Prime →
    let Z := ∑ h ∈ range (i+1), p^(h*(h+1)/2)
    let N := Nat.nthRoot s (Z^2)
    5 ≤ i → i ≠ 6 → 4 ≤ s → s ≤ i → ¬s.Prime → (i=5 → s=4) →
    (i+1 ≤ 2*s → ¬ s ∣ i*(i+1)) → p^i < N →
    p^(i*(i+1)) < N^s → p^i*N^s < p^(i*(i+1))*(p^i+6) →
    N.divisors.card = s → N.minFac ∣ Z-1 →
    ¬(∃ q j : ℕ, q.Prime ∧ 2 ≤ j ∧ N=q^j) → Z ≠ a N

theorem main : H1 → H2 → H3 → OMA.R_oeis_a220848_R3.H1 := by
  intro h1 h2 h3 m n _ hlt _ hm he
  obtain ⟨p,i,hp,hi,rfl⟩ := hm
  have hb := h1 p i n hp hi hlt he
  dsimp only at hb
  rcases hb with ⟨j,_,b,c,d,e,f,g,h,k,l,r⟩ | ⟨s,_,b,c,d,e,f,g,h,k,l,r,t,u,v,w⟩
  · exact h2 p i j hp b c d e f g h k l r
  · exact h3 p i s hp b c d e f g h k l r t u v w

end OMA.R_oeis_a220848_R3_H1_R1
