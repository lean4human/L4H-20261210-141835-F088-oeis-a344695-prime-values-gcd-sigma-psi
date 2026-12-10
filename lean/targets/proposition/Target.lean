import Mathlib

/-- Dedekind psi using the distinct prime divisors of a positive integer. -/
def a344695Psi (n : ℕ) : ℕ :=
  n * (n.primeFactors.prod fun p => p + 1) / n.primeFactors.prod id

def wishpool_target_prop : Prop :=
  ∀ q : ℕ, Nat.Prime q →
    ((∃ n : ℕ, 1 ≤ n ∧ Nat.gcd (ArithmeticFunction.sigma 1 n) (a344695Psi n) = q) ↔
      Odd q)
