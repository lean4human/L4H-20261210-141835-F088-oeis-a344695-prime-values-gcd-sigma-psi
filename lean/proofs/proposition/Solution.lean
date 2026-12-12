-- trureturing-ref: c6056d54d5d87b579ed14339d9563f940d4110bb
import Target
import D5.S3.Arith.Divisors.OeisA344695GcdSigmaPsiPrimes

open D5.S3.Arith.Divisors.OeisA344695GcdSigmaPsiPrimes

private theorem PrimeValueBridge.psi_eq (n : ℕ) : a344695Psi n = psi n := by
  unfold a344695Psi psi
  let rad := ∏ p ∈ n.primeFactors, p
  let prodSucc := ∏ p ∈ n.primeFactors, (p + 1)
  change n * prodSucc / rad = n / rad * prodSucc
  calc
    n * prodSucc / rad = prodSucc * n / rad := by rw [Nat.mul_comm n prodSucc]
    _ = prodSucc * (n / rad) := Nat.mul_div_assoc prodSucc (Nat.prod_primeFactors_dvd n)
    _ = n / rad * prodSucc := Nat.mul_comm _ _

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, a, PrimeValueBridge.psi_eq] using result
