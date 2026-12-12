-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Arith.Divisors.OeisA344695GcdSigmaPsiPrimes

open D5.S3.Arith.Divisors.OeisA344695GcdSigmaPsiPrimes

private theorem a344695Psi_eq_upstream (n : ℕ) (hn : 1 ≤ n) :
    a344695Psi n = psi n := by
  classical
  let primeProd := n.primeFactors.prod id
  let succProd := n.primeFactors.prod fun p => p + 1
  let quotient := n.primeFactors.prod fun p => p ^ (n.factorization p - 1)
  have hpos : 0 < primeProd :=
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hfactor : quotient * primeProd = n := by
    calc
      quotient * primeProd = n.primeFactors.prod (fun p => p ^ n.factorization p) := by
        dsimp only [quotient, primeProd, id]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_succ]
        congr 1
        have hz : n.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
        exact Nat.succ_pred_eq_of_ne_zero hz
      _ = n := (Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hn)).symm
  have hquot : n / primeProd = quotient :=
    Nat.div_eq_of_eq_mul_left hpos hfactor.symm
  change n * succProd / primeProd = n / primeProd * succProd
  rw [hquot]
  apply Nat.div_eq_of_eq_mul_left hpos
  calc
    n * succProd = (quotient * primeProd) * succProd :=
      congrArg (fun k => k * succProd) hfactor.symm
    _ = (quotient * succProd) * primeProd := by ac_rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq
  have hresult : (∃ n : ℕ, 1 ≤ n ∧ a n = q) ↔ Odd q := result q hq
  constructor
  · rintro ⟨n, hn, hgcd⟩
    refine hresult.mp ⟨n, hn, ?_⟩
    rwa [a, ← a344695Psi_eq_upstream n hn]
  · intro hodd
    obtain ⟨n, hn, ha⟩ := hresult.mpr hodd
    refine ⟨n, hn, ?_⟩
    rw [a344695Psi_eq_upstream n hn]
    exact ha
