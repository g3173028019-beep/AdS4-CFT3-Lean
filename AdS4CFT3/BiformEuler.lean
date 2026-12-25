import AdS4CFT3.SingletonScalarRange
/-! Separate Euler identities for holomorphic and antiholomorphic
oscillator slots, without postulating independent homogeneity. -/
noncomputable section
namespace AdS4CFT3.BiformEuler
open ABJM MvPolynomial SingletonScalarSymbol

theorem block {a b:ℕ} {p:MixedPolynomial} (h:p∈biSpace a b) (t:Bool):
    (∑ j:Fin 4,X (slot t j)*pderiv (slot t j) p)=((if t then b else a:ℕ):ℂ) • p:=by
  classical
  have w (e:MixedIndex→₀ℕ) (he:e∈p.support):(∑ j:Fin 4,e (slot t j))=if t then b else a:=by
    have hh:=h (mem_support_iff.mp he);rw [biWeight_eq] at hh
    cases t with
    | false=>simpa [slot,splitExponent,Finsupp.degree_eq_sum] using congrArg Prod.fst hh
    | true=>simpa [slot,splitExponent,Finsupp.degree_eq_sum] using congrArg Prod.snd hh
  have cm (e:MixedIndex→₀ℕ) (c:ℂ) (i:MixedIndex):
      X i*pderiv i (monomial e c)=(e i:ℂ) • monomial e c:=by
    rw [X_mul_pderiv_monomial];exact (Nat.cast_smul_eq_nsmul ℂ (e i) _).symm
  calc
    _=∑ j:Fin 4,∑ e∈p.support,X (slot t j)*pderiv (slot t j) (monomial e (p.coeff e)):=by
      apply Finset.sum_congr rfl;intro j _;conv_lhs=>rw [p.as_sum,map_sum,Finset.mul_sum]
    _=∑ e∈p.support,((if t then b else a:ℕ):ℂ) • monomial e (p.coeff e):=by
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro e he
      simp_rw [cm];rw [←Finset.sum_smul,←Nat.cast_sum,w e he]
    _=_:=by rw [←Finset.smul_sum];congr 1;exact p.as_sum.symm

end AdS4CFT3.BiformEuler
#print axioms AdS4CFT3.BiformEuler.block

