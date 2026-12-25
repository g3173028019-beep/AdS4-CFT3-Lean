import AdS4CFT3.TwistedABJMCharacteristicLimits
/-! # Finite monic coefficient coordinates, including exact remainder degree
The monic degree N polynomial is reconstructed from precisely its
N lower coefficients. The monic remainder has degree <N, hence
the same finite coefficient chart reconstructs it entirely even
when the coefficient of X^(N-1) vanishes. These identities work
over universal polynomial coefficient rings, not just over ℂ. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {R:Type*}[CommRing R]
variable {N:ℕ}

def coefficientPoly(a:Fin N→R):R[X]:=∑i:Fin N,monomial i.val (a i)
def monicCoefficientPoly(a:Fin N→R):R[X]:=X^N+coefficientPoly a
def lowerCoefficients(p:R[X]):Fin N→R:=fun i=>p.coeff i.val

theorem coefficientPoly_coeff_inside (a:Fin N→R)(i:Fin N):
    (coefficientPoly a).coeff i.val=a i:=by
  unfold coefficientPoly
  simp only [finsetSum_coeff,coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [show j.val≠i.val from fun E=>h (Fin.ext E)]
  · simp

theorem coefficientPoly_coeff_outside (a:Fin N→R){m:ℕ}(H:N≤m):
    (coefficientPoly a).coeff m=0:=by
  unfold coefficientPoly
  simp only [finsetSum_coeff,coeff_monomial]
  apply sum_eq_zero
  intro i _
  simp [show i.val≠m by omega]

theorem coefficientPoly_degree (a:Fin N→R):(coefficientPoly a).degree<N:=
  (degree_lt_iff_coeff_zero _ _).mpr (fun n H=>coefficientPoly_coeff_outside a H)

theorem monicCoefficientPoly_monic (a:Fin N→R):(monicCoefficientPoly a).Monic:=
  monic_X_pow_add (coefficientPoly_degree a)

theorem monicCoefficientPoly_degree [Nontrivial R](a:Fin N→R):
    (monicCoefficientPoly a).degree=N:=by
  unfold monicCoefficientPoly
  rw [degree_add_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact coefficientPoly_degree a

theorem monicCoefficientPoly_natDegree [Nontrivial R](a:Fin N→R):
    (monicCoefficientPoly a).natDegree=N:=natDegree_eq_of_degree_eq_some (monicCoefficientPoly_degree a)

theorem exact_lowerCoefficients_chart(a:Fin N→R):
    lowerCoefficients (monicCoefficientPoly a)=a:=by
  funext i
  unfold lowerCoefficients monicCoefficientPoly
  rw [coeff_add,coefficientPoly_coeff_inside,coeff_X_pow]
  simp [show i.val≠N by omega]

theorem coefficientPoly_reconstruct {p:R[X]}(H:p.degree<N):
    coefficientPoly (lowerCoefficients (N:=N) p)=p:=by
  ext m
  by_cases hm:m<N
  · exact coefficientPoly_coeff_inside _ ⟨m,hm⟩
  · rw [coefficientPoly_coeff_outside _ (le_of_not_gt hm)]
    exact ((degree_lt_iff_coeff_zero _ _).mp H m (le_of_not_gt hm)).symm

theorem monicCoefficient_reconstruct [Nontrivial R]{p:R[X]}(H:p.Monic)(D:p.natDegree=N):
    monicCoefficientPoly (lowerCoefficients (N:=N) p)=p:=by
  ext m
  unfold monicCoefficientPoly
  rw [coeff_add,coeff_X_pow]
  rcases lt_trichotomy m N with lt|eq|gt
  · rw [if_neg (ne_of_lt lt),coefficientPoly_coeff_inside _ ⟨m,lt⟩,zero_add]
    rfl
  · subst m
    rw [if_pos rfl,coefficientPoly_coeff_outside _ le_rfl,add_zero,←D,H.coeff_natDegree]
  · rw [if_neg (ne_of_gt gt),coefficientPoly_coeff_outside _ gt.le,add_zero]
    exact (coeff_eq_zero_of_natDegree_lt (D ▸ gt)).symm

theorem coefficientPoly_eval(a:Fin N→R)(z:R):
    (coefficientPoly a).eval z=∑i:Fin N,z^i.val*a i:=by
  change (Polynomial.evalRingHom z) (∑i:Fin N,monomial i.val (a i))=_
  rw [map_sum]
  simp [eval_monomial,mul_comm]

theorem coefficientPoly_map {S:Type*}[CommRing S](f:R→+*S)(a:Fin N→R):
    (coefficientPoly a).map f=coefficientPoly (f∘a):=by
  simp [coefficientPoly,Polynomial.map_sum,Polynomial.map_monomial]

theorem monicCoefficientPoly_map {S:Type*}[CommRing S](f:R→+*S)(a:Fin N→R):
    (monicCoefficientPoly a).map f=monicCoefficientPoly (f∘a):=by
  simp [monicCoefficientPoly,coefficientPoly_map]

theorem modByMonic_coefficient_reconstruction [Nontrivial R](p:R[X])(a:Fin N→R):
    coefficientPoly (lowerCoefficients (N:=N) (p %ₘ monicCoefficientPoly a))=
      p %ₘ monicCoefficientPoly a:=by
  apply coefficientPoly_reconstruct
  rw [←monicCoefficientPoly_degree a]
  exact degree_modByMonic_lt _ (monicCoefficientPoly_monic a)

theorem characteristic_natDegree [Nontrivial R]{J:Type*}[Fintype J](x:J→R):
    (characteristic x).natDegree=Fintype.card J:=by
  unfold characteristic
  rw [natDegree_prod_of_monic univ (fun i:J=>X-C (x i)) (fun i _=>monic_X_sub_C (x i))]
  simp [natDegree_X_sub_C]

theorem actual_characteristic_coefficient_chart [Nontrivial R](x:Fin N→R):
    monicCoefficientPoly (lowerCoefficients (N:=N) (characteristic x))=characteristic x:=
  monicCoefficient_reconstruct (characteristic_monic x) (by simpa using characteristic_natDegree x)

#print axioms actual_characteristic_coefficient_chart
#print axioms modByMonic_coefficient_reconstruction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
