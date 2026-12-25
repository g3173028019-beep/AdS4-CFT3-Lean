import AdS4CFT3.TwistedOrdinaryJacobian
/-! # Reality of localization Jacobians on the conjugate-paired locus
The second gauge tuple is the conjugate of the first (after ordering).
Conjugation exchanges gauge blocks of the rational equations and both
finite Jacobians, as an algebraic theorem, not a saddle-point ansatz. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset
def paired {N:ℕ}(x:Fin N→ℂ):Point N:=Sum.elim x (fun i=>starRingEnd ℂ (x i))
def exch (N:ℕ):Cartan N≃Cartan N:=Equiv.sumComm _ _
theorem scatter_form (z:ℂ):scatter z= -4*I*z/(1+z^2):=by
  have den:(1-I*z)*(1+I*z)=1+z^2:=by linear_combination -(z^2)*Complex.I_sq
  unfold scatter;rw [den];ring
theorem scatter_reciprocal {z:ℂ}(h:z≠0):scatter z⁻¹=scatter z:=by
  rw [scatter_form,scatter_form]
  have D:1+(z⁻¹)^2=(1+z^2)/z^2:=by field_simp [h];ring
  rw [D,div_div_eq_mul_div];congr 1;field_simp [h]
theorem scatter_conj (z:ℂ):starRingEnd ℂ (scatter z)= -scatter (starRingEnd ℂ z):=by
  rw [scatter_form,scatter_form,map_div₀,map_mul,map_mul,map_neg,map_ofNat,Complex.conj_I,map_add,map_one,map_pow];ring
theorem hyper_conj (z:ℂ):starRingEnd ℂ (FiniteBethe.hyper z)=(FiniteBethe.hyper (starRingEnd ℂ z))⁻¹:=by
  unfold FiniteBethe.hyper;simp only [map_div₀,map_pow,map_sub,map_add,map_one,map_mul,Complex.conj_I,neg_mul,sub_neg_eq_add,←sub_eq_add_neg,inv_div]
private theorem ratio_conj {N:ℕ}(x:Fin N→ℂ)(i j:Fin N):
    starRingEnd ℂ (starRingEnd ℂ (x j)/x i)=(starRingEnd ℂ (x i)/x j)⁻¹:=by
  simp only [map_div₀,Complex.conj_conj,inv_div]
theorem G_conj {N:ℕ}(x:Fin N→ℂ)(hx:∀i,x i≠0)(i j:Fin N):
    starRingEnd ℂ (G (paired x) i j)= -G (paired x) j i:=by
  change starRingEnd ℂ (scatter (starRingEnd ℂ (x j)/x i))= -scatter (starRingEnd ℂ (x i)/x j)
  rw [scatter_conj,ratio_conj,scatter_reciprocal (div_ne_zero (by simpa using hx i) (hx j))]
theorem paired_multiplicative {N:ℕ}(k:ℕ)(x:Fin N→ℂ)(hx:∀i,x i≠0)(u:Cartan N):
    starRingEnd ℂ (multiplicative k (paired x) u)=multiplicative k (paired x) (exch N u):=by
  have ch (i j:Fin N):starRingEnd ℂ (FiniteBethe.hyper (starRingEnd ℂ (x j)/x i))=
      FiniteBethe.hyper (starRingEnd ℂ (x i)/x j):=by
    rw [hyper_conj,ratio_conj,hyper_reciprocal (div_ne_zero (by simpa using hx i) (hx j)),inv_inv]
  cases u with
  | inl i=>change starRingEnd ℂ (x i^k*(∏j,FiniteBethe.hyper (starRingEnd ℂ (x j)/x i)))=_
           simp only [map_mul,map_pow,map_prod,ch];rfl
  | inr j=>change starRingEnd ℂ (starRingEnd ℂ (x j)^k*(∏i,FiniteBethe.hyper (starRingEnd ℂ (x j)/x i)))=_
           simp only [map_mul,map_pow,map_prod,ch,Complex.conj_conj];rfl
theorem paired_jac_entry {N:ℕ}(k:ℕ)(x:Fin N→ℂ)(hx:∀i,x i≠0)(u v:Cartan N):
    starRingEnd ℂ (jMatrix k (G (paired x)) u v)=jMatrix k (G (paired x)) (exch N u) (exch N v):=by
  cases u <;>cases v <;>simp [jMatrix,exch,apply_ite,map_sub,map_add,map_sum,G_conj x hx,Finset.sum_neg_distrib] <;>split_ifs <;>simp_all [sub_eq_add_neg]
def ordinaryAt {N:ℕ}(k:ℕ)(z:Point N):Matrix (Cartan N) (Cartan N) ℂ:=
  Matrix.diagonal (multiplicative k z)*jMatrix k (G z)
theorem ordinaryAt_real {N:ℕ}(k:ℕ)(x:Fin N→ℂ)(hx:∀i,x i≠0):
    starRingEnd ℂ (ordinaryAt k (paired x)).det=(ordinaryAt k (paired x)).det:=by
  have mat:(starRingEnd ℂ).mapMatrix (ordinaryAt k (paired x))=(ordinaryAt k (paired x)).submatrix (exch N) (exch N):=by
    ext u v;change starRingEnd ℂ (ordinaryAt k (paired x) u v)=ordinaryAt k (paired x) (exch N u) (exch N v)
    simp only [ordinaryAt,Matrix.diagonal_mul,map_mul,paired_multiplicative k x hx,paired_jac_entry k x hx]
  rw [RingHom.map_det,mat,Matrix.det_submatrix_equiv_self]
#print axioms ordinaryAt_real
end AdS4CFT3.Twisted.AlgebraicBethe
