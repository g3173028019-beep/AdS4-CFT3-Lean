import AdS4CFT3.TwistedABJMInverseNodeMirror
/-! # Original universal genus-three handle is invariant under the node mirror
The inverse flavor transformation reverses each actual logarithmic
tangent edge. The swap of gauge nodes exactly conjugates the physical
2N by 2N Jacobian. The four-chiral product gains only a common scale,
which cancels the Cartan factor squared; vector ratios are unchanged.
The result applies equally to ordinary and singularly approaching
regular vacua, without taking an empirical phase or choosing a square
root of the handle. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Complex Finset Filter Matrix
variable {J:Type*}[Fintype J][DecidableEq J]

theorem mirror_tangent_edge_neg (Y:Flavors)(nz:∀a,Y a≠0)(S:Y 0*Y 1*Y 2*Y 3=1)
    {r:ℂ}(R:r≠0)(rg:regular Y r):
    tangentEdge (invertFlavor Y) r⁻¹= -(tangentEdge Y r):=by
  have N:Continuous (numerator Y):=by unfold numerator;fun_prop
  have D:Continuous (denominator Y):=by unfold denominator;fun_prop
  have E:(fun z:ℂ=>matter (invertFlavor Y) z⁻¹)=ᶠ[𝓝 r] matter Y:=by
    filter_upwards [continuous_id.continuousAt.eventually_ne R,N.continuousAt.eventually_ne rg.1,
      D.continuousAt.eventually_ne rg.2] with z hz n d
    exact inverse_edge_exact_matter Y nz S hz ⟨n,d⟩
  have ld:logDeriv (fun z:ℂ=>matter (invertFlavor Y) z⁻¹) r=logDeriv (matter Y) r:=by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [E.deriv_eq,E.eq_of_nhds]
  have invReg:regular (invertFlavor Y) r⁻¹:=(inverse_edge_regular_iff Y nz R).mpr rg
  have invDeriv:HasDerivAt (fun z:ℂ=>z⁻¹) (-1/r^2) r:=by
    convert (hasDerivAt_id' r).inv R using 1
  have chain:=logDeriv_comp (matter_analytic (invertFlavor Y) r⁻¹ invReg) invDeriv.differentiableAt
  change logDeriv (fun z:ℂ=>matter (invertFlavor Y) z⁻¹) r=
    logDeriv (matter (invertFlavor Y)) r⁻¹*deriv (fun z:ℂ=>z⁻¹) r at chain
  rw [ld,invDeriv.deriv] at chain
  field_simp [R] at chain
  have E':logDeriv (matter (invertFlavor Y)) (1/r)= -(r^2*logDeriv (matter Y) r):=by
    linear_combination chain
  unfold tangentEdge
  rw [inv_eq_one_div,E']
  field_simp [R]
  <;>ring

theorem mirror_logJacobian_reindex (Y:Flavors)(nz:∀a,Y a≠0)(F:Y 0*Y 1*Y 2*Y 3=1)
    {sc:ℂ}(L:sc≠0)(k:ℂ)(u v:J→ℂ)(Rg:configurationRegular Y u v):
    originalLogJacobian k (invertFlavor Y) (mirrorLow sc v) (mirrorHigh sc u)=
      (originalLogJacobian k Y u v).submatrix (Equiv.sumComm J J) (Equiv.sumComm J J):=by
  have edge(i j:J):tangentEdge (invertFlavor Y) (mirrorHigh sc u j/mirrorLow sc v i)=
      -(tangentEdge Y (v i/u j)):=by
    rw [mirror_ratio L]
    exact mirror_tangent_edge_neg Y nz F (div_ne_zero (Rg.2.1 i) (Rg.1 j)) (Rg.2.2 j i)
  have s1(i:J):(Equiv.sumComm J J) (.inl i)=.inr i:=rfl
  have s2(i:J):(Equiv.sumComm J J) (.inr i)=.inl i:=rfl
  ext i j
  rcases i with i|i <;>rcases j with j|j <;>
    simp only [originalLogJacobian,edgeJacobian,Matrix.of_apply,Matrix.submatrix_apply,s1,s2,edge,sum_neg_distrib,sub_neg_eq_add,neg_neg,sub_eq_add_neg]

theorem mirror_four_chirals (Y:Flavors)(nz:∀a,Y a≠0)(S:Y 0*Y 1*Y 2*Y 3=1)(sc u v:ℂ):
    fourChirals (invertFlavor Y) (sc*v) (sc*u)=sc^4*fourChirals Y u v:=by
  unfold fourChirals invertFlavor
  field_simp [nz 0,nz 1,nz 2,nz 3] <;>linear_combination
    -(sc^4*(v-Y 0*u)*(v-Y 1*u)*(u-Y 2*v)*(u-Y 3*v))*S

theorem mirror_chiral_product (Y:Flavors)(nz:∀a,Y a≠0)(F:Y 0*Y 1*Y 2*Y 3=1)
    (sc:ℂ)(u v:J→ℂ):
    chiralNumerator (invertFlavor Y) (mirrorLow sc v) (mirrorHigh sc u)=
      sc^(4*(Fintype.card J)^2)*chiralNumerator Y u v:=by
  unfold chiralNumerator mirrorLow mirrorHigh
  simp_rw [mirror_four_chirals Y nz F sc]
  simp only [prod_mul_distrib,prod_const,card_univ,←pow_mul]
  rw [show ∏i:J,∏j:J,fourChirals Y (u j) (v i)=∏i:J,∏j:J,fourChirals Y (u i) (v j) from Finset.prod_comm]
  congr 1;congr 1;ring

theorem mirror_vector_measure {sc:ℂ}(L:sc≠0)(u:J→ℂ):
    vectorWeyl (mirrorLow sc u)=vectorWeyl u:=by
  unfold vectorWeyl
  apply prod_congr rfl;intro i _;apply prod_congr rfl;intro j _
  unfold vectorEntry mirrorLow
  split_ifs
  · rfl
  · rw [mul_div_mul_left _ _ L]

theorem mirror_denominator_scaling {sc:ℂ}(L:sc≠0)(u v:J→ℂ):
    fullDenominator (mirrorLow sc v) (mirrorHigh sc u)=
      sc^(2*(Fintype.card J)^2)*fullDenominator u v:=by
  unfold fullDenominator
  rw [mirror_vector_measure L,show vectorWeyl (mirrorHigh sc u)=vectorWeyl u from mirror_vector_measure L u]
  unfold cartanWeight mirrorLow mirrorHigh
  have E(i:J):((sc*v i)*(sc*u i))^(Fintype.card J)=
    sc^(2*Fintype.card J)*(u i*v i)^(Fintype.card J):=by
    rw [show (sc*v i)*(sc*u i)=sc^2*(u i*v i) by ring,mul_pow,pow_mul]
  simp only [E,prod_mul_distrib,prod_const,card_univ,←pow_mul]
  rw [show 2*Fintype.card J*Fintype.card J=2*(Fintype.card J)^2 by ring]
  ring

theorem complete_original_handle_mirror (Y:Flavors)(nz:∀a,Y a≠0)(F:Y 0*Y 1*Y 2*Y 3=1)
    {τ sc:ℂ}(T:τ≠0)(L:sc≠0)(k:ℕ)(P:sc^k=τ)(u v:J→ℂ)
    (S:solutions k τ Y u v)(Rg:configurationRegular Y u v):
    handleElement k τ⁻¹ (invertFlavor Y) (mirrorLow sc v) (mirrorHigh sc u)=
      handleElement k τ Y u v:=by
  unfold handleElement
  rw [original_on_solutions (mirror_original_rows Y nz F T L k P u v S Rg),original_on_solutions S,
    mirror_logJacobian_reindex Y nz F L k u v Rg,Matrix.det_submatrix_equiv_self,
    mirror_chiral_product Y nz F,mirror_denominator_scaling L]
  have E:sc^(4*(Fintype.card J)^2)=(sc^(2*(Fintype.card J)^2))^2:=by rw [←pow_mul];congr 1;ring
  rw [E,mul_pow,mul_assoc,div_mul_eq_div_div]
  by_cases H:fullDenominator u v=0
  · simp [H]
  field_simp [pow_ne_zero _ L,pow_ne_zero _ H] <;>ring

#print axioms mirror_tangent_edge_neg
#print axioms complete_original_handle_mirror
end AdS4CFT3.Twisted.CyclicSector

