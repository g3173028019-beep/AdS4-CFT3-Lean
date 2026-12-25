import AdS4CFT3.ThermalHairPolarDynamicPolynomialConstraintTransport
import AdS4CFT3.ThermalHairPolarDynamicRegularizedSlabConstraint

/-!
# Complete polynomial-ray propagation of the original Einstein constraint

A true exterior Cauchy column need not be assumed to
satisfy the original constraint at every radius. It
suffices to satisfy it at its ordinary interior initial
radius. Integrate the exact rank-one corrected homogeneous
residual ODE on each compact interval. The entire
polynomial solution is consequently an actual OnShell
solution on its full exterior ray for every z≠0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex StaticFrequency FiniteTransfer
open scoped Topology

theorem homogeneous_complex_ray_zero {a:ℝ} {A F:ℝ→ℂ}
    (Ac:ContinuousOn A (Ici a)) (Fc:ContinuousOn F (Ici a))
    (J:∀r>a,HasDerivAt F (A r*F r) r) (F0:F a=0):
    ∀r≥a,F r=0:=by
  intro b ab
  have sub:Icc a b⊆Ici a:=Icc_subset_Ici_self
  let ac:C(Icc a b,ℂ):=⟨fun t=>A t,(Ac.mono sub).comp_continuous continuous_subtype_val (fun t=>t.property)⟩
  have h:=homogeneous_complex_slab_zero (r:=extRad ab ac) (f:=F)
    (extRad_cont ab ac) (Fc.mono sub) (fun t ht=>by
      rw [extRad_at ac (Ioo_subset_Icc_self ht)]
      exact J t ht.1) F0
  exact h b ⟨ab,le_rfl⟩

theorem polynomial_cauchy_ray_onShell {R a:ℝ} {d s Z p b M:ℝ→ℂ} {γ l z:ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) (ra:R<a)
    (zn:z≠0) (Zn:∀r>R,Z r≠0) {u:ℝ→Cell}
    (Uc:ContinuousOn u (Ici a))
    (J:∀r>a,HasDerivAt u (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l z (u r)) r)
    (C0:diagonal a (d a) (s a) (Z a) (p a) (b a) γ l z (u a)=0):
    OnShell a d s Z p b M γ l z u:=by
  let A:=fun r:ℝ=>polynomialConstraintRate r (d r) (s r) (Z r) (p r) (b r) γ l z
  let F:=fun r:ℝ=>diagonal r (d r) (s r) (Z r) (p r) (b r) γ l z (u r)
  have Ac:ContinuousOn A (Ici a):=by
    intro r hr
    have rp:=ra.trans_le hr
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans rp).ne'
    have sn:=G.nonzeroSpeed r rp
    have dn:=Zn r rp
    have d0:ContinuousAt d r:=(G.lapse r rp).continuousAt
    have s0:ContinuousAt s r:=(G.speed r rp).continuousAt
    have z0:ContinuousAt Z r:=(G.redshift r rp).continuousAt
    have p0:ContinuousAt p r:=(G.gradient r rp).continuousAt
    have b0:ContinuousAt b r:=(G.force r rp).continuousAt
    apply ContinuousAt.continuousWithinAt
    dsimp [A,polynomialConstraintRate,diagonalCovector,constraintRate,pack]
    fun_prop (disch:=first | assumption | positivity)
  have Fc:ContinuousOn F (Ici a):=by
    let c:=fun t:ℝ=>diagonalCovector t (d t) (s t) (Z t) (p t) (b t) γ l z
    have Dc:ContinuousOn (fun r=>dot (c r) (u r)) (Ici a):=by
      intro r hr
      have rp:=ra.trans_le hr
      have cj:=covector_jet (lam:=l) G (z:=z) zn rp
      have Jc(i:Fin 5):ContinuousWithinAt (fun t=>c t i) (Ici a) r:=(cj i).continuousAt.continuousWithinAt
      have Uj(i:Fin 5):ContinuousWithinAt (fun t=>u t i) (Ici a) r:=
        (continuous_apply i).continuousAt.comp_continuousWithinAt (Uc r hr)
      have Mj(i:Fin 5):ContinuousWithinAt (fun t=>c t i*u t i) (Ici a) r:=(Jc i).mul (Uj i)
      exact ((((Mj 0).add (Mj 1)).add (Mj 2)).add (Mj 3)).add (Mj 4)
    apply Dc.congr
    intro r hr
    have rp:=ra.trans_le hr
    exact residual_covector_exact (Complex.ofReal_ne_zero.mpr (G.radius.trans rp).ne')
      (G.nonzeroSpeed r rp) zn (d r) (Z r) (p r) (b r) γ l (u r)
  have FJ(r:ℝ)(hr:a<r):HasDerivAt F (A r*F r) r:=
    actual_polynomial_constraint_residual_jet G zn (ra.trans hr) (Zn r (ra.trans hr)) (J r hr)
  have C:=homogeneous_complex_ray_zero Ac Fc FJ C0
  refine ⟨?_,fun r hr=>C r hr.le⟩
  intro r hr
  have D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ l z (u r)=0:=C r hr.le
  have E:=on_shell_polynomial (mass:=M r) (Zn r (ra.trans hr)) D
  have W:=J r hr
  rw [←E] at W
  exact hasDerivAt_pi.mp W

#print axioms polynomial_cauchy_ray_onShell
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
