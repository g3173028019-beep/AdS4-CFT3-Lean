import AdS4CFT3.ThermalHairPolarDynamicRegularizedConstraintJet
import AdS4CFT3.ThermalHairPolarDynamicRegularizedSlabGerm

/-!
# Genuine constraint preservation of the regularized holomorphic slab transfer

The exact covector identity at q=z² (including zero)
is a scalar homogeneous ODE for the diagonal constraint.
A scalar integrating factor is legitimate on the
ordinary exterior and propagates a true initial zero
all along a finite slab. The analytic Cauchy trajectory
therefore stays in the physical constraint kernel,
without ever dividing by the frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex UVScale FiniteTransfer MeasureTheory
open scoped Topology Interval

theorem homogeneous_complex_slab_zero {a b:ℝ} {r f:ℝ→ℂ}
    (C:Continuous r) (F:ContinuousOn f (Icc a b))
    (J:∀t∈Ioo a b,HasDerivAt f (r t*f t) t) (init:f a=0):
    ∀t∈Icc a b,f t=0:=by
  let I:=fun t=>∫u in a..t,r u
  let w:=fun t=>Complex.exp (-I t)*f t
  have Ij(t:ℝ):HasDerivAt I (r t) t:=
    intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable a t)
      C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  have wC:ContinuousOn w (Icc a b):=
    (Complex.continuous_exp.comp_continuousOn (fun t _=>(Ij t).continuousAt.neg.continuousWithinAt)).mul F
  have wJ(t:ℝ)(h:t∈Ioo a b):HasDerivAt w 0 t:=by
    have A:=((Ij t).neg.cexp).fun_mul (J t h)
    apply A.congr_deriv
    dsimp [w,I];ring
  intro t ht
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a:=a) (b:=t)
    (f:=w) (f':=fun _=>0) ht.1
    (wC.mono (Icc_subset_Icc_right ht.2))
    (fun u hu=>wJ u ⟨hu.1,hu.2.trans_le ht.2⟩) (continuous_const.intervalIntegrable a t)
  have h:w t=0:=by
    have wa:w a=0:=by dsimp [w];rw [init,mul_zero]
    simpa only [intervalIntegral.integral_zero,wa,sub_zero,eq_comm] using E
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

theorem true_regularized_slab_constraint {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift b₀) (realLift M) g)
    (ra:R<a) (ab:a≤b) {q:ℂ} {W:Traj a b}
    (J:∀r∈Ioo a b,HasDerivAt (extRad ab W)
      (regularVelocity r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l q (extRad ab W r)) r)
    (init:regularConstraint a (d a) (s a) (Z a) (p a) (b₀ a) g l q (extRad ab W a)=0):
    ∀r∈Icc a b,regularConstraint r (d r) (s r) (Z r) (p r) (b₀ r) g l q (extRad ab W r)=0:=by
  let u:=extRad ab W
  let A:=fun r:ℝ=>constraintRate r (s r) (Z r) (p r) g
  let f:=fun r:ℝ=>regularConstraint r (d r) (s r) (Z r) (p r) (b₀ r) g l q (u r)
  have C:(ContinuousOn A (Icc a b)):=by
    obtain ⟨_,S,Z0,P,_,_⟩:=physical_continuous_coefficients H
    intro r hr
    have out:=ra.trans_le hr.1
    apply ContinuousAt.continuousWithinAt
    have s0:ContinuousAt (fun t:ℝ=>(s t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (S.continuousAt (Ioi_mem_nhds out))
    have z0:ContinuousAt (fun t:ℝ=>(Z t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (Z0.continuousAt (Ioi_mem_nhds out))
    have p0:ContinuousAt (fun t:ℝ=>(p t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (P.continuousAt (Ioi_mem_nhds out))
    have r0:=Complex.continuous_ofReal.continuousAt (x:=r)
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans out).ne'
    have sn:(s r:ℂ)≠0:=G.nonzeroSpeed r out
    dsimp [A,constraintRate]
    fun_prop (disch:=first | assumption | positivity)
  let ac:C(Icc a b,ℂ):=⟨fun t=>A t,C.comp_continuous continuous_subtype_val (fun t=>t.property)⟩
  have E(r:ℝ)(h:r∈Icc a b):extRad ab ac r=A r:=extRad_at ac h
  have F:ContinuousOn f (Icc a b):=by
    obtain ⟨D,S,Z0,P,B,_⟩:=physical_continuous_coefficients H
    intro r hr
    have out:=ra.trans_le hr.1
    apply ContinuousAt.continuousWithinAt
    have d0:ContinuousAt (fun t:ℝ=>(d t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (D.continuousAt (Ioi_mem_nhds out))
    have s0:ContinuousAt (fun t:ℝ=>(s t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (S.continuousAt (Ioi_mem_nhds out))
    have z0:ContinuousAt (fun t:ℝ=>(Z t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (Z0.continuousAt (Ioi_mem_nhds out))
    have p0:ContinuousAt (fun t:ℝ=>(p t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (P.continuousAt (Ioi_mem_nhds out))
    have b0:ContinuousAt (fun t:ℝ=>(b₀ t:ℂ)) r:=
      Complex.continuous_ofReal.continuousAt.comp (B.continuousAt (Ioi_mem_nhds out))
    have r0:=Complex.continuous_ofReal.continuousAt (x:=r)
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans out).ne'
    have sn:(s r:ℂ)≠0:=G.nonzeroSpeed r out
    have U(i:Fin 5):ContinuousAt (fun t=>u t i) r:=
      (continuous_apply i).continuousAt.comp ((extRad_cont ab W).continuousAt)
    dsimp [f,regularConstraint,regularOffSlope,regularHamiltonianLoad]
    fun_prop (disch:=first | assumption | positivity)
  apply homogeneous_complex_slab_zero (r:=extRad ab ac) (f:=f) (extRad_cont ab ac) F _ init
  intro r hr
  rw [E r (Ioo_subset_Icc_self hr)]
  exact actual_regular_constraint_residual_jet G (ra.trans hr.1) (J r hr)

#print axioms true_regularized_slab_constraint
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
