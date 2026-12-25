import AdS4CFT3.ThermalHairHomogeneousDynamicalMasterReduction

/-!
# Genuine nonstatic angular Einstein constraint follows from the master reconstruction

The angular trace-reversed Einstein tangent in areal gauge is

    f + r f' + r f D'/D + r F rho' + 2 gamma r² V' v = 0.

It is not the lambda>0 trace-free constraint. Substitute the true
time/radial equation f=-2 gamma r F p v and lapse-gradient equation.
The terms proportional to v' cancel, while the coefficient of v
is exactly the background areal KG equation divided by D. Thus the
original angular Einstein equation holds for the reconstructed
nonstatic scalar wave. This closes the projected Einstein equations
without using a hypothetical homogeneous limit of the other chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem black_differentiable {R:ℝ} {γ:ℂ} {d s p b:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ (black d s) r:=
  (G.speedDiff r hr).div (G.lapse r hr).differentiableAt (G.lapse_ne r hr)

theorem actual_background_KG_black_expansion
    {R:ℝ} {γ:ℂ} {d s p b:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r):
    2*(r:ℂ)*black d s r*p r+
      (r:ℂ)^2*deriv (black d s) r*p r+
      (r:ℂ)^2*black d s r*deriv p r+
      (r:ℂ)^2*black d s r*p r*(deriv d r/d r)=(r:ℂ)^2*b r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have D:HasDerivAt d (deriv d r) r:=(G.lapse r hr).differentiableAt.hasDerivAt
  have F:HasDerivAt (black d s) (deriv (black d s) r) r:=(black_differentiable G hr).hasDerivAt
  have P:HasDerivAt p (deriv p r) r:=(G.gradientDiff r hr).hasDerivAt
  have J:=(((I.fun_pow 2).fun_mul D).fun_mul F).fun_mul P
  have e:(fun t:ℝ=>(t:ℂ)^2*s t*p t)=ᶠ[𝓝 r]
      (fun t:ℝ=>(t:ℂ)^2*d t*black d s t*p t):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    unfold black
    field_simp [G.lapse_ne t ht]
  have u:=(J.congr_of_eventuallyEq e).unique (G.KG r hr)
  field_simp [G.lapse_ne r hr]
  linear_combination u

theorem actual_homogeneous_black_variation_jet
    {R:ℝ} {γ z:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:NonstaticConstraintRows R γ z d s p f ρ v u) (zn:z≠0)
    {r:ℝ} (hr:R<r):
    HasDerivAt f (-2*γ*((black d s r+(r:ℂ)*deriv (black d s) r)*p r*v r+
      (r:ℂ)*black d s r*deriv p r*v r+(r:ℂ)*black d s r*p r*u r)) r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have F:HasDerivAt (black d s) (deriv (black d s) r) r:=(black_differentiable G hr).hasDerivAt
  have P:HasDerivAt p (deriv p r) r:=(G.gradientDiff r hr).hasDerivAt
  have J:=(((I.fun_mul F).fun_mul P).fun_mul (H.scalar r hr)).const_mul (-2*γ)
  have e:f=ᶠ[𝓝 r](fun t:ℝ=> -2*γ*((t:ℂ)*black d s t*p t*v t)):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [nonstatic_black_variation_solved H zn ht]
    ring
  apply (J.congr_of_eventuallyEq e).congr_deriv
  ring

theorem actual_nonstatic_angular_constraint
    {R:ℝ} {γ z:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:NonstaticConstraintRows R γ z d s p f ρ v u) (zn:z≠0)
    {r:ℝ} (hr:R<r):
    f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv d r/d r)+
      (r:ℂ)*black d s r*deriv ρ r+2*γ*(r:ℂ)^2*b r*v r=0:=by
  have E:=actual_background_KG_black_expansion G hr
  rw [nonstatic_black_variation_solved H zn hr,
    (actual_homogeneous_black_variation_jet G H zn hr).deriv,(H.density r hr).deriv]
  linear_combination -2*γ*v r*E

theorem reconstruct_homogeneous_master_with_angular_row
    {R:ℝ} {γ z:ℂ} {d s p b M ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (zn:z≠0)
    (V:∀r>R,HasDerivAt v (u r) r)
    (L:∀r>R,HasDerivAt ρ (2*γ*(r:ℂ)*p r*u r) r)
    (K:HomogeneousMasterRow R γ z d s p M v u):
    let f:=fun r:ℝ=> -2*γ*(r:ℂ)*black d s r*p r*v r
    NonstaticConstraintRows R γ z d s p f ρ v u∧
      ActualLinearKGRow R γ z d s p b M f ρ v u∧
      ∀r>R,f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv d r/d r)+
        (r:ℂ)*black d s r*deriv ρ r+2*γ*(r:ℂ)^2*b r*v r=0:=by
  obtain ⟨H,W⟩:=reconstruct_homogeneous_nonstatic_master G zn V L K
  exact ⟨H,W,fun r hr=>actual_nonstatic_angular_constraint G H zn hr⟩

#print axioms actual_nonstatic_angular_constraint
#print axioms reconstruct_homogeneous_master_with_angular_row
end AdS4CFT3.Scalar.Thermal.Homogeneous
