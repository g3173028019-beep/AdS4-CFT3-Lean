import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundSpeed
import AdS4CFT3.ThermalHairHomogeneousLegacyBFMassRatio
import AdS4CFT3.ThermalHairPolarDynamicKineticEnergy

/-!
# True original hyperbolic mass and BF data imply the current speed/ell UV limits

From the original physical areal relation
F=r²−1−2m/r, sublinear mass m/r→0 and D→1 give
S/r²→1. The true derived Schur redshift has
   r Z−2S+λD =
     D[λ+2+6m/r−2γr²V+γ(F/r²)(r²p)²].
For actual quartic BF field/gradient data the last
two terms tend to zero. This derives the physical
ell→λ+2 required by the normalized compact
potential from original nonlinear geometry and
actual finite BF energy, rather than assuming an
independent ell limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem legacy_blackening_scaled_limit {m F:ℝ→ℝ}
    (E:∀ᶠ r in atTop,F r=r^2-1-2*m r/r)
    (M:Tendsto (fun r=>m r/r) atTop (𝓝 0)):
    Tendsto (fun r=>F r/r^2) atTop (𝓝 1):=by
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have C:Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  have L:=(C.sub (I.pow 2)).sub
    ((M.mul (I.pow 2)).const_mul 2)
  simp only [zero_pow (by norm_num:2≠0),sub_zero,mul_zero,zero_mul] at L
  apply L.congr'
  filter_upwards [E,eventually_gt_atTop (0:ℝ)] with r e hr
  change 1-(r⁻¹)^2-2*(m r/r*(r⁻¹)^2)=F r/r^2
  rw [e]
  field_simp [hr.ne'] <;> ring

theorem legacy_speed_scaled_limit {D F:ℝ→ℝ}
    (D1:Tendsto D atTop (𝓝 1)) (F1:Tendsto (fun r=>F r/r^2) atTop (𝓝 1)):
    Tendsto (fun r=>legacyArealSpeed D F r/r^2) atTop (𝓝 1):=by
  have E:=D1.mul F1
  simp only [one_mul] at E
  apply E.congr'
  filter_upwards with r
  unfold legacyArealSpeed
  ring

theorem legacy_ell_mass_identity {r γ lam:ℝ} {D F p V m:ℝ→ℝ}
    (rn:r≠0) (E:F r=r^2-1-2*m r/r):
    ellR r (D r) (legacyArealSpeed D F r) (legacyArealRedshift γ D F p V r) lam=
      D r*(lam+2+6*m r/r-2*γ*r^2*V r+γ*(F r/r^2)*(r^2*p r)^2):=by
  unfold ellR legacyArealRedshift legacyArealSpeed legacyArealDrive
  rw [E]
  field_simp [rn]
  ring

theorem legacy_quartic_potential_scaled_zero {R h:ℝ} {φ V:ℝ→ℝ}
    (eq:∀r>R,V r= -(9/8)*φ r^2+h/4*φ r^4)
    (F:Tendsto (fun r=>r*φ r) atTop (𝓝 0)):
    Tendsto (fun r=>r^2*V r) atTop (𝓝 0):=by
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have φ0:Tendsto φ atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*φ r)*r⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using F.mul I).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [hr.ne']
  have E:=(F.pow 2).mul (((φ0.pow 2).const_mul (h/4)).const_add (-(9/8:ℝ)))
  simp only [zero_pow (by norm_num:2≠0),mul_zero,add_zero,zero_mul] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  rw [eq r hr]
  ring

theorem legacy_ell_limit_from_mass_and_BF {R γ lam h μ α β:ℝ} {D F p V φ m:ℝ→ℝ}
    (mp:0<μ)
    (X:Tendsto (fun r=>scaledValue φ r-α*Real.log (r/μ)) atTop (𝓝 β))
    (N:Tendsto (scaledNormal φ p) atTop (𝓝 α))
    (D1:Tendsto D atTop (𝓝 1))
    (M:Tendsto (fun r=>m r/r) atTop (𝓝 0))
    (F0:∀r>R,F r=r^2-1-2*m r/r)
    (V0:∀r>R,V r= -(9/8)*φ r^2+h/4*φ r^4):
    Tendsto (fun r=>ellR r (D r) (legacyArealSpeed D F r) (legacyArealRedshift γ D F p V r) lam)
      atTop (𝓝 (lam+2)):=by
  obtain ⟨P1,P2⟩:=strong_BF_amplitude_rates mp X N
  have f1:=legacy_blackening_scaled_limit ((eventually_gt_atTop R).mono F0) M
  have φ1:=scaled_decay_unweighted P1
  have p1:=scaled_decay_unweighted P2
  have V1:=legacy_quartic_potential_scaled_zero V0 φ1
  have E:=D1.mul (((M.const_mul 6).const_add (lam+2)).sub (V1.const_mul (2*γ)) |>.add
    ((f1.mul (p1.pow 2)).const_mul γ))
  simp only [mul_zero,zero_mul,add_zero,zero_pow (by norm_num:2≠0),sub_zero,one_mul] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r hr rp
  have Z:=legacy_ell_mass_identity (γ:=γ) (lam:=lam) (D:=D) (F:=F) (p:=p) (V:=V) (m:=m) rp.ne' (F0 r hr)
  rw [Z]
  ring

#print axioms legacy_ell_limit_from_mass_and_BF
end AdS4CFT3.Scalar.Thermal.Homogeneous
