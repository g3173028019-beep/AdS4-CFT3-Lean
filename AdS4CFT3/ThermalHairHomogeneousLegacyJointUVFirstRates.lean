import AdS4CFT3.ThermalHairHomogeneousLegacyMovingJointUV
import AdS4CFT3.ThermalHairPolarUVRealInputs

/-! # Joint ordinary physical UV first rates for the incoming-source transport

The actual compact polar coordinates used for spectral
coercivity also control the ordinary normalized geometry
of the physical five-field UV ODE. In particular
r(d−1), r(S/r²−1), r(Z/r−2), rφ and r²φ_r→0 jointly;
the exact redshift formula is recovered from the finite
e=rZ−2S coordinate. The lapse estimate supplies the
stronger inverse-radius factor. This is the true joint
background input for the UV transport, rather than merely
a fixed-background first-rate assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

structure MovingQuarticUVFirstRates (b:ℝ) (P:ℝ→PhysicalWeylProblem) (φ:QBFArealChart→ℝ):Prop where
  lapse : Tendsto (fun w=>movingPhysicalRadius P w*((P w.1).d (movingPhysicalRadius P w)-1))
    (𝓝 b ×ˢ atTop) (𝓝 0)
  speed : Tendsto (fun w=>movingPhysicalRadius P w*((P w.1).s (movingPhysicalRadius P w)/(movingPhysicalRadius P w)^2-1))
    (𝓝 b ×ˢ atTop) (𝓝 0)
  redshift : Tendsto (fun w=>movingPhysicalRadius P w*((P w.1).Z (movingPhysicalRadius P w)/movingPhysicalRadius P w-2))
    (𝓝 b ×ˢ atTop) (𝓝 0)
  scalar : Tendsto (fun w=>movingPhysicalRadius P w*φ (w.1,movingPhysicalRadius P w)) (𝓝 b ×ˢ atTop) (𝓝 0)
  slope : Tendsto (fun w=>(movingPhysicalRadius P w)^2*(P w.1).p (movingPhysicalRadius P w))
    (𝓝 b ×ˢ atTop) (𝓝 0)

theorem original_quartic_moving_UV_first_rates
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    MovingQuarticUVFirstRates b (movingLegacyQuartic R γ lam μ h m χ φ) φ:=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let l:Filter (ℝ×ℝ):=𝓝 b ×ˢ atTop
  let r:=movingPhysicalRadius A
  let x:=movingZeroAngleCoordinates A
  let Δ:=δ ∘ (Prod.fst:ℝ×ℝ→ℝ)
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) l (𝓝 b):=tendsto_fst
  have RT:Tendsto r l atTop:=moving_physical_radius_joint_UV Rc
  have Y:Tendsto Δ l (𝓝 0):=D.comp fr
  have rp:∀ᶠ w in l,0<r w:=RT.eventually (eventually_gt_atTop 0)
  have rr0:Tendsto (fun w=>(r w)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp RT
  have hr:∀ᶠ w in l,R w.1<r w:=by
    filter_upwards [(tendsto_snd:Tendsto (Prod.snd:ℝ×ℝ→ℝ) l atTop).eventually (eventually_gt_atTop 0)] with w ht
    change R w.1<R w.1+w.2
    linarith
  have H:=original_quartic_moving_UV_from_envelope (lam:=lam) (μ:=μ) gp hp Rc D E
  have J:=tendsto_pi_nhds.mp H.coordinates
  have e:Tendsto (fun w=>x w 2) l (𝓝 2):=by
    have j:=J 2
    change Tendsto (fun w=>x w 2) l (𝓝 ((0:ℝ)+2)) at j
    simpa using j
  have p0:Tendsto (fun w=>x w 3) l (𝓝 0):=J 3
  have fW:Tendsto (fun w=>r w^(3/8:ℝ)*(r w*φ (w.1,r w))) l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [fr.eventually E,hr,rp] with w H rw pr
    have e:r w^(3/8:ℝ)*(r w*φ (w.1,r w))=r w^(11/8:ℝ)*φ (w.1,r w):=by
      calc _=(r w^(3/8:ℝ)*r w^(1:ℝ))*φ (w.1,r w):=by rw [Real.rpow_one];ring
        _=_:=by rw [←Real.rpow_add pr];norm_num
    rw [e]
    exact H.valueStrong _ rw
  have f0:=joint_BF_weight_to_unweighted RT (by norm_num:0<(3/8:ℝ)) fW
  have d0:Tendsto (fun w=>r w*(x w 0-1)) l (𝓝 0):=by
    have B:Tendsto (fun w=>γ*(Δ w)^2/2*(r w)⁻¹) l (𝓝 0):=by
      simpa using (((Y.pow 2).const_mul γ).div_const 2).mul rr0
    apply tendsto_zero_of_eventually_abs_bound B
    filter_upwards [fr.eventually E,hr,rp] with w E0 rw pr
    have H:=original_quartic_lapse_uniform_estimate E0.onShell gp E0.lapseUV E0.grad _ rw
    change 0≤1-x w 0∧1-x w 0≤γ*(Δ w)^2/(2*r w^2) at H
    rw [abs_mul,abs_of_pos pr,show |x w 0-1|=1-x w 0 by rw [abs_sub_comm,abs_of_nonneg H.1]]
    calc _≤r w*(γ*(Δ w)^2/(2*r w^2)):=mul_le_mul_of_nonneg_left H.2 pr.le
      _=_:=by field_simp [pr.ne'] <;> ring
  have fd:Tendsto (fun w=>r w*(x w 1-x w 0)) l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound (show Tendsto (fun w=>max 3 (3*h)*(r w)⁻¹) l (𝓝 0) by simpa using rr0.const_mul (max 3 (3*h)))
    filter_upwards [H.transverseF,rp] with w K pr
    rw [abs_mul,abs_of_pos pr]
    change |x w 1-x w 0| ≤ max 3 (3*h)*(r w)⁻¹^2 at K
    calc _≤r w*(max 3 (3*h)*(r w)⁻¹^2):=mul_le_mul_of_nonneg_left K pr.le
      _=_:=by field_simp [pr.ne'] <;> ring
  have F0:Tendsto (fun w=>r w*(x w 1-1)) l (𝓝 0):=by
    apply (show Tendsto (fun w=>r w*(x w 1-x w 0)+r w*(x w 0-1)) l (𝓝 0) by simpa using fd.add d0).congr'
    exact Eventually.of_forall fun _=>by ring
  have Z0:Tendsto (fun w=>r w*((A w.1).Z (r w)/r w-2)) l (𝓝 0):=by
    apply (show Tendsto (fun w=>x w 2*(r w)⁻¹+2*(r w*(x w 1-1))) l (𝓝 0) by
      simpa using (e.mul rr0).add (F0.const_mul 2)).congr'
    filter_upwards [rp] with w pr
    change (r w*(A w.1).Z (r w)-2*(A w.1).s (r w)+0*(A w.1).d (r w))*(r w)⁻¹+
      2*(r w*((A w.1).s (r w)/(r w)^2-1))=_
    field_simp [pr.ne'] <;> ring
  exact ⟨d0,F0,Z0,f0,p0⟩

#print axioms original_quartic_moving_UV_first_rates
end AdS4CFT3.Scalar.Thermal.Homogeneous

