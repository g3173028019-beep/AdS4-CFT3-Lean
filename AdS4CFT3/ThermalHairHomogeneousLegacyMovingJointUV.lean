import AdS4CFT3.ThermalHairHomogeneousLegacyJointUVReadout
import AdS4CFT3.ThermalHairPolarDynamicFamilyJointAngularPhysicalEnds

/-! # Genuine moving quartic UV geometry from uniform original weighted profiles

All limits below are joint in the background parameter and
actual moving exterior distance. The family data consist of
the true old on-shell areal equilibria, individual lapse
normalization and one common weighted small-hair envelope.
The latter is supplied by the genuine compact quotient
profile estimates. No separate joint UV geometric rates
are taken as hypotheses.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

theorem tendsto_zero_of_eventually_abs_bound {X:Type*} {l:Filter X} {h δ:X→ℝ}
    (D:Tendsto δ l (𝓝 0)) (H:∀ᶠ x in l,|h x|≤δ x):
    Tendsto h l (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) (by simpa only [Real.norm_eq_abs] using H) D

def movingLegacyQuartic (R:ℝ→ℝ) (γ lam μ h:ℝ) (m χ φ:QBFArealChart→ℝ) (s:ℝ):PhysicalWeylProblem:=
  legacyQuarticProblem (R s) γ lam μ s h m χ φ

structure ActualQuarticWeightedEnvelope (R:ℝ→ℝ) (γ h:ℝ)
    (m χ φ mom:QBFArealChart→ℝ) (s δ:ℝ):Prop where
  onShell : QBFArealEquilibria (R s) γ s (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom
  lapseUV : Tendsto (qBFMetricLapse χ s) atTop (𝓝 1)
  mass : ∀r>R s,|m (s,r)/r|≤δ
  grad : ∀r>R s,|r^2*deriv (qBFFamilySlice φ s) r|≤δ
  valueStrong : ∀r>R s,|r^(11/8:ℝ)*φ (s,r)|≤δ
  gradStrong : ∀r>R s,|r^(3/8:ℝ)*(r^2*deriv (qBFFamilySlice φ s) r)|≤δ
  forceStrong : ∀r>R s,|r^(3/8:ℝ)*(r*qBFQuarticForce h (φ (s,r)))|≤δ

structure MovingQuarticJointUV (b:ℝ) (P:ℝ→PhysicalWeylProblem) (C:ℝ):Prop where
  coordinates : Tendsto (movingZeroAngleCoordinates P) (𝓝 b ×ˢ atTop) (𝓝 (uvOrigin 0))
  transverseF : ∀ᶠ w:ℝ×ℝ in 𝓝 b ×ˢ atTop,
    |movingZeroAngleCoordinates P w 1-movingZeroAngleCoordinates P w 0|≤C*movingZeroAngleCoordinates P w 5
  transverseM : ∀ᶠ w:ℝ×ℝ in 𝓝 b ×ˢ atTop,
    |movingZeroAngleCoordinates P w 6+9/4|≤C*movingZeroAngleCoordinates P w 5
  cubicP : Tendsto (fun w=>movingPhysicalRadius P w*(movingZeroAngleCoordinates P w 3)^3)
    (𝓝 b ×ˢ atTop) (𝓝 0)
  cubicPQ : Tendsto (fun w=>movingPhysicalRadius P w*(movingZeroAngleCoordinates P w 3)^2*movingZeroAngleCoordinates P w 4)
    (𝓝 b ×ˢ atTop) (𝓝 0)

theorem original_quartic_moving_UV_from_envelope
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    MovingQuarticJointUV b (movingLegacyQuartic R γ lam μ h m χ φ) (max 3 (3*h)):=by
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  let l:Filter (ℝ×ℝ):=𝓝 b ×ˢ atTop
  let r:=movingPhysicalRadius A
  let x:=movingZeroAngleCoordinates A
  let f:=fun w:ℝ×ℝ=>φ (w.1,r w)
  let M:=fun w:ℝ×ℝ=>m (w.1,r w)/r w
  let Δ:=δ ∘ (Prod.fst:ℝ×ℝ→ℝ)
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) l (𝓝 b):=tendsto_fst
  have RT:Tendsto r l atTop:=moving_physical_radius_joint_UV Rc
  have Y:Tendsto Δ l (𝓝 0):=D.comp fr
  have hr:∀ᶠ w in l,R w.1<r w:=by
    filter_upwards [(tendsto_snd:Tendsto (Prod.snd:ℝ×ℝ→ℝ) l atTop).eventually (eventually_gt_atTop 0)] with w ht
    change R w.1<R w.1+w.2
    linarith
  have rp:∀ᶠ w in l,1≤r w:=RT.eventually (eventually_ge_atTop 1)
  have NE:=fr.eventually E
  have m0:Tendsto M l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.mass _ rw
  have pW:Tendsto (fun w=>r w^(3/8:ℝ)*x w 3) l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.gradStrong _ rw
  have qW:Tendsto (fun w=>r w^(3/8:ℝ)*x w 4) l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr] with w H rw
    exact H.forceStrong _ rw
  have fW:Tendsto (fun w=>r w^(3/8:ℝ)*(r w*f w)) l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound Y
    filter_upwards [NE,hr,rp] with w H rw pr
    have eq:r w^(3/8:ℝ)*(r w*f w)=r w^(11/8:ℝ)*f w:=by
      calc
        _=(r w^(3/8:ℝ)*r w^(1:ℝ))*f w:=by rw [Real.rpow_one];ring
        _=_:=by rw [←Real.rpow_add (zero_lt_one.trans_le pr)];norm_num
    rw [eq]
    exact H.valueStrong _ rw
  have p0:=joint_BF_weight_to_unweighted RT (by norm_num:0<(3/8:ℝ)) pW
  have q0:=joint_BF_weight_to_unweighted RT (by norm_num:0<(3/8:ℝ)) qW
  have F0:=joint_BF_weight_to_unweighted RT (by norm_num:0<(3/8:ℝ)) fW
  have rr0:Tendsto (fun w=> (r w)⁻¹) l (𝓝 0):=tendsto_inv_atTop_zero.comp RT
  have ρ0:Tendsto (fun w=>(r w)⁻¹^2) l (𝓝 0):=by simpa using rr0.pow 2
  have f0:Tendsto f l (𝓝 0):=by
    apply (show Tendsto (fun w=>(r w*f w)*(r w)⁻¹) l (𝓝 0) by simpa using F0.mul rr0).congr'
    filter_upwards [rp] with w pr
    field_simp [(zero_lt_one.trans_le pr).ne']
  have Dbound:∀ᶠ w in l,0≤1-x w 0∧1-x w 0≤γ*(Δ w)^2/(2*r w^2):=by
    filter_upwards [NE,hr] with w H rw
    exact original_quartic_lapse_uniform_estimate H.onShell gp H.lapseUV H.grad _ rw
  have d0:Tendsto (fun w=>1-x w 0) l (𝓝 0):=by
    apply tendsto_zero_of_eventually_abs_bound (show Tendsto (fun w=>γ*(Δ w)^2/2) l (𝓝 0) by simpa using ((Y.pow 2).const_mul γ).div_const 2)
    filter_upwards [Dbound,rp] with w H pr
    rw [abs_of_nonneg H.1]
    refine H.2.trans ?_
    have rp:0<r w:=zero_lt_one.trans_le pr
    apply (div_le_iff₀ (by positivity:0<2*r w^2)).mpr
    have S:1≤r w^2:=by nlinarith
    nlinarith [mul_nonneg (mul_nonneg gp (sq_nonneg (Δ w))) (sub_nonneg.mpr S)]
  have d1:Tendsto (fun w=>x w 0) l (𝓝 1):=by
    apply (show Tendsto (fun w=>1-(1-x w 0)) l (𝓝 1) by
      have T:=d0.const_sub (1:ℝ)
      rw [sub_zero] at T
      exact T).congr'
    exact Eventually.of_forall fun _=>by ring
  have Fform:∀ᶠ w in l,x w 1=x w 0*(1-(1+2*M w)*(r w)⁻¹^2):=by
    filter_upwards [rp] with w pr
    have E:=(original_quartic_normalized_geometry (R w.1) γ lam μ w.1 h m χ φ (zero_lt_one.trans_le pr).ne').1
    change (legacyQuarticProblem (R w.1) γ lam μ w.1 h m χ φ).s (r w)/(r w)^2=
      (legacyQuarticProblem (R w.1) γ lam μ w.1 h m χ φ).d (r w)*(1-(1+2*(m (w.1,r w)/r w))*(r w)⁻¹^2)
    rw [show 2*(m (w.1,r w)/r w)=2*m (w.1,r w)/r w by ring]
    exact E
  have F1:Tendsto (fun w=>x w 1) l (𝓝 1):=by
    apply (show Tendsto (fun w=>x w 0*(1-(1+2*M w)*(r w)⁻¹^2)) l (𝓝 1) by
      simpa using d1.mul (tendsto_const_nhds.sub ((((m0.const_mul 2).const_add 1).mul ρ0)))).congr'
    exact Fform.mono (fun _ h=>h.symm)
  have V0:Tendsto (fun w=>r w^2*qBFPotential h (f w)) l (𝓝 0):=by
    apply (show Tendsto (fun w=> -(9/8)*(r w*f w)^2+(h/4)*(r w*f w)^2*(f w)^2) l (𝓝 0) by
      simpa using ((F0.pow 2).const_mul (-(9/8):ℝ)).add ((((F0.pow 2).const_mul (h/4)).mul (f0.pow 2)))).congr'
    exact Eventually.of_forall fun w=>(original_quartic_radial_potential_scaled h (r w) (f w)).symm
  have Lform:∀ᶠ w in l,x w 2=x w 0*(2+6*M w-2*γ*r w^2*qBFPotential h (f w))+γ*(x w 3)^2*x w 1:=by
    filter_upwards [rp,Fform] with w pr Fw
    have E:=(original_quartic_normalized_geometry (R w.1) γ lam μ w.1 h m χ φ (zero_lt_one.trans_le pr).ne').2
    change r w*(A w.1).Z (r w)-2*(A w.1).s (r w)+0*(A w.1).d (r w)=_
    rw [zero_mul,add_zero,Fw]
    change r w*(A w.1).Z (r w)-2*(A w.1).s (r w)=
      (A w.1).d (r w)*(2+6*(m (w.1,r w)/r w)-2*γ*r w^2*qBFPotential h (φ (w.1,r w)))+
        γ*(r w^2*(A w.1).p (r w))^2*((A w.1).d (r w)*(1-(1+2*(m (w.1,r w)/r w))*(r w)⁻¹^2))
    rw [show 6*(m (w.1,r w)/r w)=6*m (w.1,r w)/r w by ring,show 2*(m (w.1,r w)/r w)=2*m (w.1,r w)/r w by ring]
    exact E
  have L1:Tendsto (fun w=>x w 2) l (𝓝 2):=by
    apply (show Tendsto (fun w=>x w 0*(2+6*M w-(2*γ)*(r w^2*qBFPotential h (f w)))+γ*(x w 3)^2*x w 1) l (𝓝 2) by
      simpa using (d1.mul (((m0.const_mul 6).const_add 2).sub (V0.const_mul (2*γ)))).add (((p0.pow 2).const_mul γ).mul F1)).congr'
    filter_upwards [Lform] with w H
    rw [H]
    ring
  have mass0:Tendsto (fun w=>x w 6) l (𝓝 (-(9/4):ℝ)):=by
    change Tendsto (fun w=>qBFQuarticCurvature h (f w)) l (𝓝 (-(9/4):ℝ))
    simpa [qBFQuarticCurvature] using ((f0.pow 2).const_mul (3*h)).const_add (-(9/4):ℝ)
  have U:Tendsto x l (𝓝 (uvOrigin 0)):=by
    apply tendsto_pi_nhds.mpr
    intro i; fin_cases i
    · exact d1
    · exact F1
    · change Tendsto (fun w=>x w 2) l (𝓝 ((0:ℝ)+2))
      simpa using L1
    · exact p0
    · exact q0
    · exact ρ0
    · exact mass0
  have Tm:∀ᶠ w in l,|M w|≤1:=by
    have B:=m0.norm.eventually (Iio_mem_nhds (by norm_num:‖(0:ℝ)‖<1))
    filter_upwards [B] with w H
    simpa only [Real.norm_eq_abs] using H.le
  have Tf:∀ᶠ w in l,|r w*f w|≤1:=by
    have B:=F0.norm.eventually (Iio_mem_nhds (by norm_num:‖(0:ℝ)‖<1))
    filter_upwards [B] with w H
    simpa only [Real.norm_eq_abs] using H.le
  have T:∀ᶠ w in l,|x w 1-x w 0|≤3*x w 5∧ |x w 6+9/4|≤3*h*x w 5:=by
    filter_upwards [rp,Dbound,Tm,Tf] with w pr H M1 f1
    have D1:x w 0≤1:=by linarith [H.1]
    exact original_quartic_UV_transverse_controls m χ φ (zero_lt_one.trans_le pr) hp D1 M1 f1
  have C0:∀w,0≤x w 5:=fun _=>sq_nonneg _
  obtain ⟨P3,P2Q⟩:=joint_BF_weighted_cubic RT pW qW
  exact ⟨U,T.mono (fun w h=>h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (C0 w))),
    T.mono (fun w h=>h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (C0 w))),P3,P2Q⟩

#print axioms original_quartic_moving_UV_from_envelope
end AdS4CFT3.Scalar.Thermal.Homogeneous

