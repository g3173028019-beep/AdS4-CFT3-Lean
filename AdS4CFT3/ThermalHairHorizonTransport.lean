import AdS4CFT3.ThermalHairCharacteristicRegularity

/-!
# A dynamical first normal jet at the ingoing future horizon

The radial equation on an advanced-time characteristic fixes a
transport equation for the normal slope on the null hypersurface.
We do not substitute r=R into a singular Schwarzschild ODE and do
not assume the second radial derivative stays bounded. Equality of the
two independently computed first normal coefficients of p∂ᵣH forces
the result. The actual surface gravity enters with its geometric
redshift normalization, not through a model damping parameter.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology Interval
noncomputable section

variable {R κh Uh : ℝ} {D F U : ℝ→ℝ} {H V : ℝ→ℝ→ℝ}

/-- κh is the *slope* of DF; the normalized surface gravity is κh/2. -/
structure QCharNormalGeometry (R κh Uh : ℝ) (D F U : ℝ→ℝ) : Prop where
  optical : QArealOpticalEnd R D F
  normal : Tendsto (fun r=>qArealSpeed D F r/(r-R)) (𝓝[>]R) (𝓝 κh)
  potential : Tendsto U (𝓝[>]R) (𝓝 Uh)

structure QCharHorizonData (R v : ℝ) (H V : ℝ→ℝ→ℝ) (h p d q : ℝ) : Prop where
  field : Tendsto (H v) (𝓝[>]R) (𝓝 h)
  slope : Tendsto (deriv (H v)) (𝓝[>]R) (𝓝 p)
  velocity : Tendsto (V v) (𝓝[>]R) (𝓝 d)
  mixed : Tendsto (deriv (V v)) (𝓝[>]R) (𝓝 q)

theorem qChar_horizon_first_jet (G : QCharNormalGeometry R κh Uh D F U) (Y : QCharacteristicWave R D F U H V)
    {v h p d q : ℝ} (B : QCharHorizonData R v H V h p d q) :
    R^2*κh*p=Uh*h-2*R^2*q-2*R*d := by
  have T:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P0:Tendsto (qBFRadialMomentum D F (H v)) (𝓝[>]R) (𝓝 0):=by
    have p0:=((T.pow 2).mul G.optical.tip_zero).mul B.slope
    simp only [mul_zero,zero_mul] at p0
    apply p0.congr'; filter_upwards with r; exact (qRadialMomentum_speed _ _ _ _).symm
  have a:=qBF_horizon_normal_slope (fun r p=>Y.kg v r p) P0
    (((G.potential.mul B.field).sub (((T.pow 2).const_mul 2).mul B.mixed)).sub ((T.const_mul 2).mul B.velocity))
  have b:=((T.pow 2).mul G.normal).mul B.slope
  exact tendsto_nhds_unique (b.congr' (Eventually.of_forall (fun r=>by rw [qRadialMomentum_speed]; ring))) a

variable {h : QBFArealChart→ℝ}

set_option maxHeartbeats 650000 in
lemma qChar_smooth_tip_fields {v : ℝ} (C : ∀ t r,R≤r → ContDiffAt ℝ 2 h (t,r)) :
    QCharHorizonData R v (qBFFamilySlice h) (qBFParamPartial h) (h (v,R))
      (qBFRadPartial h v R) (qBFParamPartial h v R) (qBFMixedCoeff h v R) := by
  have c:=C v R le_rfl
  have n:Tendsto (fun r : ℝ=>(v,r)) (𝓝[>]R) (𝓝 (v,R)):=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ff:ContinuousAt (fun x : QBFArealChart=>qBFRadPartial h x.1 x.2) (v,R):=by
    have k:ContDiffAt ℝ 1 (fderiv ℝ h) (v,R):=c.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0,1):QBFArealChart)).continuous.continuousAt.comp k.continuousAt
  have fld:Tendsto (qBFFamilySlice h v) (𝓝[>]R) (𝓝 (h (v,R))):=(qBFrad_slice_jet (c.differentiableAt (by norm_num))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have vel:Tendsto (qBFParamPartial h v) (𝓝[>]R) (𝓝 (qBFParamPartial h v R)):=(qBFpartial_r_of_s_jet c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fld,?_,vel,?_⟩
  · apply (ff.tendsto.comp n).congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    exact (qBFrad_slice_jet ((C v r (le_of_lt (show R<r from p))).differentiableAt (by norm_num))).deriv.symm
  · apply ((qChar_mixed_cont c).tendsto.comp n).congr'
    filter_upwards [self_mem_nhdsWithin] with r p
    exact (qBFpartial_r_of_s_jet (C v r (le_of_lt (show R<r from p)))).deriv.symm

def qCharTipJet (R : ℝ) (h : QBFArealChart→ℝ) (v : ℝ) := qBFRadPartial h v R+h (v,R)/R
def qCharTipGain (R κh Uh : ℝ) := Uh/(2*R^2)+κh/(2*R)

/-- This jet is R⁻¹∂ᵣ(rH)|_H. Absorbing the area factor removes
the explicit ∂ᵥH forcing from its horizon transport equation. -/
theorem qChar_horizon_transport (G : QCharNormalGeometry R κh Uh D F U)
    (Y : QCharacteristicWave R D F U (qBFFamilySlice h) (qBFParamPartial h))
    (C : ∀ t r,R≤r → ContDiffAt ℝ 2 h (t,r)) (t : ℝ) :
    HasDerivAt (qCharTipJet R h) (qCharTipGain R κh Uh*h (t,R)-κh/2*qCharTipJet R h t) t := by
  have c:=C t R le_rfl
  have j:=qChar_horizon_first_jet G Y (qChar_smooth_tip_fields (v:=t) C)
  apply ((qBFpartial_s_of_r_jet c).fun_add ((qBFparam_slice_jet (c.differentiableAt (by norm_num))).div_const R)).congr_deriv
  unfold qCharTipGain qCharTipJet
  field_simp [G.optical.radius.ne']; linear_combination j

theorem qChar_normal_geometry_of_ekg {g γ χ0 φ0 φr : ℝ} {M χ φ : ℝ→ℝ}
    (A : QArealExterior g γ R M χ φ) (T : QHairyPhysicalTip R χ0 φ0 φr M χ φ) :
    QCharNormalGeometry R (Real.exp (-χ0)*qBFHorizonGradient γ R (qPotential g φ0))
      (qHairyUTip g γ R (Real.exp (-χ0)) φ0 φr)
      (fun r=>Real.exp (-(χ r))) (qAF M) (qHairyU g γ M χ φ) := by
  have E:=qAreal_optical_of_physical_tip A T.lapse T.black T.field T.slope
  exact ⟨E,qBF_horizon_normal_slope (fun _ p=>qHairy_speed_slope_jet A p) E.tip_zero (qHairy_speed_slope_tip A T),
    qHairy_effective_potential_tip A T⟩

#print axioms qChar_horizon_first_jet
#print axioms qChar_horizon_transport
end
end AdS4CFT3.Scalar.Thermal
