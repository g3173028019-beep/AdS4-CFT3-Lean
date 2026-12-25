import AdS4CFT3.ThermalHairPolarOrbitCurvature
import AdS4CFT3.ThermalHairPolarOrderedTipSecond

/-!
# Nonvanishing radial redshift derivative on actual small-hair saddles

The angular Hamiltonian constraint is not reliably solved by dividing by
a spectral denominator. Instead the background Gauss identity gives
(r² Z)′=−2Dr²L for Z=(DS)′/D and L=−3+2γV. Uniform smallness of the
*whole* original scalar profile, not pointwise continuity at a chosen
radius, ensures L<0 on the entire ordered exterior near the bifurcation.
Thus r²Z≥R²(4πT)>0 there, independent of perturbation frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

theorem compact_profile_bound (a : ℝ) (y : QSY) {u : ℝ} (p : u∈Icc (0:ℝ) 1) :
    |qHairField a y.1 u|≤‖qFP‖*‖qRatioP a y‖ := by
  let t:QInterval:=⟨u,p⟩
  have l:|qStatic u|≤‖qFP‖:=qFP.norm_coe_le_norm t
  have d:|qHairH a y.1 u|≤‖qRatioP a y‖:=by
    rw [←qRatioP_eval a y p,show qEvaluate (qRatioP a y) u=(qRatioP a y) t from qEvaluate_apply _ t]
    exact (qRatioP a y).norm_coe_le_norm _
  change |qStatic u*qHairH a y.1 u|≤_
  rw [abs_mul];exact mul_le_mul l d (abs_nonneg _) (norm_nonneg _)

theorem actual_ordered_uniform_scalar_small (g γ : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ a : ℝ in 𝓝 0,∀ r,qTR g γ a<r → |qThermalHessianPhi g γ a r|<ε := by
  have P:=(qThermal_path g γ).self_of_nhds
  have h:=qRatioP_diff P.1.ad P.1.yd
  have z:qRatioP 0 (qTY g γ 0)=0:=by simp [qRatioP]
  have t:Tendsto (fun a=>‖qFP‖*‖qRatioP a (qTY g γ a)‖) (𝓝 0) (𝓝 0):=by
    have k:=h.continuousAt.tendsto.norm.const_mul ‖qFP‖
    simpa only [id_eq,z,norm_zero,mul_zero] using k
  filter_upwards [qThermal_path g γ,t.eventually (Iio_mem_nhds ep)] with a path small
  intro r er
  have u:=qUAR_mem path.1.radius er
  exact (compact_profile_bound a (qTY g γ a) (Ioo_subset_Icc_self u)).trans_lt small

lemma negative_ball (g γ : ℝ) : ∃ ε : ℝ,0<ε ∧ ∀ x : ℝ,|x|<ε → -3+2*γ*qPotential g x<0 := by
  let L:=fun x : ℝ=> -3+2*γ*qPotential g x
  have c:ContinuousAt L 0:=((qPotential_jet g 0).continuousAt.const_mul (2*γ)).const_add (-3)
  have h:L 0<0:=by norm_num [L,qPotential]
  have near:∀ᶠ x in 𝓝 (0:ℝ),L x<0:=c.tendsto.eventually (Iio_mem_nhds h)
  obtain ⟨ε,ep,small⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨ε,ep,fun x p=>?_⟩
  have b:x∈Metric.ball (0:ℝ) ε:=by simpa [Metric.mem_ball,Real.dist_eq] using p
  exact small b

theorem actual_ordered_negative_multiplier (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,∀ r,qTR g γ a<r → qPolarMultiplier g γ (qThermalHessianPhi g γ a) r<0 := by
  obtain ⟨ε,ep,h⟩:=negative_ball g γ
  exact (actual_ordered_uniform_scalar_small g γ ep).mono (fun a H r p=>h _ (H r p))

lemma qOrbit_density_jet {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (p : DifferentiableAt ℝ φ r) (pp : DifferentiableAt ℝ (deriv φ) r) :
    HasDerivAt (fun t=>t^2*qOrbitSlope D S t) (-2*D r*r^2*qPolarMultiplier g γ φ r) r := by
  apply (((hasDerivAt_id' r).fun_pow 2).fun_mul (qOrbit_slope_jet A e p pp)).congr_deriv
  field_simp [(A.radius.trans e).ne'];ring

theorem positive_redshift {g γ R k d p : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) (negative : ∀ r,R<r → qPolarMultiplier g γ φ r<0) :
    StrictMonoOn (fun r=>r^2*qOrbitSlope D S r) (Ioi R) ∧
      ∀ r,R<r → R^2*k≤r^2*qOrbitSlope D S r ∧ 0<qOrbitSlope D S r := by
  have j:=fun r (e : R<r)=>qOrbit_density_jet A e (P r e) (PP r e)
  have M:StrictMonoOn (fun r=>r^2*qOrbitSlope D S r) (Ioi R):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioi R) (fun r e=>(j r e).continuousAt.continuousWithinAt)
    intro r e;have p:=interior_subset e
    rw [(j r p).deriv]
    have d0:=A.lapse r p;have r0:=A.radius.trans p;have l:=negative r p
    have n:=mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) d0) (sq_pos_of_pos r0)) l
    linarith only [n]
  have L:=Polar.lapse_tip A G.optical.tip ph
  have ir:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:Tendsto (fun r=>r^2*qOrbitSlope D S r) (𝓝[>]R) (𝓝 (R^2*k)):=by
    have q:=(ir.pow 2).mul (G.radialTip.add ((L.div G.optical.tip dp.ne').mul G.tip_zero))
    change Tendsto (fun r=>r^2*(deriv S r+(deriv D r/D r)*S r)) _ _
    simpa only [mul_zero,add_zero,Pi.div_apply] using q
  refine ⟨M,?_⟩
  intro r e
  have b:R^2*k≤r^2*qOrbitSlope D S r:=le_of_tendsto h (by
    filter_upwards [Ioo_mem_nhdsGT e] with x ex using (M ex.1 e ex.2).le)
  exact ⟨b,(pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos A.radius) G.optical.nonextreme).trans_le b) (sq_nonneg _))⟩

theorem actual_ordered_positive_redshift (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let S:=qArealSpeed D (qThermalHessianF g γ a)
    ∀ r,R<r → R^2*(4*Real.pi*qMatchedTemperature g γ a)≤r^2*qOrbitSlope D S r ∧ 0<qOrbitSlope D S r := by
  filter_upwards [actual_ordered_shear_geometry g γ,actual_ordered_polar_background g γ,qThermal_path g γ,
    actual_ordered_negative_multiplier g γ] with a G A P neg
  exact (positive_redshift A G (Real.exp_pos _) (fun r e=>P.2.self_of_nhds.scalar r e)
    (fun r e=>P.2.self_of_nhds.scalar₂ r e)
    (qWPV_deriv_limitH (a:=id) (qTY g γ) P.1.radius) neg).2

#print axioms actual_ordered_positive_redshift
end AdS4CFT3.Scalar.Thermal
