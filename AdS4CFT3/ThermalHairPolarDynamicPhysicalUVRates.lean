import AdS4CFT3.ThermalHairPolarDynamicUVPhysicalJets
import AdS4CFT3.ThermalHairPolarDynamicUVBackgroundRates
import AdS4CFT3.ThermalHairPolarDynamicUVSmoothCoefficients

/-!
# Physical quartic Einstein–KG UV inputs for the normalized potential

Derive the exact coordinate convergence and both transverse
O(rho) bounds from the physical background jets, BF source and
response trace, and quartic force/mass. In particular the
logarithmic source is not set to zero on the background merely
to make the corrected potential estimate easier.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Real
open scoped Topology

def physicalCoordinates (d s Z p b M:ℝ→ℝ) (g l:ℝ) (r:ℝ):Coordinates:=
  toCoordinates (physicalPath d s Z p b M g l r)

theorem physical_normalized_data (d s Z p b M:ℝ→ℝ) (g l r:ℝ):
    fromCoordinates g l (physicalCoordinates d s Z p b M g l r)=physicalPath d s Z p b M g l r:=
  from_to_coordinates (physicalPath d s Z p b M g l r)

structure PhysicalUVRates (l:ℝ) (x:ℝ → Coordinates):Prop where
  geometry : Tendsto x atTop (𝓝 (uvOrigin l))
  cubicP : Tendsto (fun r=>r*(x r 3)^3) atTop (𝓝 0)
  cubicPQ : Tendsto (fun r=>r*(x r 3)^2*x r 4) atTop (𝓝 0)
  lapseSpeed : Tendsto (fun r=>r^2*(x r 0-x r 1)) atTop (𝓝 1)
  massCurvature : Tendsto (fun r=>r^2*(x r 6+9/4)) atTop (𝓝 0)

theorem actual_quartic_UV_rates {R g l h μ α β:ℝ}
    {d s Z p b M φ:ℝ→ℝ}
    (G:ConstraintGeometry R (asComplex d) (asComplex s) (asComplex Z)
      (asComplex p) (asComplex b) (asComplex M) g)
    (rp:0<R) (sp:∀r>R,0<s r)
    (force:∀r>R,b r= -(9/4)*φ r+h*(φ r)^3)
    (mass:∀r>R,M r= -(9/4)+3*h*(φ r)^2)
    (mp:0<μ)
    (A:Tendsto (fun r=>scaledValue φ r-α*Real.log (r/μ)) atTop (𝓝 β))
    (B:Tendsto (scaledNormal φ p) atTop (𝓝 α))
    (D:Tendsto d atTop (𝓝 1))
    (F:Tendsto (fun r=>s r/r^2) atTop (𝓝 1))
    (L:Tendsto (fun r=>ellR r (d r) (s r) (Z r) l) atTop (𝓝 (l+2))):
    PhysicalUVRates l (physicalCoordinates d s Z p b M g l):=by
  let q:=physicalPath d s Z p b M g l
  let x:=physicalCoordinates d s Z p b M g l
  obtain ⟨V,P⟩:=strong_BF_amplitude_rates mp A B
  have φr:Tendsto (fun r=>r*φ r) atTop (𝓝 0):=scaled_decay_unweighted V
  have φ0:Tendsto φ atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*φ r)*r⁻¹) atTop (𝓝 0) by
      simpa only [zero_mul,mul_zero] using φr.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have Q:Tendsto (fun r=>r^(3/8:ℝ)*(r*b r)) atTop (𝓝 0):=by
    have H: Tendsto (fun r=> -(9/4)+h*(φ r)^2) atTop (𝓝 (-(9/4):ℝ)):=by
      simpa only [zero_pow (by norm_num:2≠0),mul_zero,add_zero] using
        ((φ0.pow 2).const_mul h).const_add (-(9/4):ℝ)
    apply (show Tendsto (fun r=>(r^(3/8:ℝ)*(r*φ r))*(-(9/4)+h*(φ r)^2)) atTop (𝓝 0) by
      simpa only [zero_mul] using V.mul H).congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [force r hr];ring
  obtain ⟨p3,p2q⟩:=scaled_cubic_decay P Q
  have p0:=scaled_decay_unweighted P
  have q0:=scaled_decay_unweighted Q
  have m0:Tendsto M atTop (𝓝 (-(9/4):ℝ)):=by
    apply (show Tendsto (fun r=> -(9/4)+3*h*(φ r)^2) atTop (𝓝 (-(9/4):ℝ)) by
      simpa using ((φ0.pow 2).const_mul (3*h)).const_add (-(9/4):ℝ)).congr'
    filter_upwards [eventually_gt_atTop R] with r hr;exact (mass r hr).symm
  have Mscaled:Tendsto (fun r=>r^2*(M r+9/4)) atTop (𝓝 0):=by
    apply (quartic_mass_rate h φr).congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [mass r hr]
  have E0:Tendsto (fun r=>E (q r)) atTop (𝓝 2):=by
    apply (show Tendsto (fun r=>ellR r (d r) (s r) (Z r) l-d r*l) atTop (𝓝 2) by
      convert L.sub (D.mul_const l) using 1 <;> ring).congr'
    filter_upwards with r;rfl
  have dj:∀ᶠ r in atTop,HasDerivAt d (g*d r*((q r).P)^2/r^3) r:=by
    filter_upwards [eventually_gt_atTop R] with r hr
    have j:CompactJets q r:=actual_compact_jets G hr (rp.trans hr).ne' (sp r hr).ne'
    apply j.lapse.congr_deriv
    change dDot (q r)/r=_
    dsimp [dDot,q,physicalPath,physicalData]
    field_simp [(rp.trans hr).ne'] <;> ring
  have fj:∀ᶠ r in atTop,HasDerivAt (fun t=>s t/t^2)
      ((E (q r)-g*(s r/r^2)*((q r).P)^2)/r^3) r:=by
    filter_upwards [eventually_gt_atTop R] with r hr
    have j:CompactJets q r:=actual_compact_jets G hr (rp.trans hr).ne' (sp r hr).ne'
    apply j.speed.congr_deriv
    change FDot (q r)/r=_
    dsimp [FDot,q,physicalPath,physicalData]
    field_simp [(rp.trans hr).ne'] <;> ring
  have curvature:=physical_curvature_difference D F p0 E0 dj fj
  have X:Tendsto x atTop (𝓝 (uvOrigin l)):=by
    apply tendsto_pi_nhds.mpr
    intro i;fin_cases i
    · exact D
    · exact F
    · exact L
    · exact p0
    · exact q0
    · simpa [x,physicalCoordinates,physicalPath,physicalData,toCoordinates,uvOrigin] using
        (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
    · exact m0
  exact ⟨X,p3,p2q,curvature,Mscaled⟩

theorem physical_transverse_bounds {l:ℝ} {x:ℝ → Coordinates} (H:PhysicalUVRates l x)
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2):
    (∀ᶠ r in atTop,|x r 1-x r 0|≤2*x r 5) ∧
    (∀ᶠ r in atTop,|x r 6+9/4|≤2*x r 5):=by
  have L:=H.lapseSpeed.norm.eventually (Iio_mem_nhds (by norm_num:‖(1:ℝ)‖<2))
  have M:=H.massCurvature.norm.eventually (Iio_mem_nhds (by norm_num:‖(0:ℝ)‖<2))
  constructor
  · filter_upwards [L,rho,eventually_gt_atTop (0:ℝ)] with r a h rp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r),abs_sub_comm] at a
    rw [h]
    have k:|x r 1-x r 0|≤2/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by nlinarith [a.le])
    convert k using 1 <;> field_simp [rp.ne']
  · filter_upwards [M,rho,eventually_gt_atTop (0:ℝ)] with r a h rp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)] at a
    rw [h]
    have k:|x r 6+9/4|≤2/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by nlinarith [a.le])
    convert k using 1 <;> field_simp [rp.ne']

#print axioms actual_quartic_UV_rates
#print axioms physical_transverse_bounds
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
