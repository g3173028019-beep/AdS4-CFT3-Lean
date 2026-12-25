import AdS4CFT3.ThermalHairPolarUVCutoffTrace
import AdS4CFT3.ThermalHairPolarUVInducedNormalJets

/-!
# Curvature and extrinsic normal remainders in the Hamiltonian trace

The background principal curvatures themselves tend to one, but the
difference is multiplied by a potentially growing Brown–York derivative.
Here both factors are controlled to the necessary subleading order.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

theorem principal_curvature_slots {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1))) :
    Tendsto (cutoffKs D S) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)^2*(2-2*cutoffKs D S r)) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)^2*(2*(2-cutoffKt D S r-cutoffKs D S r))) atTop (𝓝 0) := by
  have rwL:Tendsto (fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  have k:Tendsto (cutoffKs D S) atTop (𝓝 1):=by
    change Tendsto (fun r : ℝ=>((r:ℂ)*(radialWeight D S r:ℂ))⁻¹) atTop (𝓝 1)
    simpa only [inv_one] using rwL.inv₀ one_ne_zero
  have o:Tendsto (fun r : ℝ=>(S r:ℂ)/(D r:ℂ)-(r:ℂ)^2) atTop (𝓝 (-1)):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1:ℝ)).comp O
  have b:Tendsto (fun r : ℝ=>(r:ℂ)^2*(cutoffKs D S r-1)) atTop (𝓝 (-(1/2):ℂ)):=by
    apply (show Tendsto (fun r : ℝ=>((S r:ℂ)/(D r:ℂ)-(r:ℂ)^2)/(cutoffKs D S r+1)) atTop (𝓝 (-(1/2):ℂ)) by
      convert o.div (k.add_const 1) (by norm_num) using 1 <;> norm_num).congr'
    filter_upwards [eventually_gt_atTop R,(k.add_const 1).eventually_ne (by norm_num : (1:ℂ)+1≠0)] with r er n
    have rw:=(radial_weight_jet A er)
    have q:(radialWeight D S r:ℂ)^2=(D r:ℂ)/(S r:ℂ):=by exact_mod_cast rw.2.1
    have n':cutoffKs D S r+1≠0:=n
    apply (div_eq_iff n').mpr
    dsimp only [cutoffKs]
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne',Complex.ofReal_ne_zero.mpr rw.1.ne',Complex.ofReal_ne_zero.mpr (A.lapse r er).ne']
    field_simp [Complex.ofReal_ne_zero.mpr (A.speed r er).ne'] at q
    linear_combination (norm:=ring) q
  have T:Tendsto (fun r : ℝ=>(r:ℂ)^2*(2-2*cutoffKs D S r)) atTop (𝓝 1):=by
    apply (show Tendsto (fun r : ℝ=> (-2:ℂ)*((r:ℂ)^2*(cutoffKs D S r-1))) atTop (𝓝 1) by
      convert b.const_mul (-2:ℂ) using 1 <;> norm_num).congr'
    filter_upwards with r;ring
  refine ⟨k,T,?_⟩
  apply (show Tendsto (fun r : ℝ=>2*(((r:ℂ)^2*(2-2*cutoffKs D S r))-(r:ℂ)^2*cutoffAnisotropy D S r-1)) atTop (𝓝 0) by
    simpa only [sub_zero,sub_self,mul_zero] using (((T.sub (canonical_anisotropy A F O)).sub_const 1).const_mul (2:ℂ))).congr'
  filter_upwards [eventually_gt_atTop R] with r er
  dsimp only [cutoffKs,cutoffKt,cutoffAnisotropy,Codazzi.backgroundDifference]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne',Complex.ofReal_ne_zero.mpr (radial_weight_jet A er).1.ne'] <;> ring

theorem induced_extrinsic_jets {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    {z m h : ℂ} {w : ℝ→Vec} {ξ t L : ℝ→ℂ} (W : ∀r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (M : MetricNormals w z m h) (X : RadialGauge R D S (fun r=>w r 0) ξ h)
    (G : SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L) :
    let p:=boundaryTime D S z (fun r=>w r 0) ξ t;let c:=boundarySize lam (fun r=>w r 2) ξ L
    Tendsto (fun r : ℝ=>(r:ℂ)*timeExtrinsic D S p r) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*sizeExtrinsic D S c r) atTop (𝓝 0) := by
  let p:=boundaryTime D S z (fun r=>w r 0) ξ t;let c:=boundarySize lam (fun r=>w r 2) ξ L
  have rwL:Tendsto (fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  have df:Tendsto (fun r : ℝ=>(r:ℂ)^2*((deriv (timeSlope D S) r:ℝ):ℂ)) atTop (𝓝 (-2)):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-2:ℝ)).comp (time_slope_derivative_limit A F P PP)
  have rf:Tendsto (fun r : ℝ=>(r:ℂ)*(timeSlope D S r:ℂ)) atTop (𝓝 2):=by
    simpa only [timeSlope,Complex.ofReal_div,mul_div_assoc] using (redshift_first F).2.value
  have M0:=metric_derivative_readout A F Z W M
  have G0:=surface_drives A F X.tip M.mixed
  have Tp:=radius_loss (k:=2) G0.1;have Lp:=radius_loss (k:=2) (radius_loss (k:=3) G0.2)
  have pp:Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv p r) atTop (𝓝 0):=by
    have J:=(((M0.1.add (df.mul X.tip)).add (rf.mul X.velocity)).add (Tp.const_mul (2*z)))
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv (fun u=>w u 0) r+((r:ℂ)^2*((deriv (timeSlope D S) r:ℝ):ℂ))*ξ r+
      ((r:ℂ)*(timeSlope D S r:ℂ))*((r:ℂ)*deriv ξ r)+(2*z)*((r:ℂ)^2*timeDrive S z ξ (fun u=>w u 1) r)) atTop (𝓝 0) by
      convert J using 1 <;> ring).congr'
    filter_upwards [eventually_gt_atTop R] with r er
    dsimp only [p];rw [induced_time_jet A er (P r er) (PP r er) G X (hasDerivAt_pi.mp (W r er) 0).differentiableAt,(G.timeJet r er).deriv];ring
  have cp:Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv c r) atTop (𝓝 0):=by
    have J:=(((M0.2.sub X.velocity).add X.tip).add ((Lp.const_mul (lam:ℂ)).div_const 2))
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv (fun u=>w u 2) r-(r:ℂ)*deriv ξ r+ξ r+
      (lam:ℂ)*((r:ℂ)^2*angleDrive D S ξ r)/2) atTop (𝓝 0) by convert J using 1 <;> ring).congr'
    filter_upwards [eventually_gt_atTop R] with r er
    dsimp only [c];rw [induced_size_jet G X er (A.radius.trans er).ne' (hasDerivAt_pi.mp (W r er) 2).differentiableAt,(G.angleJet r er).deriv]
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne'] <;> ring
  dsimp only;constructor
  · apply (show Tendsto (fun r : ℝ=> -((r:ℂ)^2*deriv p r)/(2*((r:ℂ)*(radialWeight D S r:ℂ)))) atTop (𝓝 0) by
      simpa [Pi.div_def] using pp.neg.div (rwL.const_mul 2) (by norm_num)).congr'
    filter_upwards [eventually_gt_atTop R] with r er
    dsimp only [timeExtrinsic];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne',Complex.ofReal_ne_zero.mpr (radial_weight_jet A er).1.ne'] <;> ring
  · apply (show Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv c r/((r:ℂ)*(radialWeight D S r:ℂ))) atTop (𝓝 0) by
      simpa [Pi.div_def] using cp.div rwL one_ne_zero).congr'
    filter_upwards [eventually_gt_atTop R] with r er
    dsimp only [sizeExtrinsic];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans er).ne',Complex.ofReal_ne_zero.mpr (radial_weight_jet A er).1.ne'] <;> ring

#print axioms principal_curvature_slots
#print axioms induced_extrinsic_jets
end AdS4CFT3.Scalar.Thermal.Polar.UV

