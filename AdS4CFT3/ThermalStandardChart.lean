import AdS4CFT3.ThermalStandardLimit
import AdS4CFT3.ThermalPolarGeometry

/-! Restore the original strip primary, actual native H² distance and
horocyclic wave at every interior point, and the full polar area element.
No unspecified angular normalization survives the comparison. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

lemma full_polar_mean (xi r:ℝ):
    (∫θ in Ioo (-Real.pi) Real.pi,polarWave xi r θ)=2*(Real.pi:ℂ)*sphericalMode xi r:=by
  let f:=polarWave xi r;have C:Continuous f:=fixed_angle (pWave_con (-(horoExp xi))) r
  have E(x:ℝ):f (-x)=f x:=by simp [f,polarWave,polarDen]
  have S:=intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) f
  simp only[E,neg_zero] at S
  have J:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (C.intervalIntegrable (-Real.pi) 0) (C.intervalIntegrable 0 Real.pi)
  rw[←S] at J
  rw[intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le (show -Real.pi≤Real.pi by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at J
  unfold sphericalMode;change (∫θ in Ioo (-Real.pi) Real.pi,f θ)=2*(Real.pi:ℂ)*((Real.pi:ℂ)⁻¹*∫θ in Ioo (0:ℝ) Real.pi,f θ)
  rw[←J];field_simp[Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

def polarRaw (xi t σ r θ:ℝ):ℂ:=let v:=polarLog r θ;let R:=chartRadius (v,polarX r θ)
  testH xi v*(I*(stripPrimary 2 R (stripZ t σ)-stripPrimary 2 R (stripZ t (-σ))))
lemma polar_raw_angular {r:ℝ}(hr:0≤r)(xi t σ:ℝ):
    (∫θ in Ioo (-Real.pi) Real.pi,polarRaw xi t σ r θ)=
      2*(Real.pi:ℂ)*(stdTest xi (Real.cosh r)*radialJump 2 t σ (Real.cosh r)):=by
  have E(θ:ℝ):polarRaw xi t σ r θ=polarWave xi r θ*radialJump 2 t σ (Real.cosh r):=by
    unfold polarRaw;dsimp only;rw[polar_native_radius hr θ,polar_wave_pullback,show (2:ℝ)=(2:ℕ) by norm_num,stripPrimary_nat,stripPrimary_nat];rfl
  simp_rw[E,integral_mul_const,full_polar_mean,stdTest,max_eq_right (Real.one_le_cosh _),Real.arcosh_cosh hr];ring

def nativePolarRetarded (xi:ℝ)(ω:ℂ)(σ:ℝ):ℂ:=
  ∫t in Ioi (0:ℝ),boostPhase ω t*(∫r in Ioi (0:ℝ),(Real.sinh r:ℂ)*(∫θ in Ioo (-Real.pi) Real.pi,polarRaw xi t σ r θ))
lemma polar_radial_coords (xi t σ:ℝ):
    (∫r in Ioi (0:ℝ),(Real.sinh r:ℂ)*(∫θ in Ioo (-Real.pi) Real.pi,polarRaw xi t σ r θ))=
    (2*(Real.pi:ℂ))*(∫h in Ioi (1:ℝ),stdTest xi h*radialJump 2 t σ h):=by
  let g:=fun h:ℝ=>stdTest xi h*radialJump 2 t σ h
  have imageC:Real.cosh '' Ioi (0:ℝ)=Ioi 1:=by
    ext h;constructor
    · rintro ⟨r,H,rfl⟩;exact Real.one_lt_cosh.mpr (show 0<r from H).ne'
    · intro H;exact ⟨Real.arcosh h,Real.arcosh_pos H,Real.cosh_arcosh (le_of_lt (show 1<h from H))⟩
  have V:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun r _=>(Real.hasDerivAt_cosh r).hasDerivWithinAt) (Real.cosh_injOn.mono Ioi_subset_Ici_self) g
  rw[imageC] at V
  apply Eq.trans _ (congrArg (fun x:ℂ=>2*(Real.pi:ℂ)*x) V.symm)
  rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro r H
  dsimp only;rw[polar_raw_angular (le_of_lt (show 0<r from H)),abs_of_nonneg (Real.sinh_nonneg_iff.mpr (le_of_lt (show 0<r from H))),Complex.real_smul];unfold g;ring

theorem standard_retarded_native {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ:ℝ=>Complex.ofReal (signedPositionNorm (1/2))*(nativePolarRetarded xi ω σ-(Real.pi:ℂ)*(Real.tan (σ/2):ℂ))) (𝓝[<] Real.pi) (𝓝 (green (1/2) xi ω)):=by
  have E(σ:ℝ):nativePolarRetarded xi ω σ=standardStripTransform xi ω σ:=by
    unfold nativePolarRetarded standardStripTransform;simp_rw[polar_radial_coords]
    rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro _ _;dsimp only;ring
  simpa only[E] using standard_retarded_from_strip hω xi

#print axioms standard_retarded_native
end
end AdS4CFT3.Scalar.Thermal
