import AdS4CFT3.DiskQESCovariantCoupledCircularFlux

/-! # Local normalizable rim condition from a rescaled Euler equation

Both covariant normal divergences use physical momenta U/t²,
V/t². Multiplying by t² gives U_t−2U/t+V_φ equal to the
rescaled source. At the UV rim, if the rescaled jets are
genuinely locally C¹, vanish around the circle, and the
rescaled source tends to zero, the right limit forces the
linear radial coefficient U_t(0,φ)=0. This result uses only
local regularity at the rim and therefore allows the
coordinate pole at the opposite axial endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem covariant_local_chart_radial_derivative {J : ℝ×ℝ→ℝ} {t φ : ℝ}
    (C : DifferentiableAt ℝ J (t,φ)):
    HasDerivAt (fun s=>J (s,φ)) (compactChartPartialR J (t,φ)) t :=
  C.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t φ))

theorem covariant_local_chart_angular_derivative {J : ℝ×ℝ→ℝ} {t φ : ℝ}
    (C : DifferentiableAt ℝ J (t,φ)):
    HasDerivAt (fun η=>J (t,η)) (compactChartPartialA J (t,φ)) φ :=
  C.hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_const φ t).prodMk (hasDerivAt_id' φ))

theorem covariant_local_rescaled_divergence {J K : ℝ×ℝ→ℝ} {t φ : ℝ} (T : 0<t)
    (CJ : DifferentiableAt ℝ J (t,φ)) (CK : DifferentiableAt ℝ K (t,φ)):
    t^2*(deriv (fun s=>J (s,φ)/s^2) t+deriv (fun η=>K (t,η)/t^2) φ)=
      compactChartPartialR J (t,φ)-2*J (t,φ)/t+compactChartPartialA K (t,φ) := by
  have D:=covariant_local_chart_radial_derivative CJ
  have E:=covariant_local_chart_angular_derivative CK
  have P:HasDerivAt (fun s:ℝ=>s^2) (2*t) t:=by
    simpa only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one] using (hasDerivAt_id' t).fun_pow 2
  have A:=D.div P (pow_ne_zero 2 T.ne')
  have B:=E.div_const (t^2)
  have A0: deriv (fun s=>J (s,φ)/s^2) t=(compactChartPartialR J (t,φ)*t^2-J (t,φ)*(2*t))/(t^2)^2:=A.deriv
  rw [A0,B.deriv]
  field_simp [T.ne'] <;> ring

theorem covariant_local_rim_rescaled_derivative_zero {J K : ℝ×ℝ→ℝ} (φ : ℝ)
    (CJ : ContDiffAt ℝ 1 J (0,φ)) (CK : ContDiffAt ℝ 1 K (0,φ))
    (J0 : J (0,φ)=0) (K0 : ∀η,K (0,η)=0)
    {F : ℝ→ℝ} (F0 : Tendsto F (𝓝[>] 0) (𝓝 0))
    (E : ∀ᶠt in 𝓝[>] (0:ℝ),
      compactChartPartialR J (t,φ)-2*J (t,φ)/t+compactChartPartialA K (t,φ)=F t):
    compactChartPartialR J (0,φ)=0 := by
  let d:=compactChartPartialR J (0,φ)
  have A:=covariant_local_chart_radial_derivative (CJ.differentiableAt (by decide))
  have D:Tendsto (fun t=>J (t,φ)/t) (𝓝[>] (0:ℝ)) (𝓝 d):=by
    have B:=A.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    rw [slope_fun_def_field] at B
    simpa only [J0,sub_zero] using B
  have CJ0:ContinuousAt (compactChartPartialR J) (0,φ):=
    (CJ.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have CK0:ContinuousAt (compactChartPartialA K) (0,φ):=
    (CK.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have Z0:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have J1:Tendsto (fun t=>compactChartPartialR J (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 d):=
    (ContinuousAt.comp (f:=fun t:ℝ=>(t,φ)) CJ0 Z0).tendsto.mono_left nhdsWithin_le_nhds
  have K1:compactChartPartialA K (0,φ)=0:=by
    have B:=covariant_local_chart_angular_derivative (CK.differentiableAt (by decide))
    have X:(fun η=>K (0,η))=(fun _=>0):=funext K0
    have E:= B.deriv
    rw [X,deriv_const] at E
    exact E.symm
  have K2:Tendsto (fun t=>compactChartPartialA K (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have W: Tendsto (fun t=>compactChartPartialA K (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 (compactChartPartialA K (0,φ))):=
      (ContinuousAt.comp (f:=fun t:ℝ=>(t,φ)) CK0 Z0).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [K1] using W
  have Z:Tendsto (fun t:ℝ=>compactChartPartialR J (t,φ)-2*J (t,φ)/t+compactChartPartialA K (t,φ))
      (𝓝[>] 0) (𝓝 (d-2*d+0)):=
    ((J1.sub (D.const_mul 2)).add K2).congr fun t=>by ring
  have Y:=tendsto_nhds_unique (Z.congr' E) F0
  change d=0
  linarith only [Y]

#print axioms covariant_local_rescaled_divergence
#print axioms covariant_local_rim_rescaled_derivative_zero
end AdS4CFT3.DiskQES.Covariant
