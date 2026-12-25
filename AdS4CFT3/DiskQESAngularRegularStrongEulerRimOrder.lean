import AdS4CFT3.DiskQESAngularRegularRimRescaledMomenta
import AdS4CFT3.DiskQESAngularRegularStrongEulerOptimum

/-! # Actual regular strong QES forces the normalizable radial rim order

Writing U=t²J and V=t²K, the interior Euler equation is
U_t−2U/t+V_φ=ε t²F. The regular finite-energy inverse already
has R(0,φ)=A(0,φ)=0. Thus U(0,φ)=V(0,φ)=0, and V_φ(0,φ)=0.
For continuous F and smooth U,V the right rim limit gives
−U_t(0,φ)=0. The exact smooth normalization tends to one,
so U_t(0,φ)=R_t(0,φ). This derives the missing linear-rim
coefficient's vanishing from the actual Euler equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_rescaled_euler_rim_derivative_zero {U V F : ℝ×ℝ→ℝ}
    (CU : ContDiff ℝ 1 U) (CV : ContDiff ℝ 1 V) (CF : Continuous F)
    (UZ : ∀φ,U (0,φ)=0) (VZ : ∀φ,V (0,φ)=0)
    (eps φ : ℝ) (L : ∀t∈Ioo (0:ℝ) (1/4),
      compactChartPartialR U (t,φ)-2*U (t,φ)/t+compactChartPartialA V (t,φ)=eps*t^2*F (t,φ)):
    compactChartPartialR U (0,φ)=0 := by
  let d:=compactChartPartialR U (0,φ)
  have A:=actual_chart_radial_hasDerivAt CU 0 φ
  have D:Tendsto (fun t=>U (t,φ)/t) (𝓝[>] (0:ℝ)) (𝓝 d):=by
    have B:=A.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    rw [slope_fun_def_field] at B
    simpa only [UZ,sub_zero] using B
  have J:Tendsto (fun t:ℝ=>compactChartPartialR U (t,φ)) (𝓝[>] 0) (𝓝 d):=
    (((actual_chart_partial_continuous_of_c1 CU).1.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have Z:compactChartPartialA V (0,φ)=0:=by
    rw [←actual_chart_angular_partial_of_c1 CV]
    rw [show (fun η=>V (0,η))=fun _=>0 from funext VZ,deriv_const]
  have K:Tendsto (fun t:ℝ=>compactChartPartialA V (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    have L:Tendsto (fun t:ℝ=>compactChartPartialA V (t,φ)) (𝓝[>] 0) (𝓝 (compactChartPartialA V (0,φ))):=
      (((actual_chart_partial_continuous_of_c1 CV).2.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa only [Z] using L
  have W0:Tendsto (fun t:ℝ=>eps*t^2*F (t,φ)) (𝓝[>] 0) (𝓝 (eps*0^2*F (0,φ))):=
    ((continuous_const.mul (continuous_id.pow 2)).mul (CF.comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have W:Tendsto (fun t:ℝ=>eps*t^2*F (t,φ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul] using W0
  have E:Tendsto (fun t:ℝ=>compactChartPartialR U (t,φ)-2*U (t,φ)/t+
      compactChartPartialA V (t,φ)) (𝓝[>] 0) (𝓝 (d-2*d+0)):=by
    exact (J.sub (D.const_mul 2)).add K |>.congr fun t=>by ring
  have Y: (fun t:ℝ=>compactChartPartialR U (t,φ)-2*U (t,φ)/t+compactChartPartialA V (t,φ))
      =ᶠ[𝓝[>] 0] fun t:ℝ=>eps*t^2*F (t,φ):=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with s S
    exact L s S
  have Q:=tendsto_nhds_unique (E.congr' Y) W
  change d=0
  linarith only [Q]

theorem actual_regular_rim_rescaled_euler {R A F : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A) (eps φ : ℝ)
    (L : ∀t∈Ioo (0:ℝ) (1/4),
      deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
        deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ))
    {t : ℝ} (T : t∈Ioo (0:ℝ) (1/4)):
    compactChartPartialR (regularRimRescaledRadial R A) (t,φ)-
      2*regularRimRescaledRadial R A (t,φ)/t+
      compactChartPartialA (regularRimRescaledAngular R A) (t,φ)=eps*t^2*F (t,φ) := by
  obtain ⟨CU,CV⟩:=regular_rim_rescaled_momenta_contDiff CR CA
  let U:=regularRimRescaledRadial R A
  let V:=regularRimRescaledAngular R A
  have D:HasDerivAt (fun s=>U (s,φ)) (compactChartPartialR U (t,φ)) t:=
    actual_chart_radial_hasDerivAt (CU.of_le (by decide)) t φ
  have E:HasDerivAt (fun η=>V (t,η)) (compactChartPartialA V (t,φ)) φ:=
    actual_chart_angular_hasDerivAt (CV.of_le (by decide)) t φ
  have D0:HasDerivAt (fun s=>U (s,φ)/s^2)
      ((compactChartPartialR U (t,φ)*t^2-U (t,φ)*(2*t))/(t^2)^2) t:=by
    have P:HasDerivAt (fun s:ℝ=>s^2) (2*t) t:=by
      simpa only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one] using (hasDerivAt_id' t).fun_pow 2
    exact D.div P (pow_ne_zero 2 T.1.ne')
  have PQ:(fun s=>U (s,φ)/s^2)=ᶠ[𝓝 t] (fun s=>regularInverseRadialMomentum R A (s,φ)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
    have B:U (s,φ)=s^2*regularInverseRadialMomentum R A (s,φ):=
      (regular_rim_rescaled_momenta_physical (R:=R) (A:=A) (x:=(s,φ)) S).1
    rw [B]
    field_simp [S.1.ne']
  have J:=D0.congr_of_eventuallyEq PQ.symm
  have A0:t^2*deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t=
    compactChartPartialR U (t,φ)-2*U (t,φ)/t:=by
    rw [J.deriv]
    field_simp [T.1.ne']
  have PQ0:(fun η=>V (t,η)/t^2)=(fun η=>regularInverseAngularMomentum R A (t,η)):=by
    funext η
    have B:V (t,η)=t^2*regularInverseAngularMomentum R A (t,η):=
      (regular_rim_rescaled_momenta_physical (R:=R) (A:=A) (x:=(t,η)) T).2
    rw [B]
    field_simp [T.1.ne']
  have K:HasDerivAt (fun η=>regularInverseAngularMomentum R A (t,η))
      (compactChartPartialA V (t,φ)/t^2) φ:=by
    rw [←PQ0];exact E.div_const _
  have A1:t^2*deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=
      compactChartPartialA V (t,φ):=by
    rw [K.deriv];field_simp [T.1.ne']
  change compactChartPartialR U (t,φ)-2*U (t,φ)/t+compactChartPartialA V (t,φ)=_
  rw [←A0,←A1,←mul_add,L t T];ring

theorem actual_regular_strong_euler_radial_linear_rim_zero {u : DiskEnergyHilbert} {R A F : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A)
    (CF : Continuous F) (eps φ : ℝ)
    (L : ∀t∈Ioo (0:ℝ) (1/4),
      deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
        deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ)):
    compactChartPartialR R (0,φ)=0 := by
  obtain ⟨CU,CV⟩:=regular_rim_rescaled_momenta_contDiff CR CA
  have RZ:=actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep
  have AZ:=actual_regular_inverse_angular_rim_zero CA.continuous S.angularPeriodic S.angularRep
  have UZ:∀η,regularRimRescaledRadial R A (0,η)=0:=by
    intro η;unfold regularRimRescaledRadial;rw [RZ];simp
  have VZ:∀η,regularRimRescaledAngular R A (0,η)=0:=by
    intro η;unfold regularRimRescaledAngular;rw [AZ];simp
  have Z:=actual_rescaled_euler_rim_derivative_zero (CU.of_le (by decide)) (CV.of_le (by decide)) CF UZ VZ eps φ
    (fun t T=>actual_regular_rim_rescaled_euler CR CA eps φ L T)
  have D:HasDerivAt (fun s=>R (s,φ)) (compactChartPartialR R (0,φ)) 0:=
    actual_chart_radial_hasDerivAt (CR.of_le (by decide)) 0 φ
  have D0:HasDerivAt (fun s=>regularRimRescaledRadial R A (s,φ)) 0 0:=by
    have E:=actual_chart_radial_hasDerivAt (CU.of_le (by decide)) 0 φ
    rwa [Z] at E
  have B:Tendsto (fun t=>R (t,φ)/t) (𝓝[>] (0:ℝ)) (𝓝 (compactChartPartialR R (0,φ))):=by
    have Q:=D.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    rw [slope_fun_def_field] at Q
    simpa only [RZ,sub_zero] using Q
  have E:Tendsto (fun t=>regularRimRescaledRadial R A (t,φ)/t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have Q:=D0.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    rw [slope_fun_def_field] at Q
    simpa only [UZ,sub_zero] using Q
  have W:regularRimGramRoot R A (0,φ)=1:=by unfold regularRimGramRoot ang;rw [RZ,AZ];norm_num
  have C1:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have C0:ContinuousAt (fun t:ℝ=>regularRimGramRoot R A (t,φ)) 0:=
    ContinuousAt.comp (g:=regularRimGramRoot R A) (f:=fun t:ℝ=>(t,φ)) (x:=0)
      (regular_rim_gram_root_contDiffAt CR CA (x:=(0,φ)) (by norm_num)).continuousAt C1
  have F0:Tendsto (fun t:ℝ=>regularRimCollar t*(ang t/regularRimGramRoot R A (t,φ))) (𝓝[>] 0) (𝓝 1):=by
    have L:ContinuousAt (fun t:ℝ=>regularRimCollar t*(ang t/regularRimGramRoot R A (t,φ))) 0:=
      regularRimCollar.continuous.continuousAt.mul ((show Continuous (fun t:ℝ=>ang t) by unfold ang;fun_prop).continuousAt.div C0 (by rw [W];norm_num))
    have Q:=L.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [regular_rim_collar_one (by norm_num : |(0:ℝ)|≤1/4),W,div_one,one_mul,ang,zero_pow (by decide : (2:ℕ)≠0),sub_zero] using Q
  have K:Tendsto (fun t=>regularRimRescaledRadial R A (t,φ)/t) (𝓝[>] (0:ℝ))
      (𝓝 (compactChartPartialR R (0,φ))):=by
    have Q:=F0.mul B
    rw [one_mul] at Q
    exact Q.congr fun t=>by unfold regularRimRescaledRadial;ring
  exact tendsto_nhds_unique K E

#print axioms actual_regular_strong_euler_radial_linear_rim_zero
end AdS4CFT3.DiskQES.Angular
