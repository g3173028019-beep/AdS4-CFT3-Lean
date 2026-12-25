import AdS4CFT3.DiskQESAngularRegularInverseAngularUVOrder
import AdS4CFT3.DiskQESAngularRegularOptimumUVLeadingCoefficient

/-! # Exact transverse nonlinear UV momentum vanishes at first radial order

The independently derived cubic angular inverse trace yields
K=w A/Γ=O(t), because the physical angular metric weight is
1/[t²(1−t²)] and Γ≥1. There is no missing angular boundary
source. For the C³ regular class the actual Taylor coefficient
also gives lim K/t=A_ttt(0,φ)/6. The boundary momentum
asymptotics are therefore fully consistent in both components.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_inverse_angular_momentum_linear_rim_bound {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 3 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃m≥0,∀t∈Ioo (0:ℝ) (1/2),∀φ,|regularInverseAngularMomentum R A (t,φ)|≤m*t := by
  obtain ⟨m,M,H⟩:=actual_regular_inverse_angular_cubic_bound S CR Z
  refine ⟨2*m,by positivity,?_⟩
  intro t T φ
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans (by norm_num)⟩
  have P:0<ang t:=ang_pos X
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) P)
  have G:1≤gramRoot t (R (t,φ)) (A (t,φ)):=by
    unfold gramRoot
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (K_nonneg X (R (t,φ)) (A (t,φ))))
  unfold regularInverseAngularMomentum angularMomentum
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le G),abs_mul,abs_of_pos W]
  apply (div_le_iff₀ (zero_lt_one.trans_le G)).mpr
  have B:=mul_le_mul_of_nonneg_left (H t (Ioo_subset_Icc_self X) φ) W.le
  have E:angularWeight t*(m*t^3)=m*t/ang t:=by
    unfold angularWeight
    field_simp [P.ne',T.1.ne']
  rw [E] at B
  have V:m*t/ang t≤2*m*t:=by
    apply (div_le_iff₀ P).mpr
    have J:1≤2*ang t:=by
      unfold ang
      nlinarith only [pow_le_pow_left₀ T.1.le T.2.le 2]
    nlinarith only [mul_le_mul_of_nonneg_left J (mul_nonneg M T.1.le)]
  exact B.trans (V.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left G (mul_nonneg (mul_nonneg (by norm_num) M) T.1.le)))

theorem actual_regular_inverse_angular_momentum_rim_zero {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 3 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>regularInverseAngularMomentum R A (t,φ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨m,M,H⟩:=actual_regular_inverse_angular_momentum_linear_rim_bound S CR Z
  have L:Tendsto (fun t:ℝ=>m*t) (𝓝[>] 0) (𝓝 0):=by
    have L0:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using L0.const_mul m
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with t T
  simpa only [Real.norm_eq_abs] using H t T φ

theorem actual_cubic_rim_bound_first_two_jets_zero {f : ℝ→ℝ} (C : ContDiff ℝ 3 f)
    {m : ℝ} (M : 0≤m) (H : ∀t∈Icc (0:ℝ) 1,|f t|≤m*t^3):
    f 0=0 ∧ deriv f 0=0 ∧ iteratedDeriv 2 f 0=0 := by
  have Z:f 0=0:=by
    have B:=H 0 ⟨le_rfl,zero_le_one⟩
    simp only [zero_pow (by decide : (3:ℕ)≠0),mul_zero] at B
    exact abs_eq_zero.mp (le_antisymm B (abs_nonneg _))
  have D:HasDerivAt f (deriv f 0) 0:=(C.differentiable (by norm_num) 0).hasDerivAt
  have A:Tendsto (fun t=>f t/t) (𝓝[>] (0:ℝ)) (𝓝 (deriv f 0)):=by
    have B:=D.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    rw [slope_fun_def_field] at B
    simpa only [Z,sub_zero] using B
  have L:Tendsto (fun t=>f t/t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have P:Tendsto (fun t:ℝ=>m*t^2) (𝓝[>] 0) (𝓝 0):=by
      have W:Tendsto (fun t:ℝ=>m*t^2) (𝓝[>] 0) (𝓝 (m*0^2)):=
        ((continuous_const.mul (continuous_id.pow 2)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using W
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ P
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    rw [Real.norm_eq_abs,abs_div,abs_of_pos T.1]
    apply (div_le_iff₀ T.1).mpr
    exact (H t (Ioo_subset_Icc_self T)).trans_eq (by ring)
  have Z1:=tendsto_nhds_unique A L
  have A2:=actual_taylor_double_zero_quadratic_limit (C.of_le (by decide)) Z Z1
  have L2:Tendsto (fun t=>f t/t^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have P:Tendsto (fun t:ℝ=>m*t) (𝓝[>] 0) (𝓝 0):=by
      have W:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using W.const_mul m
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ P
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos T.1)]
    apply (div_le_iff₀ (sq_pos_of_pos T.1)).mpr
    exact (H t (Ioo_subset_Icc_self T)).trans_eq (by ring)
  have Z2:=tendsto_nhds_unique A2 L2
  exact ⟨Z,Z1,by linarith only [Z2]⟩

theorem actual_regular_inverse_angular_momentum_uv_coefficient {u : DiskEnergyHilbert}
    {R A : ℝ×ℝ→ℝ} (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 3 R)
    (CA : ContDiff ℝ 3 A) (Z : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>regularInverseAngularMomentum R A (t,φ)/t) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 3 (fun t=>A (t,φ)) 0/6)) := by
  obtain ⟨m,M,H⟩:=actual_regular_inverse_angular_cubic_bound S CR Z
  have C:ContDiff ℝ 3 (fun t:ℝ=>A (t,φ)):=CA.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨Z0,Z1,Z2⟩:=actual_cubic_rim_bound_first_two_jets_zero C M (fun t T=>H t T φ)
  have L:=actual_taylor_triple_zero_cubic_limit C Z0 Z1 Z2
  have RZ:=actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep φ
  have W:regularRimGramRoot R A (0,φ)=1:=by
    unfold regularRimGramRoot ang;rw [RZ,Z0];norm_num
  have C1:ContinuousAt (fun t:ℝ=>(t,φ)) 0:=(continuous_id.prodMk continuous_const).continuousAt
  have C0:ContinuousAt (fun t:ℝ=>regularRimGramRoot R A (t,φ)) 0:=
    ContinuousAt.comp (g:=regularRimGramRoot R A) (f:=fun t:ℝ=>(t,φ)) (x:=0)
      (regular_rim_gram_root_contDiffAt (CR.of_le (by decide)) (CA.of_le (by decide)) (x:=(0,φ)) (by norm_num)).continuousAt C1
  have F0:Tendsto (fun t:ℝ=>ang t*regularRimGramRoot R A (t,φ)) (𝓝[>] 0) (𝓝 1):=by
    have Q:ContinuousAt (fun t:ℝ=>ang t*regularRimGramRoot R A (t,φ)) 0:=
      (show Continuous (fun t:ℝ=>ang t) by unfold ang;fun_prop).continuousAt.mul C0
    have B:=Q.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa only [W,mul_one,ang,zero_pow (by decide : (2:ℕ)≠0),sub_zero] using B
  have B:=L.div F0 one_ne_zero
  rw [div_one] at B
  apply B.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  change (A (t,φ)/t^3)/(ang t*regularRimGramRoot R A (t,φ))=regularInverseAngularMomentum R A (t,φ)/t
  unfold regularInverseAngularMomentum angularMomentum angularWeight
  rw [←regular_rim_gram_root_physical (x:=(t,φ)) T]
  have E:regularRimGramRoot R A (t,φ)≠0:=(regular_rim_gram_root_positive
    (by rw [abs_of_pos T.1];exact T.2 : |(t,φ).1|<1)).ne'
  field_simp [T.1.ne',(ang_pos T).ne',E]

#print axioms actual_regular_inverse_angular_momentum_uv_coefficient
#print axioms actual_regular_inverse_angular_momentum_rim_zero
end AdS4CFT3.DiskQES.Angular
