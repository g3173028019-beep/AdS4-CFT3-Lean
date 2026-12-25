import AdS4CFT3.ThermalHairHomogeneousBFNormalLimit
import AdS4CFT3.ThermalHairHomogeneousStrongBFSubtraction

/-!
# Actual homogeneous metric constraint has an integrable lapse-gradient tail

For the true optical scalar coordinates, v=psi/r and
u=eta/(Sr)-psi/r². The physical BF variables give the exact
readout u=(N-3X/2)/(r² sqrt(r)). Strong BF data and the
quantitative logarithmic bound imply u=O(r^-2); the genuine
background compact scalar jet gives p=O(r^-2). Therefore
the actual lapse-ratio equation rho'=2 gamma r p u has an
absolutely integrable O(r^-3) tail. This allows the unique
boundary-time normalized metric reconstruction rather than
assuming an arbitrary lapse primitive with the right limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def lapseModeGradient (P:PhysicalWeylProblem) (ψ η:ℝ→ℂ) (r:ℝ):ℂ:=
  2*(P.g:ℂ)*(r:ℂ)*(realLift P.p r)*scalarGradientFromMaster (realLift P.s) ψ η r

theorem actual_homogeneous_scalar_gradient_BF_readout {r:ℝ} (rp:0<r)
    {s:ℝ→ℝ} (sn:s r≠0) (ψ η:ℝ→ℂ):
    scalarGradientFromMaster (realLift s) ψ η r=
      (homogeneousBFNormal s ψ η r-(3/2:ℂ)*homogeneousBFValue ψ r)/
      ((r:ℂ)^2*(Real.sqrt r:ℂ)):=by
  unfold scalarGradientFromMaster homogeneousBFNormal realLift
  simp only [homogeneousBFValue]
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr sn,
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr rp).ne'] <;> ring

theorem actual_homogeneous_scalar_gradient_BF_decay {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {α β:ℂ} (BF:HomogeneousBFTrace μ s ψ η α β)
    (sn:∀ᶠ r in atTop,s r≠0):
    ∃C a:ℝ,0≤C∧1<a∧∀r≥a,
      ‖scalarGradientFromMaster (realLift s) ψ η r‖≤C/r^2:=by
  obtain ⟨K,Kp,KB0⟩:=finite_endpoint_bound (actual_homogeneous_BF_normal_limit mp BF).norm
  obtain ⟨M,Mp,MB0⟩:=finite_endpoint_bound BF.response.norm
  have KB:∀ᶠ r in atTop,‖homogeneousBFNormal s ψ η r‖≤K:=KB0.mono (fun r h=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
  have MB:∀ᶠ r in atTop,‖homogeneousBFValue ψ r-dynBFLog μ r*α‖≤M:=MB0.mono (fun r h=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
  obtain ⟨a,A⟩:=eventually_atTop.mp (((KB.and MB).and (actual_BF_log_sqrt_bound mp)).and
    (sn.and (eventually_gt_atTop (1:ℝ))))
  let C:=K+(3/2)*(M+‖α‖)
  have Cp:0≤C:=by dsimp [C];positivity
  have ap:1<a:=(A a le_rfl).2.2
  refine ⟨C,a,Cp,ap,?_⟩
  intro r hr
  obtain ⟨⟨⟨kb,mb⟩,lb⟩,sr,r1⟩:=A r hr
  have rp:0<r:=zero_lt_one.trans r1
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr r1.le
  have sp:=Real.sqrt_pos.mpr rp
  let N:=homogeneousBFNormal s ψ η r
  let X:=homogeneousBFValue ψ r
  let L:=dynBFLog μ r
  have Xb:‖X‖≤Real.sqrt r*(M+‖α‖):=by
    calc
      _ = ‖(X-L*α)+L*α‖:=by congr 1;ring
      _ ≤ ‖X-L*α‖+‖L*α‖:=norm_add_le _ _
      _ ≤ M+Real.sqrt r*‖α‖:=by
        rw [norm_mul]
        exact add_le_add mb (mul_le_mul_of_nonneg_right lb (norm_nonneg _))
      _ ≤ Real.sqrt r*M+Real.sqrt r*‖α‖:=
        add_le_add (by nlinarith [mul_nonneg (sub_nonneg.mpr s1) Mp]) le_rfl
      _ = _ :=by ring
  have NB:‖N-(3/2:ℂ)*X‖≤C*Real.sqrt r:=by
    calc
      _ ≤ ‖N‖+‖(3/2:ℂ)*X‖:=norm_sub_le _ _
      _ ≤ K+(3/2)*(Real.sqrt r*(M+‖α‖)):=by
        rw [norm_mul,show ‖(3/2:ℂ)‖=(3/2:ℝ) by norm_num]
        exact add_le_add kb (mul_le_mul_of_nonneg_left Xb (by norm_num))
      _ ≤ K*Real.sqrt r+(3/2)*(Real.sqrt r*(M+‖α‖)):=
        add_le_add (by nlinarith [mul_nonneg Kp (sub_nonneg.mpr s1)]) le_rfl
      _ = _ :=by dsimp [C];ring
  rw [actual_homogeneous_scalar_gradient_BF_readout rp sr]
  change ‖(N-(3/2:ℂ)*X)/((r:ℂ)^2*(Real.sqrt r:ℂ))‖≤_
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg rp.le,
    Real.norm_of_nonneg sp.le]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos rp) sp)).mpr
  convert NB using 1 <;> field_simp [rp.ne'] <;> ring

#print axioms actual_homogeneous_scalar_gradient_BF_decay
end AdS4CFT3.Scalar.Thermal.Homogeneous
