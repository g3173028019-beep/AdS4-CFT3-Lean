import AdS4CFT3.ThermalHairHomogeneousFreeQuotientPhysicalTipChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Actual free-radius normalization and smooth physical horizon coordinates

The literal historical quotient scalar horizon readout has the
form a H₀(1+a² W(a²,c)), with W the actual Banach profile
evaluation at the horizon. If this actual evaluation is C¹ at
the bald centre, the normalization has the required constant
positive bald slice. Nonzero sufficiently small amplitudes
therefore give a genuine C¹ local physical horizon coordinate
inverse. The historical profile C¹ theorem, not a presumed
thermal Hessian, supplies this hypothesis when integrated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientTipNormalization (H₀:ℝ) (W:(ℝ×ℝ)→ℝ) (z:ℝ×ℝ):ℝ:=
  H₀*(1+z.1^2*W (z.1^2,z.2))

theorem free_quotient_tip_normalization_bald (H₀:ℝ) (W:(ℝ×ℝ)→ℝ) (c:ℝ):
    freeQuotientTipNormalization H₀ W (0,c)=H₀:=by simp [freeQuotientTipNormalization]

theorem free_quotient_tip_normalization_C1 {H₀ c₀:ℝ} {W:(ℝ×ℝ)→ℝ}
    (C:ContDiffAt ℝ 1 W (0,c₀)):
    ContDiffAt ℝ 1 (freeQuotientTipNormalization H₀ W) (0,c₀):=by
  let Q:=fun z:ℝ×ℝ=>(z.1^2,z.2)
  have QC:ContDiffAt ℝ 1 Q (0,c₀):=by unfold Q;fun_prop
  have at0:Q (0,c₀)=(0,c₀):=by simp [Q]
  have CW:ContDiffAt ℝ 1 W (Q (0,c₀)):=by rwa [at0]
  have C0:ContDiffAt ℝ 1 (W ∘ Q) (0,c₀):=CW.comp _ QC
  change ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>H₀*(1+z.1^2*(W ∘ Q) z)) (0,c₀)
  fun_prop

theorem free_quotient_physical_horizon_chart_C1
    {H:(ℝ×ℝ)→ℝ} {a c:ℝ} (C:ContDiffAt ℝ 1 H (a,c)) (p:0<1-a^2*c):
    ContDiffAt ℝ 1 (freeQuotientPhysicalHorizonChart H) (a,c):=by
  have Q:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>1-z.1^2*z.2) (a,c):=by fun_prop
  have D:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>Real.sqrt (1-z.1^2*z.2)) (a,c):=Q.sqrt p.ne'
  have E:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>freeQuotientHorizonRadius z.1 z.2) (a,c):=
    D.inv (Real.sqrt_pos.mpr p).ne'
  have A:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>z.1*H z) (a,c):=by fun_prop
  exact A.prodMk E

theorem free_quotient_actual_normalization_horizon_inverse_near_bald
    {H₀ c₀:ℝ} {W:(ℝ×ℝ)→ℝ} (hp:0<H₀)
    (C:ContDiffAt ℝ 1 W (0,c₀)):
    let H:=freeQuotientTipNormalization H₀ W
    let Φ:=freeQuotientPhysicalHorizonChart H
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),z.1≠0→
      0<1-z.1^2*z.2∧
      ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (Φ z)=z∧
        (∀ᶠ y in 𝓝 z,g (Φ y)=y)∧(∀ᶠ y in 𝓝 (Φ z),Φ (g y)=y)∧
        ContDiffAt ℝ 1 g (Φ z):=by
  let H:=freeQuotientTipNormalization H₀ W
  let Φ:=freeQuotientPhysicalHorizonChart H
  have HC:=free_quotient_tip_normalization_C1 (H₀:=H₀) C
  have base:∀ᶠ c in 𝓝 c₀,H (0,c)=H₀:=Eventually.of_forall (free_quotient_tip_normalization_bald H₀ W)
  have det:=free_quotient_physical_chart_independent_near_bald hp HC base
  have qpos:∀ᶠ z in 𝓝 ((0:ℝ),c₀),0<1-z.1^2*z.2:=by
    have cont:ContinuousAt (fun z:ℝ×ℝ=>1-z.1^2*z.2) (0,c₀):=by fun_prop
    exact cont.tendsto.eventually (Ioi_mem_nhds (show 0<1-((0:ℝ),c₀).1^2*((0:ℝ),c₀).2 by simp))
  filter_upwards [det,HC.eventually (by norm_num),qpos] with z dh D p
  intro an
  refine ⟨p,?_⟩
  rcases z with ⟨a,c⟩
  let R:=freeQuotientHorizonRadius a c
  let Ha:=fderiv ℝ H (a,c) (1,0)
  let Hc:=fderiv ℝ H (a,c) (0,1)
  let L:=realThermalJacobianEquiv (H (a,c)+a*Ha) (a*Hc) (R^3*a*c) (R^3*a^2/2) (dh an p).ne'
  have E:=free_quotient_physical_horizon_chart_fderiv (D.differentiableAt (by norm_num)) p
  have F:HasFDerivAt Φ (L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (a,c):=by
    rw [realThermalJacobianEquiv_eq]
    exact E
  have FC:=free_quotient_physical_horizon_chart_C1 D p
  have strict:=FC.hasStrictFDerivAt F (by norm_num)
  let g:=FC.localInverse F (by norm_num)
  exact ⟨g,FC.localInverse_apply_image F (by norm_num),strict.eventually_left_inverse,
    strict.eventually_right_inverse,FC.to_localInverse F (by norm_num)⟩

#print axioms free_quotient_actual_normalization_horizon_inverse_near_bald
end AdS4CFT3.Scalar.Thermal.Homogeneous
