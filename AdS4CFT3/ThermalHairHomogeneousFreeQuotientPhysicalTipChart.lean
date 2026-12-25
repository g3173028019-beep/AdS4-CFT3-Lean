import AdS4CFT3.ThermalHairHomogeneousFreeQuotientHorizonChart

/-! # True scalar-tip normalization of the historical free-radius horizon chart

In the original quotient branch a is the raw BF log coefficient,
not φ_H. The actual horizon scalar has the form a H(a,c),
with H the normalized actual horizon profile. Its true derivative
must therefore include the amplitude and shape derivatives of H.

For a positive C¹ normalization H extending to a bald slice where
H(0,c) is a fixed positive reference, the genuine physical
horizon chart (aH,R) has determinant

  R³ a²/2 [H+a H_a−2c H_c].

The bracket is positive in a neighborhood of the bald centre,
so for all nonzero amplitudes in that neighborhood the two genuine
physical horizon tangents are independent. This is the correct
coordinate criterion for the actual free-radius branch, subject
to its known C¹ profile normalization and endpoint identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientPhysicalHorizonChart (H:(ℝ×ℝ)→ℝ) (x:ℝ×ℝ):ℝ×ℝ:=
  (x.1*H x,freeQuotientHorizonRadius x.1 x.2)

def freeQuotientPhysicalHorizonMinor (H:(ℝ×ℝ)→ℝ) (x:ℝ×ℝ):ℝ:=
  H x+x.1*fderiv ℝ H x (1,0)-2*x.2*fderiv ℝ H x (0,1)

theorem free_quotient_physical_horizon_chart_fderiv
    {H:(ℝ×ℝ)→ℝ} {a c:ℝ} (D:DifferentiableAt ℝ H (a,c))
    (pos:0<1-a^2*c):
    let R:=freeQuotientHorizonRadius a c
    let Ha:=fderiv ℝ H (a,c) (1,0)
    let Hc:=fderiv ℝ H (a,c) (0,1)
    HasFDerivAt (freeQuotientPhysicalHorizonChart H)
      (realThermalJacobian (H (a,c)+a*Ha) (a*Hc) (R^3*a*c) (R^3*a^2/2)) (a,c):=by
  let R:=freeQuotientHorizonRadius a c
  let L:=fderiv ℝ H (a,c)
  have D0:HasFDerivAt H L (a,c):=D.hasFDerivAt
  have dr:=free_quotient_amplitude_radius_chart_fderiv pos
  have dR:HasFDerivAt (fun x:ℝ×ℝ=>freeQuotientHorizonRadius x.1 x.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (realThermalJacobian 1 0 (R^3*a*c) (R^3*a^2/2))) (a,c):=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (a,c) dr
  have da:HasFDerivAt (fun x:ℝ×ℝ=>x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (a,c):=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have DH:=da.fun_mul D0
  have DD:HasFDerivAt (freeQuotientPhysicalHorizonChart H) _ (a,c):=DH.prodMk dR
  apply DD.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have sum:v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1):=by apply Prod.ext <;> simp
  have E:L v=L (1,0)*v.1+L (0,1)*v.2:=by
    calc
      L v=L (v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1)):=congrArg L sum
      _=L (1,0)*v.1+L (0,1)*v.2:=by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];ring
  apply Prod.ext
  · simp [realThermalJacobian,smul_eq_mul]
    change a*L v+H (a,c)*v.1=(H (a,c)+a*L (1,0))*v.1+(a*L (0,1))*v.2
    rw [E]
    ring
  · simp [realThermalJacobian,smul_eq_mul,R]

theorem free_quotient_physical_horizon_det_identity (H:(ℝ×ℝ)→ℝ) (a c:ℝ):
    let R:=freeQuotientHorizonRadius a c
    let Ha:=fderiv ℝ H (a,c) (1,0)
    let Hc:=fderiv ℝ H (a,c) (0,1)
    (H (a,c)+a*Ha)*(R^3*a^2/2)-(a*Hc)*(R^3*a*c)=
      R^3*a^2/2*freeQuotientPhysicalHorizonMinor H (a,c):=by
  simp [freeQuotientPhysicalHorizonMinor]
  ring

theorem free_quotient_physical_normalization_minor_positive_near_bald
    {H:(ℝ×ℝ)→ℝ} {c₀ H₀:ℝ} (H0:0<H₀)
    (C:ContDiffAt ℝ 1 H (0,c₀))
    (base:∀ᶠ c in 𝓝 c₀,H (0,c)=H₀):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),0<freeQuotientPhysicalHorizonMinor H z:=by
  have Dc:HasDerivAt (fun c:ℝ=>((0:ℝ),c)) ((0:ℝ),1) c₀:=(hasDerivAt_const c₀ 0).prodMk (hasDerivAt_id' c₀)
  have Hc:=((C.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c₀ Dc)
  have constant:HasDerivAt (fun c:ℝ=>H (0,c)) 0 c₀:=
    (hasDerivAt_const c₀ H₀).congr_of_eventuallyEq base
  have hC:=Hc.unique constant
  have Hbase:H (0,c₀)=H₀:=base.self_of_nhds
  have b:freeQuotientPhysicalHorizonMinor H (0,c₀)=H₀:=by
    simp [freeQuotientPhysicalHorizonMinor,Hbase,hC]
  have derC:=C.continuousAt_fderiv (by norm_num)
  have ca:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ H z (1,0)) ((0:ℝ),c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous.continuousAt).comp derC
  have cc:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ H z (0,1)) ((0:ℝ),c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous.continuousAt).comp derC
  have hc:=C.continuousAt
  have K:ContinuousAt (freeQuotientPhysicalHorizonMinor H) ((0:ℝ),c₀):=by
    unfold freeQuotientPhysicalHorizonMinor
    fun_prop
  have Hp:0<freeQuotientPhysicalHorizonMinor H (0,c₀):=b.symm ▸ H0
  exact K.tendsto.eventually (Ioi_mem_nhds Hp)

theorem free_quotient_physical_chart_independent_near_bald
    {H:(ℝ×ℝ)→ℝ} {c₀ H₀:ℝ} (H0:0<H₀)
    (C:ContDiffAt ℝ 1 H (0,c₀)) (base:∀ᶠ c in 𝓝 c₀,H (0,c)=H₀):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),let a:=z.1;let c:=z.2
      a≠0→0<1-a^2*c→
      let R:=freeQuotientHorizonRadius a c
      let Ha:=fderiv ℝ H z (1,0)
      let Hc:=fderiv ℝ H z (0,1)
      0<(H z+a*Ha)*(R^3*a^2/2)-(a*Hc)*(R^3*a*c):=by
  filter_upwards [free_quotient_physical_normalization_minor_positive_near_bald H0 C base] with z ez
  rcases z with ⟨a,c⟩
  dsimp only
  intro an rp
  rw [free_quotient_physical_horizon_det_identity]
  exact mul_pos (div_pos (mul_pos (pow_pos (free_quotient_radius_pos rp) _) (sq_pos_of_ne_zero an)) (by norm_num)) ez

#print axioms free_quotient_physical_horizon_chart_fderiv
#print axioms free_quotient_physical_chart_independent_near_bald
end AdS4CFT3.Scalar.Thermal.Homogeneous
