import AdS4CFT3.DiskQESAngularExactAreaForceCubicRemainder
import AdS4CFT3.DiskQESAngularPeriodicWeakStateFeedback

/-!
# Actual exact area force expansion on bounded physical leading gradients
The rationalized exact damping remainder is transferred
to the original measured two-component energy vectors.
For the genuine leading physical graph with actual
quadratic density bounded by B the complete exact force
admits the linear minus cubic geometric expansion, with
uniform fifth-order energy remainder. Orthogonal
projection preserves the same bound for the actual
complete periodic weak area force. This is a consistency
test of the previously derived true cubic geometric
response, not a claim about arbitrary higher weak jets.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem exact_area_force_component_ae (u : DiskEnergyHilbert) (i : Fin 2):
    (exactWeakAreaForceVector u i:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>exactWeakAreaDamping u x*u i x) := by
  fin_cases i
  · exact (exact_weak_area_component_memLp u 0).coeFn_toLp
  · exact (exact_weak_area_component_memLp u 1).coeFn_toLp

theorem cubic_energy_source_component_ae {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (i : Fin 2):
    (cubicEnergySourceVector H B0 D i:ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      (fun x=>cubicWeakMultiplier h x*diskEnergyVector H i x) := by
  fin_cases i
  · filter_upwards [(cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)).coeFn_toLp,
      (physical_weighted_R_memLp H).coeFn_toLp] with x X Y
    change _=cubicWeakMultiplier h x*((physical_weighted_R_memLp H).toLp (physicalWeightedR h)) x
    rw [Y]
    exact X
  · filter_upwards [(cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)).coeFn_toLp,
      (physical_weighted_A_memLp H).coeFn_toLp] with x X Y
    change _=cubicWeakMultiplier h x*((physical_weighted_A_memLp H).toLp (physicalWeightedA h)) x
    rw [Y]
    exact X

theorem actual_L2_abs_pointwise_norm_sq_bound (u v : DiskGradientL2) {C : ℝ} (C0 : 0≤C)
    (H : ∀ᵐx ∂diskMeasure,|u x|≤C* |v x|):
    ‖u‖^2≤C^2*‖v‖^2 := by
  rw [disk_L2_norm_sq_integral,disk_L2_norm_sq_integral,←integral_const_mul]
  apply integral_mono_ae (Lp.memLp u).integrable_sq ((Lp.memLp v).integrable_sq.const_mul _)
  filter_upwards [H] with x X
  have E:0≤C* |v x|:=mul_nonneg C0 (abs_nonneg _)
  have Y:|u x|^2≤(C* |v x|)^2:=(sq_le_sq₀ (abs_nonneg _) E).mpr X
  rw [sq_abs,mul_pow,sq_abs] at Y
  exact Y

theorem actual_exact_area_force_cubic_energy_remainder {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (eps : ℝ):
    let u:=diskEnergyVector H
    ‖exactWeakAreaForceVector (eps • u)-eps • u+eps^3 • cubicEnergySourceVector H B0 D‖≤
      (3/2)* |eps|^5*B^2*‖u‖ := by
  dsimp only
  let u:=diskEnergyVector H
  let v:=exactWeakAreaForceVector (eps • u)
  let c:=cubicEnergySourceVector H B0 D
  let r:=v-eps • u+eps^3 • c
  let L:ℝ:=(3/2)* |eps|^5*B^2
  have L0:0≤L:=by unfold L;positivity
  have E:∀i:Fin 2,∀ᵐx ∂diskMeasure,|r i x|≤L* |u i x|:=by
    intro i
    have C:=cubic_energy_source_component_ae H B0 D i
    have V:=exact_area_force_component_ae (eps • u) i
    have C0:=physical_weak_jacobi_density_exact H
    filter_upwards [C,V,C0,ae_actual_depth,Lp.coeFn_smul eps (u 0),Lp.coeFn_smul eps (u 1),
      Lp.coeFn_smul eps (u i),Lp.coeFn_smul (eps^3) (c i),Lp.coeFn_sub (v i) (eps • u i),
      Lp.coeFn_add (v i-eps • u i) (eps^3 • c i)] with x Cx Vx Qx X R0 R1 Ri Ci Si Ai
    change |((v i-eps • u i)+(eps^3 • c i):DiskGradientL2) x|≤L* |u i x|
    rw [Ai,Pi.add_apply,Si,Pi.sub_apply,Ri,Ci,Pi.smul_apply,Pi.smul_apply]
    change |v i x-eps*u i x+eps^3*c i x|≤_
    change c i x=cubicWeakMultiplier h x*u i x at Cx
    change v i x=exactWeakAreaDamping (eps • u) x*(eps • u) i x at Vx
    change (eps • u) 0 x=eps*u 0 x at R0
    change (eps • u) 1 x=eps*u 1 x at R1
    have Ei:(eps • u) i x=eps*u i x:=Ri
    rw [Cx,Vx,Ei]
    unfold exactWeakAreaDamping cubicWeakMultiplier
    rw [R0,R1,←Qx]
    unfold weakJacobiDensity
    have P0:pairJacobiQuad (u 0 x) (u 1 x)≤B:=by
      unfold pairJacobiQuad
      change weakJacobiDensity u x≤B
      rw [Qx]
      exact D x X
    have Q0:pairJacobiQuad (u 1 x) (u 0 x)≤B:=by
      unfold pairJacobiQuad at P0 ⊢
      linarith
    fin_cases i
    · have Z:=actual_area_force_leading_component_remainder B0 X.1.le X.2.le P0 (eps:=eps)
      unfold pairJacobiQuad at Z
      rw [show (eps*u 0 x)^2+(eps*u 1 x)^2=eps^2*((u 0 x)^2+(u 1 x)^2) by ring]
      change |(sqrt (1+x.1^2*(eps^2*((u 0 x)^2+(u 1 x)^2))))⁻¹*(eps*u 0 x)-eps*u 0 x+
        eps^3*(x.1^2*(((u 0 x)^2+(u 1 x)^2)/2)*u 0 x)|≤L* |u 0 x|
      unfold L
      convert Z using 1 <;>ring
    · have Z:=actual_area_force_leading_component_remainder B0 X.1.le X.2.le Q0 (eps:=eps)
      unfold pairJacobiQuad at Z
      rw [show (eps*u 0 x)^2+(eps*u 1 x)^2=eps^2*((u 1 x)^2+(u 0 x)^2) by ring]
      change |(sqrt (1+x.1^2*(eps^2*((u 1 x)^2+(u 0 x)^2))))⁻¹*(eps*u 1 x)-eps*u 1 x+
        eps^3*(x.1^2*(((u 0 x)^2+(u 1 x)^2)/2)*u 1 x)|≤L* |u 1 x|
      unfold L
      convert Z using 1 <;>ring
  have Y:∀i:Fin 2,‖r i‖^2≤L^2*‖u i‖^2:=fun i=>actual_L2_abs_pointwise_norm_sq_bound _ _ L0 (E i)
  change ‖r‖≤L*‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L0 (norm_nonneg _))).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two]
  exact (add_le_add (Y 0) (Y 1)).trans_eq (by ring)

theorem actual_exact_periodic_area_force_cubic_remainder {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B) (eps : ℝ):
    let u:=periodicLeadingVector H P
    ‖(exactPeriodicAreaForce H P (eps • u)).1-eps • u.1+eps^3 • periodicCubicWeakCorrection H P B0 D‖≤
      (3/2)* |eps|^5*B^2*‖u‖ := by
  dsimp only
  let u:=periodicLeadingVector H P
  let v:=exactWeakAreaForceVector (eps • u.1)
  let c:=cubicEnergySourceVector H B0 D
  let K:=periodicPhysicalClosure H P
  have E:K.starProjection u.1=u.1:=K.starProjection_eq_self_iff.mpr u.2
  change ‖K.starProjection v-eps • u.1+eps^3 • K.starProjection c‖≤_
  rw [←E,←map_smul,←map_smul,←map_sub,←map_add]
  exact (K.norm_starProjection_apply_le _).trans (actual_exact_area_force_cubic_energy_remainder H B0 D eps)

#print axioms actual_exact_area_force_cubic_energy_remainder
#print axioms actual_exact_periodic_area_force_cubic_remainder
end AdS4CFT3.DiskQES.Angular
