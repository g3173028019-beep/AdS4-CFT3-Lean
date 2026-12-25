import AdS4CFT3.DiskQESAngularCubicWeightedPairLipschitz
import AdS4CFT3.DiskQESAngularPhysicalReferenceIndependence
import AdS4CFT3.DiskQESAngularMeasuredModeMomentL2

/-!
# Actual physical geometric cubic response energy stability
For two actual physical leading graphs with a common
uniform bound B on the genuine quadratic Jacobi density,
the measured weighted cubic energy-source vector is
Lipschitz in the actual gradient Hilbert norm. Integrate
the explicit two-component polynomial estimate in the
true physical product measure, preserving the t² factor.
Reference independence and the contractive actual periodic
orthogonal projection then yield the same bound for the
complete weak geometric cubic corrections.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_weighted_pair_quad {h : ℝ→ℝ→ℝ} {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    pairJacobiQuad (physicalWeightedR h x) (physicalWeightedA h x)=fullQuad (measuredGraphR h) (measuredGraphA h) x := by
  have R:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have A:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold pairJacobiQuad physicalWeightedR physicalWeightedA fullQuad quadratic
  rw [mul_pow,mul_pow,sq_sqrt R,sq_sqrt A]

theorem actual_L2_difference_representative {f g : ℝ×ℝ→ℝ}
    (F : MemLp f 2 diskMeasure) (G : MemLp g 2 diskMeasure):
    (F.toLp f-G.toLp g:DiskGradientL2)=ᵐ[diskMeasure] (fun x=>f x-g x) := by
  filter_upwards [Lp.coeFn_sub (F.toLp f) (G.toLp g),F.coeFn_toLp,G.coeFn_toLp] with x X Y Z
  rw [X,Pi.sub_apply,Y,Z]

theorem actual_cubic_energy_source_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (E : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR g) (measuredGraphA g) x≤B):
    ‖cubicEnergySourceVector H B0 D-cubicEnergySourceVector G B0 E‖≤
      5*B*‖diskEnergyVector H-diskEnergyVector G‖ := by
  let p:=physicalWeightedR h
  let q:=physicalWeightedA h
  let r:=physicalWeightedR g
  let s:=physicalWeightedA g
  let pL:=(physical_weighted_R_memLp H).toLp p
  let qL:=(physical_weighted_A_memLp H).toLp q
  let rL:=(physical_weighted_R_memLp G).toLp r
  let sL:=(physical_weighted_A_memLp G).toLp s
  let pC:=(cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H)).toLp (fun x=>cubicWeakMultiplier h x*p x)
  let qC:=(cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H)).toLp (fun x=>cubicWeakMultiplier h x*q x)
  let rC:=(cubic_weighted_component_memLp G B0 E (physical_weighted_R_memLp G)).toLp (fun x=>cubicWeakMultiplier g x*r x)
  let sC:=(cubic_weighted_component_memLp G B0 E (physical_weighted_A_memLp G)).toLp (fun x=>cubicWeakMultiplier g x*s x)
  have A:(∫x,((pC-rC:DiskGradientL2) x)^2+((qC-sC:DiskGradientL2) x)^2 ∂diskMeasure)≤
    25*B^2*(∫x,((pL-rL:DiskGradientL2) x)^2+((qL-sL:DiskGradientL2) x)^2 ∂diskMeasure):=by
    rw [←integral_const_mul]
    apply integral_mono_ae ((Lp.memLp (pC-rC)).integrable_sq.add (Lp.memLp (qC-sC)).integrable_sq)
      (((Lp.memLp (pL-rL)).integrable_sq.add (Lp.memLp (qL-sL)).integrable_sq).const_mul _)
    have D0:=actual_L2_difference_representative
      (cubic_weighted_component_memLp H B0 D (physical_weighted_R_memLp H))
      (cubic_weighted_component_memLp G B0 E (physical_weighted_R_memLp G))
    have D1:=actual_L2_difference_representative
      (cubic_weighted_component_memLp H B0 D (physical_weighted_A_memLp H))
      (cubic_weighted_component_memLp G B0 E (physical_weighted_A_memLp G))
    have D2:=actual_L2_difference_representative (physical_weighted_R_memLp H) (physical_weighted_R_memLp G)
    have D3:=actual_L2_difference_representative (physical_weighted_A_memLp H) (physical_weighted_A_memLp G)
    filter_upwards [D0,D1,D2,D3,ae_actual_depth] with x A0 A1 A2 A3 X
    change ((pC-rC:DiskGradientL2) x)^2+((qC-sC:DiskGradientL2) x)^2≤
      25*B^2*(((pL-rL:DiskGradientL2) x)^2+((qL-sL:DiskGradientL2) x)^2)
    change (pC-rC:DiskGradientL2) x=cubicWeakMultiplier h x*p x-cubicWeakMultiplier g x*r x at A0
    change (qC-sC:DiskGradientL2) x=cubicWeakMultiplier h x*q x-cubicWeakMultiplier g x*s x at A1
    change (pL-rL:DiskGradientL2) x=p x-r x at A2
    change (qL-sL:DiskGradientL2) x=q x-s x at A3
    rw [A0,A1,A2,A3]
    have H0:pairJacobiQuad (p x) (q x)≤B:=by rw [actual_weighted_pair_quad X];exact D x X
    have G0:pairJacobiQuad (r x) (s x)≤B:=by rw [actual_weighted_pair_quad X];exact E x X
    have Z:=bounded_pair_cubic_scaled_squared_difference B0 H0 G0 X.1.le X.2.le
    rw [actual_weighted_pair_quad X,actual_weighted_pair_quad X] at Z
    exact Z
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Fin.sum_univ_two]
  change ‖pC-rC‖^2+‖qC-sC‖^2≤(5:ℝ)^2*B^2*(‖pL-rL‖^2+‖qL-sL‖^2)
  rw [disk_L2_norm_sq_integral,disk_L2_norm_sq_integral,disk_L2_norm_sq_integral,disk_L2_norm_sq_integral]
  rw [integral_add (Lp.memLp (pC-rC)).integrable_sq (Lp.memLp (qC-sC)).integrable_sq,
    integral_add (Lp.memLp (pL-rL)).integrable_sq (Lp.memLp (qL-sL)).integrable_sq] at A
  norm_num at ⊢
  exact A

theorem actual_periodic_geometric_cubic_energy_lipschitz {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    (E : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR g) (measuredGraphA g) x≤B):
    ‖periodicCubicWeakCorrection H P B0 D-periodicCubicWeakCorrection G Q B0 E‖≤
      5*B*‖diskEnergyVector H-diskEnergyVector G‖ := by
  unfold periodicCubicWeakCorrection
  change ‖(periodicPhysicalClosure H P).starProjection (cubicEnergySourceVector H B0 D)-
    (periodicPhysicalClosure H P).starProjection (cubicEnergySourceVector G B0 E)‖≤_
  rw [←map_sub]
  exact ((periodicPhysicalClosure H P).norm_starProjection_apply_le _).trans
    (actual_cubic_energy_source_lipschitz H G B0 D E)

#print axioms actual_cubic_energy_source_lipschitz
#print axioms actual_periodic_geometric_cubic_energy_lipschitz
end AdS4CFT3.DiskQES.Angular
