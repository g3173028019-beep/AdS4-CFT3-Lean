import AdS4CFT3.DiskQESAngularPhysicalDualStrongConvexity
import AdS4CFT3.DiskQESAngularAffineQESFenchelDualCertificate

/-!
# Integrated strong midpoint convexity and preservation of dual feasibility
For two actual admissible weighted L² dual currents,
their midpoint is admissible, and the dual cost gap
contains one eighth their genuine Hilbert norm squared
difference. The actual affine divergence constraints
are preserved by this midpoint. This establishes the
strict convexity and Cauchy mechanism in the physical
dual problem, without assuming primal QES existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalDualMidpoint (j k : DiskEnergyHilbert):DiskEnergyHilbert:=
  (1/2:ℝ) • (j+k)

theorem physical_dual_midpoint_representative (j k : DiskEnergyHilbert) (i : Fin 2):
    ((physicalDualMidpoint j k) i:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>(j i x+k i x)/2) := by
  have A:=Lp.coeFn_smul (1/2:ℝ) (j i+k i)
  filter_upwards [A,Lp.coeFn_add (j i) (k i)] with x X Y
  change (((1/2:ℝ) • (j i+k i):DiskGradientL2) x)=_
  rw [X,Pi.smul_apply,Y,Pi.add_apply,smul_eq_mul]
  ring

theorem actual_weak_dual_midpoint_admissible {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k):
    PhysicalDualCurrentAdmissible (physicalDualMidpoint j k) := by
  filter_upwards [J,K,physical_dual_midpoint_representative j k 0,physical_dual_midpoint_representative j k 1] with x A B R T
  rw [R,T]
  exact actual_dual_current_midpoint_saturation A B

theorem actual_weak_dual_midpoint_energy_integral (j k : DiskEnergyHilbert):
    (∫x,( (j 0 x-k 0 x)^2+(j 1 x-k 1 x)^2 ) ∂diskMeasure)=‖j-k‖^2 := by
  rw [←real_inner_self_eq_norm_sq,actual_weak_energy_pair_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (j 0) (k 0),Lp.coeFn_sub (j 1) (k 1)] with x R A
  change _=((j 0-k 0:DiskGradientL2) x)*((j 0-k 0:DiskGradientL2) x)+
    ((j 1-k 1:DiskGradientL2) x)*((j 1-k 1:DiskGradientL2) x)
  rw [R,A,Pi.sub_apply,Pi.sub_apply]
  ring

theorem actual_weak_dual_midpoint_strong_convexity {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k):
    actualWeakAreaDualCost (physicalDualMidpoint j k)+‖j-k‖^2/8≤
      (actualWeakAreaDualCost j+actualWeakAreaDualCost k)/2 := by
  have M:=actual_weak_dual_midpoint_admissible J K
  have I:=actual_weak_area_dual_density_integrable _ M
  have A:=actual_weak_area_dual_density_integrable j J
  have B:=actual_weak_area_dual_density_integrable k K
  have R0: Integrable (fun x=> (j 0 x-k 0 x)^2) diskMeasure:=((Lp.memLp (j 0)).sub (Lp.memLp (k 0))).integrable_sq
  have A0: Integrable (fun x=> (j 1 x-k 1 x)^2) diskMeasure:=((Lp.memLp (j 1)).sub (Lp.memLp (k 1))).integrable_sq
  have D: Integrable (fun x=>((j 0 x-k 0 x)^2+(j 1 x-k 1 x)^2)/8) diskMeasure:=(R0.add A0).div_const 8
  rw [←actual_weak_dual_midpoint_energy_integral j k]
  unfold actualWeakAreaDualCost
  rw [←integral_div,←integral_add I D,←integral_add A B,←integral_div]
  apply integral_mono_ae (I.add D) ((A.add B).div_const 2)
  filter_upwards [J,K,ae_actual_depth,physical_dual_midpoint_representative j k 0,physical_dual_midpoint_representative j k 1] with x T U X R W
  change exactAreaDualDensity x.1 ((physicalDualMidpoint j k) 0 x) ((physicalDualMidpoint j k) 1 x)+
    ((j 0 x-k 0 x)^2+(j 1 x-k 1 x)^2)/8≤(exactAreaDualDensity x.1 (j 0 x) (j 1 x)+
      exactAreaDualDensity x.1 (k 0 x) (k 1 x))/2
  rw [R,W]
  exact actual_area_dual_midpoint_strong_convexity X.1 T U

theorem actual_affine_dual_certificate_midpoint {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {j k : DiskEnergyHilbert}
    (J : PhysicalAffineQESDualCertificate H P F eps j) (K : PhysicalAffineQESDualCertificate H P F eps k):
    PhysicalAffineQESDualCertificate H P F eps (physicalDualMidpoint j k) := by
  refine ⟨actual_weak_dual_midpoint_admissible J.1 K.1,?_⟩
  intro v
  unfold physicalDualMidpoint
  rw [real_inner_smul_left,inner_add_left]
  linarith only [J.2 v,K.2 v]

theorem actual_affine_dual_minimum_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {j k : DiskEnergyHilbert}
    (J : PhysicalAffineQESDualCertificate H P F eps j) (K : PhysicalAffineQESDualCertificate H P F eps k)
    (U : ∀w,PhysicalAffineQESDualCertificate H P F eps w→actualWeakAreaDualCost j≤actualWeakAreaDualCost w)
    (V : ∀w,PhysicalAffineQESDualCertificate H P F eps w→actualWeakAreaDualCost k≤actualWeakAreaDualCost w):
    j=k := by
  have M:=actual_affine_dual_certificate_midpoint H P F eps J K
  have A:=actual_weak_dual_midpoint_strong_convexity J.1 K.1
  have B:=U _ M
  have C:=V _ M
  have N:‖j-k‖^2=0:=by nlinarith only [A,B,C,sq_nonneg ‖j-k‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp N))

#print axioms actual_weak_dual_midpoint_strong_convexity
#print axioms actual_affine_dual_minimum_unique
end AdS4CFT3.DiskQES.Angular
