import AdS4CFT3.DiskQESAngularDualConvexMixSaturation

/-!
# True measured convex blend of admissible affine dual currents
The actual L² representatives of the blended current
are the genuine pointwise blend almost everywhere.
Physical saturation and every affine periodic
divergence balance are preserved. The exact dual
cost density obeys the true convex blend inequality;
these are real measured current fields and not
formal finite-dimensional coefficient vectors.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalDualBlend (j k : DiskEnergyHilbert) (s : ℝ):DiskEnergyHilbert:=
  (1-s) • j+s • k

theorem physical_dual_blend_representative (j k : DiskEnergyHilbert) (s : ℝ) (i : Fin 2):
    ((physicalDualBlend j k s) i:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>(1-s)*j i x+s*k i x) := by
  have A:=Lp.coeFn_add ((1-s) • j i) (s • k i)
  filter_upwards [A,Lp.coeFn_smul (1-s) (j i),Lp.coeFn_smul s (k i)] with x X Y Z
  change ((((1-s) • j i+s • k i):DiskGradientL2) x)=_
  rw [X,Pi.add_apply,Y,Z,Pi.smul_apply,Pi.smul_apply]
  rfl

theorem actual_physical_dual_blend_admissible {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    PhysicalDualCurrentAdmissible (physicalDualBlend j k s) := by
  filter_upwards [J,K,physical_dual_blend_representative j k s 0,physical_dual_blend_representative j k s 1] with x A B R T
  rw [R,T]
  exact (actual_area_dual_convex_mix_gap S0 S1 A B).2

theorem actual_affine_dual_blend_certificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {j k : DiskEnergyHilbert}
    (J : PhysicalAffineQESDualCertificate H P F eps j) (K : PhysicalAffineQESDualCertificate H P F eps k)
    {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    PhysicalAffineQESDualCertificate H P F eps (physicalDualBlend j k s) := by
  refine ⟨actual_physical_dual_blend_admissible J.1 K.1 S0 S1,?_⟩
  intro v
  unfold physicalDualBlend
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have A:=J.2 v
  have B:=K.2 v
  linear_combination (1-s)*A+s*B

theorem actual_weak_dual_blend_density_convex {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k) {s : ℝ} (S0 : 0≤s) (S1 : s≤1):
    ∀ᵐx ∂diskMeasure,actualWeakAreaDualDensity (physicalDualBlend j k s) x≤
      (1-s)*actualWeakAreaDualDensity j x+s*actualWeakAreaDualDensity k x := by
  filter_upwards [J,K,physical_dual_blend_representative j k s 0,physical_dual_blend_representative j k s 1,
    ae_actual_depth] with x A B R T X
  unfold actualWeakAreaDualDensity
  rw [R,T]
  exact actual_area_dual_convex_mix_density X.1 S0 S1 A B

#print axioms actual_affine_dual_blend_certificate
end AdS4CFT3.DiskQES.Angular
