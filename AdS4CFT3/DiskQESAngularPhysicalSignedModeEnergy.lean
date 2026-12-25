import AdS4CFT3.DiskQESAngularPhysicalProductParseval

/-!
# True signed-mode projection and exact completed Jacobi energy
The measured signed integer cosine/sine energy is even in
the frequency. At nonnegative frequency these are exactly
the previously verified true cosine/sine moments used in
the physical weak/strong mode equation. Thus each actual
signed weighted component energy density is integrable.
Applying the genuine full physical product Parseval theorem
to both L² components yields an exact countable decomposition
of the actual completed Jacobi energy, not a finite
Galerkin surrogate or an assumed modal completeness.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem physical_signed_cos_neg (z : ℝ×ℝ→ℝ) (m : ℤ):
    physicalSignedCosMoment z (-m)=physicalSignedCosMoment z m := by
  funext t
  unfold physicalSignedCosMoment circleRealCosMoment
  simp_rw [Int.cast_neg,neg_mul,cos_neg]

theorem physical_signed_sin_neg (z : ℝ×ℝ→ℝ) (m : ℤ):
    physicalSignedSinMoment z (-m)=fun t=> -physicalSignedSinMoment z m t := by
  funext t
  unfold physicalSignedSinMoment circleRealSinMoment
  simp_rw [Int.cast_neg,neg_mul,sin_neg,mul_neg,integral_neg]

theorem physical_signed_density_neg (z : ℝ×ℝ→ℝ) (m : ℤ):
    physicalSignedMomentDensity z (-m)=physicalSignedMomentDensity z m := by
  funext t
  unfold physicalSignedMomentDensity
  rw [physical_signed_cos_neg,physical_signed_sin_neg]
  change (physicalSignedCosMoment z m t)^2+(-physicalSignedSinMoment z m t)^2=_
  rw [neg_sq]

theorem physical_signed_cos_nat (z : ℝ×ℝ→ℝ) (q : ℕ):
    physicalSignedCosMoment z (q:ℤ)=weakPointwiseCosMoment z q 0 := by
  funext t
  unfold physicalSignedCosMoment circleRealCosMoment weakPointwiseCosMoment
  simp_rw [Int.cast_natCast,add_zero]

theorem physical_signed_sin_nat (z : ℝ×ℝ→ℝ) (q : ℕ):
    physicalSignedSinMoment z (q:ℤ)=weakPointwiseSinMoment z q 0 := by
  funext t
  unfold physicalSignedSinMoment circleRealSinMoment weakPointwiseSinMoment
  simp_rw [Int.cast_natCast,add_zero]

theorem physical_signed_density_nat (z : ℝ×ℝ→ℝ) (q : ℕ):
    physicalSignedMomentDensity z (q:ℤ)=fun t=>
      (weakPointwiseCosMoment z q 0 t)^2+(weakPointwiseSinMoment z q 0 t)^2 := by
  funext t
  unfold physicalSignedMomentDensity
  rw [physical_signed_cos_nat,physical_signed_sin_nat]

theorem actual_physical_signed_density_integrable {z : ℝ×ℝ→ℝ} (Z : MemLp z 2 diskMeasure) (m : ℤ):
    IntegrableOn (physicalSignedMomentDensity z m) (Ioo (0:ℝ) 1) volume := by
  have C:IntegrableOn (fun t=>(weakPointwiseCosMoment z m.natAbs 0 t)^2) (Ioo (0:ℝ) 1) volume:=
    actual_cos_mode_L2 Z m.natAbs 0
  have S:IntegrableOn (fun t=>(weakPointwiseSinMoment z m.natAbs 0 t)^2) (Ioo (0:ℝ) 1) volume:=by
    rw [actual_global_sin_moment_eq_cos]
    exact actual_cos_mode_L2 Z m.natAbs (0-π/2)
  have N:IntegrableOn (physicalSignedMomentDensity z (m.natAbs:ℤ)) (Ioo (0:ℝ) 1) volume:=by
    rw [physical_signed_density_nat]
    exact C.add S
  rcases Int.natAbs_eq m with E|E
  · convert N using 1
    rw [←E]
  · have J:physicalSignedMomentDensity z m=physicalSignedMomentDensity z (m.natAbs:ℤ):=
      (congrArg (physicalSignedMomentDensity z) E).trans (physical_signed_density_neg z _)
    rwa [J]

def physicalSignedWeakModeEnergy (u : DiskEnergyHilbert) (m : ℤ) :=
  (1/(4*π))*(∫t in Ioo (0:ℝ) 1,physicalSignedMomentDensity (u 0) m t+
    physicalSignedMomentDensity (u 1) m t)

theorem physical_signed_weak_mode_energy_even (u : DiskEnergyHilbert) (m : ℤ):
    physicalSignedWeakModeEnergy u (-m)=physicalSignedWeakModeEnergy u m := by
  unfold physicalSignedWeakModeEnergy
  rw [physical_signed_density_neg,physical_signed_density_neg]

theorem actual_complete_weak_gradient_parseval (u : DiskEnergyHilbert):
    HasSum (physicalSignedWeakModeEnergy u) (∫x,weakJacobiDensity u x ∂diskMeasure) := by
  have R:=actual_physical_product_parseval (Lp.memLp (u 0))
  have A:=actual_physical_product_parseval (Lp.memLp (u 1))
  have E:=R.add A
  have E0:=E.const_smul (1/(4*π):ℝ)
  have H:HasSum (physicalSignedWeakModeEnergy u)
      ((1/(4*π):ℝ) • ((2*π)*(∫x,(u 0 x)^2 ∂diskMeasure)+(2*π)*(∫x,(u 1 x)^2 ∂diskMeasure))):=by
    apply E0.congr_fun
    intro m
    unfold physicalSignedWeakModeEnergy
    have RI:=actual_physical_signed_density_integrable (Lp.memLp (u 0)) m
    have AI:=actual_physical_signed_density_integrable (Lp.memLp (u 1)) m
    rw [integral_add RI AI,smul_eq_mul]
  have I0:= (Lp.memLp (u 0)).integrable_sq
  have I1:= (Lp.memLp (u 1)).integrable_sq
  have X:((1/(4*π):ℝ) • ((2*π)*(∫x,(u 0 x)^2 ∂diskMeasure)+(2*π)*(∫x,(u 1 x)^2 ∂diskMeasure)))=
      ∫x,weakJacobiDensity u x ∂diskMeasure:=by
    unfold weakJacobiDensity
    rw [integral_div,integral_add I0 I1,smul_eq_mul]
    field_simp [pi_ne_zero] <;>ring
  exact X ▸ H

#print axioms actual_complete_weak_gradient_parseval
end AdS4CFT3.DiskQES.Angular
