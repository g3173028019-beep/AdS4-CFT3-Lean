import AdS4CFT3.DiskQESAngularPhaseOrthogonality
import AdS4CFT3.DiskQESAngularPhaseMeasuredMode

/-!
# Physical phase-resolved cross and affine-source projection

The entire two-dimensional cross density projects with the
same relative-phase factor as the affine force pairing.
For matched nonzero modes it is cos(α−β); for matched zero
modes it is the product of the two constant cosine factors.
For unmatched modes both quantities vanish. Hence the actual
weak Green identity is preserved for arbitrary independent
incoming and test phases with their genuine finite energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def phaseRelativeWeight (n : ℕ) (α β : ℝ) := if n=0 then cos α*cos β else cos (α-β)

def phaseMeasuredCross (n m : ℕ) (α β : ℝ) (u v : ℝ→ℝ) :=
  fullCross (phaseModeR n α u) (phaseModeA n α u) (phaseModeR m β v) (phaseModeA m β v)

def phaseSourcePair (n m : ℕ) (α β : ℝ) (j v : ℝ→ℝ) (x : ℝ×ℝ) :=
  j x.1*cos ((n:ℝ)*x.2+α)*v x.1*cos ((m:ℝ)*x.2+β)

theorem phase_modal_cross_inner (n m : ℕ) (α β : ℝ) (u v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),phaseMeasuredCross n m α β u v (t,φ))=
      (radialWeight t*deriv u t*deriv v t)*phasedCosineFactor n m α β+
      ((n:ℝ)*m*angularWeight t*u t*v t)*phasedSineFactor n m α β := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  let f:=fun φ:ℝ=>(radialWeight t*deriv u t*deriv v t)*(cos ((n:ℝ)*φ+α)*cos ((m:ℝ)*φ+β))
  let g:=fun φ:ℝ=>((n:ℝ)*m*angularWeight t*u t*v t)*(sin ((n:ℝ)*φ+α)*sin ((m:ℝ)*φ+β))
  have A:Continuous f:=by unfold f;fun_prop
  have B:Continuous g:=by unfold g;fun_prop
  have E:(fun φ:ℝ=>phaseMeasuredCross n m α β u v (t,φ))=fun φ=>f φ+g φ:=by
    funext φ;unfold phaseMeasuredCross fullCross phaseModeR phaseModeA crossDensity f g;ring
  rw [E,intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _)]
  unfold f g
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,phased_cosine_product,phased_sine_product]

theorem phase_modal_source_inner (n m : ℕ) (α β : ℝ) (j v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),phaseSourcePair n m α β j v (t,φ))=
      (j t*v t)*phasedCosineFactor n m α β := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have E:(fun φ:ℝ=>phaseSourcePair n m α β j v (t,φ))=
      fun φ=>(j t*v t)*(cos ((n:ℝ)*φ+α)*cos ((m:ℝ)*φ+β)):=by
    funext φ;unfold phaseSourcePair;ring
  rw [E,intervalIntegral.integral_const_mul,phased_cosine_product]

theorem phase_cross_inner_rescale (n m : ℕ) (α β : ℝ) (u v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),phaseMeasuredCross n m α β u v (t,φ))=
      phaseRelativeWeight n α β*(∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n m u v (t,φ)) := by
  rw [phase_modal_cross_inner]
  by_cases N:n=0
  · subst n;rw [zero_modal_cross_inner]
    unfold phaseRelativeWeight phasedCosineFactor phasedSineFactor
    by_cases M:m=0
    · subst m;simp [modeWeakPair];ring
    · have P:0≠m:=Ne.symm M
      simp [P,M]
  · rw [modalMeasuredCross_inner (Nat.pos_of_ne_zero N) u v t]
    unfold phaseRelativeWeight phasedCosineFactor phasedSineFactor
    by_cases E:n=m
    · subst m;simp [N];ring
    · simp [E,N]

theorem phase_source_inner_rescale (n m : ℕ) (α β : ℝ) (j v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),phaseSourcePair n m α β j v (t,φ))=
      phaseRelativeWeight n α β*(∫φ in Ioc (0:ℝ) (2*π),modalSourcePair n m j v (t,φ)) := by
  rw [phase_modal_source_inner]
  by_cases N:n=0
  · subst n;rw [zero_modal_source_inner]
    unfold phaseRelativeWeight phasedCosineFactor
    by_cases M:m=0
    · subst m;simp;ring
    · have P:0≠m:=Ne.symm M
      simp [M,P]
  · rw [modalSourcePair_inner (Nat.pos_of_ne_zero N) j v t]
    unfold phaseRelativeWeight phasedCosineFactor
    by_cases E:n=m
    · subst m;simp [N];ring
    · simp [E,N]

theorem phase_cross_disk_rescale (n m : ℕ) (α β : ℝ) (u v : ℝ→ℝ)
    (I : Integrable (phaseMeasuredCross n m α β u v) diskMeasure)
    (J : Integrable (modalMeasuredCross n m u v) diskMeasure):
    (∫x,phaseMeasuredCross n m α β u v x ∂diskMeasure)=
      phaseRelativeWeight n α β*(∫x,modalMeasuredCross n m u v x ∂diskMeasure) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,integral_prod _ J,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  exact phase_cross_inner_rescale n m α β u v t

theorem phase_source_disk_rescale (n m : ℕ) (α β : ℝ) (j v : ℝ→ℝ)
    (I : Integrable (phaseSourcePair n m α β j v) diskMeasure)
    (J : Integrable (modalSourcePair n m j v) diskMeasure):
    (∫x,phaseSourcePair n m α β j v x ∂diskMeasure)=
      phaseRelativeWeight n α β*(∫x,modalSourcePair n m j v x ∂diskMeasure) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,integral_prod _ J,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  exact phase_source_inner_rescale n m α β j v t

#print axioms phase_cross_disk_rescale
#print axioms phase_source_disk_rescale
end AdS4CFT3.DiskQES.Angular
