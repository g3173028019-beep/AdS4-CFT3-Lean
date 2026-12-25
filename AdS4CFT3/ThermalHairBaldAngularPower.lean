import AdS4CFT3.ThermalHairPositiveAngularWork
import AdS4CFT3.ThermalHairSusceptibilityDisk

/-!
# The true Schwarzschild angular pencil in the half-plane work bound

Translate the original angular KG pencil to the areal energy current.
The lapse is exactly one, so the angular eigenvalue contributes λ to
the effective potential and nothing to the kinetic time weight.
The advanced-time boundary condition is stated with the areal optical
clock; no bound on a nonrotated static-time phase at the tip is used.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ κ s ω lam ah bh : ℝ} {f u v : ℝ→ℝ} {z x y : QBFTrace}

lemma qResolved_bald_angular_pencil (Q : QSchwFrequencyPair R lam s ω u v) :
    QArealWavePair R s ω (fun _=>1) (qSchwF R) (fun r=>qSchwPotential r+lam) u v := by
  have weight (r : ℝ) : qArealTimeWeight (fun _=>1) (qSchwF R) r=qSchwTimeWeight R r:=by
    simp [qArealTimeWeight,qArealSpeed,qSchwTimeWeight]
  have X:qArealLoadX (fun _=>1) (qSchwF R) (fun r=>qSchwPotential r+lam) s ω u v=qSchwFrequencyLoadX R lam s ω u v:=by
    funext r; simp only [qArealLoadX,qSchwFrequencyLoadX,weight,qSchwAngularPotential]
  have Y:qArealLoadY (fun _=>1) (qSchwF R) (fun r=>qSchwPotential r+lam) s ω u v=qSchwFrequencyLoadY R lam s ω u v:=by
    funext r; simp only [qArealLoadY,qSchwFrequencyLoadY,weight,qSchwAngularPotential]
  constructor
  · rw [X]; exact Q.realPart
  · rw [Y]; exact Q.imagPart

theorem qResolved_bald_all_angular (N : QArealOpticalEnd R (fun _=>1) (qSchwF R))
    (A : QBFStabilityReference R μ (fun _=>1) (qSchwF R) qSchwPotential f z)
    (S : 0<s) (L : 0≤lam) (Q : QSchwFrequencyPair R lam s ω u v)
    (I : QArealIngoingPair R s ω (fun _=>1) (qSchwF R) u v ah bh)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) (B : 0<qMixedDriveSquare κ x y) :
    s*(κ-z.response/z.source)*qDrivenResponseNorm κ x y≤s*qMixedSusceptReal κ x y-ω*qMixedSusceptImag κ x y := by
  rw [qDriven_modulus B.ne',qDriven_power_transfer,←mul_div_assoc]
  exact (div_le_div_iff_of_pos_right B).mpr
    (qResolved_positive_angular_work (L:=fun _=>lam) N A S (qResolved_bald_angular_pencil Q) (fun _ _=>L) I X Y)

#print axioms qResolved_bald_all_angular
end
end AdS4CFT3.Scalar.Thermal
