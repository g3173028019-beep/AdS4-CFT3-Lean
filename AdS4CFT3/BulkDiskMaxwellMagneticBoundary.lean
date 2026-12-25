import AdS4CFT3.BulkDiskMaxwellTopologicalFlux

/-! # Equal pointwise stresses, not only equal values on a disk
The Lorentzian Hodge rotation exchanges radial current and purely
tangential flux with no change in the physical covariant stress.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell.Magnetic

theorem dual_norm (L z : ℝ) (j : Mode) :
    normB L z j= -2*(z^2/L^2)^2*fluxSquare j := by
  simp [normB,Fin.sum_univ_four,sign,strength,form,frame,fluxSquare]; ring

theorem dual_contraction (j : Mode) (U V : Vec) :
    mink (fiberB j U) (fiberB j V)=mink (fiber j U) (fiber j V)-fluxSquare j*mink U V := by
  simp [mink,fiberB,form,fiber,field,cov,frame,fluxSquare]; ring

theorem dual_stress {L : ℝ} (LP : 0<L) (g2 : ℝ) (j : Mode) (X U V : Vec) (Z : 0<X 3) :
    stressB L g2 j X U V=tensor L g2 j X U V := by
  unfold stressB tensor; rw [dual_norm,norm_contracted,dual_contraction]; unfold metric
  congr 1; field_simp [LP.ne',Z.ne'] <;> ring

def modularEnergy (L g2 R : ℝ) (j : Mode) := 2*π*∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,
  sliceVolume L z ρ*stressB L g2 j (v4 0 ρ 0 z) (futureNormal L z) (boost R (v4 0 ρ 0 z))

theorem equal_bulk {L R : ℝ} (LP : 0<L) (rp : 0<R) (g2 : ℝ) (j : Mode) :
    modularEnergy L g2 R j=boostEnergy L g2 R j := by
  unfold modularEnergy boostEnergy
  apply congrArg (fun t:ℝ=>2*π*t)
  apply intervalIntegral.integral_congr_uIoo; intro z Z; rw [uIoo_of_le rp.le] at Z
  apply intervalIntegral.integral_congr; intro ρ _
  have P : 0<(v4 0 ρ 0 z) 3 := by simpa [v4] using Z.1
  exact congrArg (fun v:ℝ=>sliceVolume L z ρ*v) (dual_stress LP g2 j (v4 0 ρ 0 z) (futureNormal L z) (boost R (v4 0 ρ 0 z)) P)

#print axioms dual_stress
#print axioms equal_bulk
end AdS4CFT3.BulkDiskModular.Maxwell.Magnetic
