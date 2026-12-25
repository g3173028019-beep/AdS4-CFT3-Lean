import AdS4CFT3.D4FluxActualProtectedKKParticleLabels
import AdS4CFT3.D4FluxActualHolomorphicKKHaarBasis
/-! # Physical angular interpretation of individual positive particle labels

The positive particle alphabet is independently derived from the
actual gauge-ring coefficient space. Here each of its letters
is assigned its explicit pure-highest-charge Haar angular
representative. The degree-one light scalar kinetic exclusion
remains in force. This module does not claim all angular modes
are propagating light bulk particles. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedKKParticleDictionary
open D4FluxActualProtectedKKParticleLabels (Particle)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
open D4FluxActualHolomorphicKKHaarBasis (physicalBasis)
open D4FluxActualScalarWeakLensTower (lens layer_weak eigen weakLensEigen)
variable (k J:ℕ)

def particleWave (hk:0<k) (r:Particle k J):lens (weight r.val) k 0:=
  physicalBasis (weight r.val) k hk r.property.1 (⟨r.val,rfl⟩:degreeKRows (weight r.val))
theorem actual_angular_eigen (hk:0<k) (r:Particle k J):
    weakLensEigen k 0 (eigen (weight r.val)) (particleWave k J hk r).val:=
  layer_weak _ _ _ (particleWave k J hk r).property
theorem particle_energy (r:Particle k J):∃m:ℕ,0<m ∧ weight r.val=k*m ∧ m≤J:=by
  obtain ⟨m,H⟩:=r.property.1
  refine ⟨m,?_,H,?_⟩
  · by_contra! E
    have M:m=0:=by omega
    have V:=r.property.2.2
    rw [H,M,mul_zero] at V
    omega
  · have A:=r.property.2.1
    rw [H] at A
    by_cases K:k=0
    · have V:=r.property.2.2;rw [K,zero_mul] at A H;omega
    · exact Nat.le_of_mul_le_mul_left A (Nat.pos_of_ne_zero K)
end AdS4CFT3.D4FluxActualProtectedKKParticleDictionary
#print axioms AdS4CFT3.D4FluxActualProtectedKKParticleDictionary.actual_angular_eigen
