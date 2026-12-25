import AdS4CFT3.TwistedActualHandleModes

/-! # Genuine equal-charge genus-three vacuum and the round-sphere free energy

The selected exact all-rank k=1 Bethe vacuum has an unconditional
microscopic weight limit. This compares the original single-vacuum handle
with the reduced round S³ partition function; it is not a dominance result
for the sum over all Bethe orbits. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter AdS4CFT3.TwistedContinuumCertificate
open scoped Topology

theorem genuine_handle_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N)):
    Tendsto (fun N=>Real.log ‖handleAt 1 (hol (w N))‖/scaleV N) atTop
      (𝓝 (4*Real.pi^2*rho0/3)) :=
  genuine_handle_from_modes w S
    (fun k n=>genuine_vector_mode w S (cutoffRadius_pos k) n)
    (fun k n=>genuine_chiral_mode w S (cutoffRadius_pos k) n)

theorem genuine_genus_three_over_round :
    Tendsto (fun N:ℕ=>Real.log ‖handleAt 1 (hol (genuineVacuum N))‖/
      (-Real.log (QuantumGas.reducedPartition 1 N))) atTop (𝓝 2) :=
  genuine_handle_round_ratio genuineVacuum genuineVacuum_state
    (fun k n=>genuine_vector_mode genuineVacuum genuineVacuum_state (cutoffRadius_pos k) n)
    (fun k n=>genuine_chiral_mode genuineVacuum genuineVacuum_state (cutoffRadius_pos k) n)

#print axioms genuine_handle_limit
#print axioms genuine_genus_three_over_round
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
