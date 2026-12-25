import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileRecoveryLimit
import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileLowerLimit
import AdS4CFT3.TwistedABJMActualSplitPhysicalWeakLimit
/-! # Actual finite-rank split saddle energy converges to its physical continuum value

Both independent bounds concern the same genuine common-shift original
Bethe saddle, with identical pair normalization. In particular the
coefficient is not inserted as an assumption on the microscopic root
sequence. This is the renormalized on-shell pair-plus-CS potential; the
signed Bethe sum and its handle weights are separate statements.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

theorem actual_split_physical_original_energy_limit(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):
    Tendsto (fun n=>actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n))
      atTop (𝓝 (Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi))) :=by
  let V:=Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro q h
    change q<V at h
    let mid:ℝ:=(q+V)/2
    have Q:mid<V:=by dsimp only [mid]; linarith only [h]
    have H:=actual_split_physical_original_energy_liminf θ P Bal hk S Q
    filter_upwards [H] with n hn
    change mid≤actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n) at hn
    show q<actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n)
    exact lt_of_lt_of_le (by dsimp only [mid]; linarith only [h]) hn
  · intro q h
    change V<q at h
    let mid:ℝ:=(q+V)/2
    have Q:V<mid:=by dsimp only [mid]; linarith only [h]
    have H:=actual_split_physical_original_energy_limsup k hk θ P Bal mid Q
    filter_upwards [H] with n hn
    have J:=hn (S n)
    show actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n)<q
    exact lt_of_le_of_lt J (by dsimp only [mid]; linarith only [h])

theorem actual_split_physical_chosen_original_energy_limit(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    Tendsto (fun n=>actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n)
        (actualSplitPhysicalFamily k hk θ P Bal n))
      atTop (𝓝 (Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi))) :=
  actual_split_physical_original_energy_limit k hk θ P Bal
    (actualSplitPhysicalFamily k hk θ P Bal)

#print axioms actual_split_physical_original_energy_limit
#print axioms actual_split_physical_chosen_original_energy_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
