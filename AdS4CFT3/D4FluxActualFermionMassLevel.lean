import AdS4CFT3.D4FluxFreundRubinSpinorMassOperators

/-! # Signed local Freund–Rubin fermion masses at common OSp level

The two ordinary external RS and two ordinary internal
trace equations have distinct shift operators. The
transverse internal spinor-vector equation instead uses
the signed mass (3/2−R D_RS)/2, already verified in the
actual spherical vector-spinor residual. Apply the
standard AdS fermion energy relation Δ=3/2+|μL|,
assigning the six common levels from the signed wave
operators rather than a prescribed energy-shift table.

The r=0 positive ordinary trace spinor has μL=−1/2
and is not the degree-r=N+1 bulk propagating branch.
The conventional exclusion of the singleton and the
choice of the standard bulk boundary spectrum remain
explicit physical boundary input. External gravitino
gauge shortening is determined separately by its actual
raw shift, not by setting canonical μ to zero.
-/
namespace AdS4CFT3.D4FluxActualFermionMassLevel
open D4FluxFreundRubinSpinorMassOperators

def rsComponentMass (p:ℕ) (s:Bool):ℚ:=(3/2-signed p s)/2

theorem rsComponent_sign (p:ℕ):
    rsComponentMass p true= -((p:ℚ)+2)/2 ∧rsComponentMass p false=((p:ℚ)+5)/2:=by
  constructor <;>simp [rsComponentMass,signed] <;>ring

theorem light_gravitino (N:ℕ):
    energy (rsMass N false)=((N:ℚ)+5)/2:=by
  have H:0≤((N:ℚ)+2)/2:=by positivity
  change 3/2+|-((N:ℚ)+2)/2|=_
  rw [neg_div,abs_neg,abs_of_nonneg H]
  ring

theorem heavy_gravitino (N:ℕ) (hN:1≤N):
    energy (rsMass (N-1) true)=((N:ℚ)+7)/2:=by
  have H:0≤(((N-1:ℕ):ℚ)+5)/2:=by positivity
  change 3/2+|(((N-1:ℕ):ℚ)+5)/2|=_
  rw [abs_of_nonneg H,Nat.cast_sub hN,Nat.cast_one]
  ring

theorem light_trace (N:ℕ):
    energy (chiMass (N+1) true)=((N:ℚ)+3)/2:=by
  have H:chiMass (N+1) true=(N:ℚ)/2:=by simp [chiMass]
  rw [H,energy,abs_of_nonneg (by positivity:(0:ℚ)≤(N:ℚ)/2)]
  ring

theorem heavy_trace (N:ℕ) (hN:2≤N):
    energy (chiMass (N-2) false)=((N:ℚ)+9)/2:=by
  have H:0≤(((N-2:ℕ):ℚ)+8)/2:=by positivity
  change 3/2+|-(((N-2:ℕ):ℚ)+8)/2|=_
  rw [neg_div,abs_neg,abs_of_nonneg H,Nat.cast_sub hN,Nat.cast_ofNat]
  ring

theorem light_transverse (N:ℕ):
    energy (rsComponentMass N true)=((N:ℚ)+5)/2:=by
  have e:rsComponentMass N true=rsMass N false:=(rsComponent_sign N).1
  rw [e,light_gravitino]
theorem heavy_transverse (N:ℕ) (hN:2≤N):
    energy (rsComponentMass (N-1) false)=((N:ℚ)+7)/2:=by
  have e:rsComponentMass (N-1) false=rsMass (N-1) true:=(rsComponent_sign (N-1)).2
  rw [e,heavy_gravitino N (by omega)]

theorem all_six_energies (N:ℕ):
    energy (rsMass N false)=((N:ℚ)+5)/2 ∧
    (1≤N→energy (rsMass (N-1) true)=((N:ℚ)+7)/2) ∧
    energy (chiMass (N+1) true)=((N:ℚ)+3)/2 ∧
    (1≤N→energy (rsComponentMass N true)=((N:ℚ)+5)/2) ∧
    (2≤N→energy (rsComponentMass (N-1) false)=((N:ℚ)+7)/2) ∧
    (2≤N→energy (chiMass (N-2) false)=((N:ℚ)+9)/2):=
  ⟨light_gravitino N,heavy_gravitino N,light_trace N,fun _=>light_transverse N,
    heavy_transverse N,heavy_trace N⟩

theorem physical_edge:
    rawRS 0 false=0 ∧rsMass 0 false= -1 ∧energy (rsMass 0 false)=5/2 ∧
    chiMass 1 true=0 ∧energy (chiMass 1 true)=3/2 ∧
    chiMass 0 true= -1/2:=by
  norm_num [rawRS,rsMass,energy,chiMass]

theorem no_other_external_RS_shortening (N:ℕ):
    rawRS N false=0↔N=0:=by simp [raw_zero]
theorem massive_heavy_RS (N:ℕ):rawRS N true≠0:=by
  intro H
  have T:=raw_zero N true |>.mp H
  exact Bool.noConfusion T.2
theorem no_other_trace_zero (N:ℕ):chiMass (N+1) true=0↔N=0:=by
  rw [massless_dirac]
  simp

end D4FluxActualFermionMassLevel
#print axioms AdS4CFT3.D4FluxActualFermionMassLevel.all_six_energies
