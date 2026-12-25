import AdS4CFT3.D4FluxFiniteSphereCurrentWard
import AdS4CFT3.D4FluxKKGraviphotonCoupling

/-! # A normalized current three-point dictionary for charged KK scalar operators

For canonical M-theory fiber coordinate θ, charge q means e^{iqθ}.
For the 2π-periodic coordinate η=kθ downstairs, the corresponding boundary
topological charge is the integer m=q/k. The compact finite-sphere Ward
measurement then fixes C_{J_top O O†}/C_O=m/(4π) in the oriented real Ward
convention. In particular nonzero Hopf charge is not itself an ABJM monopole
number at k>1. Inputs: standard scalar/current conformal structure, current
Ward charge, and the holographic identification of the chosen scalar primary
with this KK packet. No free-field Wick value of its norm is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxTopologicalCurrentDictionary
open D4FluxKKGraviphotonCoupling (phase covariant)
open D4FluxFiniteSphereCurrentWard (flux twoPoint threeAmplitude tensorFlux)
def permitted (k:ℕ) (q:ℤ):Prop:=(k:ℤ)∣q
theorem charge (k:ℕ) [NeZero k] (q:ℤ) (H:permitted k q):∃!m:ℤ,q=(k:ℤ)*m:=by
  rcases H with ⟨m,M⟩
  have K:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  exact ⟨m,M,fun j J=>mul_left_cancel₀ K (J.symm.trans M)⟩
def unitCharge (k:ℕ) (q:ℤ):ℤ:=q/(k:ℤ)
theorem reconstruction (k:ℕ) (q:ℤ) (H:permitted k q):q=(k:ℤ)*unitCharge k q:=by
  unfold unitCharge;rw [mul_comm,Int.ediv_mul_cancel H]
theorem downphase (k:ℕ) (q:ℤ) (H:permitted k q) (θ:ℝ):phase q θ=phase (unitCharge k q) (k*θ):=by
  conv_lhs=>rw [reconstruction k q H]
  exact D4FluxKKGraviphotonCoupling.winding _ _ _
theorem downcoupling (k:ℕ) (q:ℤ) (H:permitted k q) (A:ℝ) (ψ v:ℂ):
    covariant q A ψ v=covariant (unitCharge k q) (k*A) ψ v:=by
  conv_lhs=>rw [reconstruction k q H]
  exact D4FluxKKGraviphotonCoupling.unit_potential _ _ _ _ _
def coefficient (k:ℕ) (q:ℤ) (C:ℝ):ℝ:=(unitCharge k q:ℝ)*C/(4*Real.pi)
theorem physical (k:ℕ) (q:ℤ) (H:permitted k q) (R r θ Δ C coeff:ℝ) (P:0<r) (L:r<R):
    (phase q θ=phase (unitCharge k q) (k*θ)) ∧
    (threeAmplitude R Δ coeff*tensorFlux R r θ=(unitCharge k q:ℝ)*twoPoint R Δ C ↔ coeff=coefficient k q C) := by
  refine ⟨downphase k q H θ,?_⟩
  rw [D4FluxFiniteSphereCurrentWard.actual R r θ (P.trans L) P L.ne]
  exact D4FluxFiniteSphereCurrentWard.normalization _ _ _ _ _ _ P L
theorem cover (k:ℕ) (q:ℤ) (H:permitted k q) (C:ℝ):
    (q:ℝ)*C/(4*Real.pi)=(k:ℝ)*coefficient k q C := by
  have E:(q:ℝ)=(k:ℝ)*(unitCharge k q:ℝ):=by exact_mod_cast reconstruction k q H
  rw [E,coefficient];ring
theorem opposite (k:ℕ) [NeZero k] (q:ℤ) (H:permitted k q) (C:ℝ):
    coefficient k (-q) C= -coefficient k q C := by
  have N:permitted k (-q):=dvd_neg.mpr H
  have G:=reconstruction k q H;have D:=reconstruction k (-q) N
  have K:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  have eq:unitCharge k (-q)= -unitCharge k q:=mul_left_cancel₀ K (by rw [←D,mul_neg,←G])
  simp [coefficient,eq] <;>ring
end AdS4CFT3.D4FluxTopologicalCurrentDictionary
#print axioms AdS4CFT3.D4FluxTopologicalCurrentDictionary.physical
