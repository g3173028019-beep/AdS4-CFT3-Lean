import AdS4CFT3.D4FluxSeparatedFermionCoefficients
import Mathlib.Basic.Complex.Basic

/-! # The signed first-order physical fields of a round M2 spinor harmonic

Apply the ordinary internal Dirac wave (or its actual jet from the
separate lens-space module) to the two distinct linear field equations.
The 11d equations supply the two universal Freund–Rubin shifts, not the
mass of any individual mode. In particular a gauge massless external
gravitino has nonzero |μL|=1. The other two transverse vector-spinor
branches do not use the ordinary spinor operator and are not included.
-/
noncomputable section
namespace AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
def angularValue (r:ℕ) (R:ℝ) (p:Bool):ℂ:=(signed r p:ℂ)/(R:ℂ)
def externalRS (R:ℝ) (u Du:V):V:=(R:ℂ) • Du+(7/2:ℂ) • u
def canonicalRS (R:ℝ) (u Du:V):V:=(1/2:ℂ) • (externalRS R u Du-(2:ℂ) • u)
def traceDirac (R:ℝ) (u Du:V):V:=(1/2:ℂ) • ((R:ℂ) • Du-(9/2:ℂ) • u)
def dimensionlessM (r:ℕ) (p:Bool):ℂ:=rawRS r p
theorem radius_times {R:ℝ} (hR:R≠0) (r:ℕ) (p:Bool) (u Du:V)
    (E:Du=angularValue r R p • u):(R:ℂ) • Du=(signed r p:ℂ) • u:=by
  have h:(R:ℂ)≠0:=by exact_mod_cast hR
  have z:(R:ℂ)*angularValue r R p=(signed r p:ℂ):=by unfold angularValue;field_simp
  rw [E,smul_smul,z]
theorem raw_mass {R:ℝ} (hR:R≠0) (r:ℕ) (p:Bool) (u Du:V)
    (E:Du=angularValue r R p • u):externalRS R u Du=dimensionlessM r p • u :=by
  have z:(signed r p:ℂ)+7/2=dimensionlessM r p:=by
    unfold dimensionlessM
    have e:=congrArg (fun q:ℚ=>(q:ℂ)) (coefficients r p).1
    push_cast at e;exact e
  rw [externalRS,radius_times hR r p u Du E,←add_smul,z]
theorem first_order {R:ℝ} (hR:R≠0) (r:ℕ) (p:Bool) (u Du:V)
    (E:Du=angularValue r R p • u):canonicalRS R u Du=(rsMass r p:ℂ) • u ∧
      traceDirac R u Du=(chiMass r p:ℂ) • u :=by
  have z:(dimensionlessM r p-2)/2=(rsMass r p:ℂ):=by
    unfold dimensionlessM
    have e:=congrArg (fun q:ℚ=>(q:ℂ)) (coefficients r p).2.1
    push_cast at e;exact e
  have t:((signed r p:ℂ)-9/2)/2=(chiMass r p:ℂ) :=by
    have e:=congrArg (fun q:ℚ=>(q:ℂ)) (coefficients r p).2.2
    push_cast at e;exact e
  have half (c:ℂ):(1/2:ℂ)*c=c/2:=by ring
  constructor
  · rw [canonicalRS,raw_mass hR r p u Du E,←sub_smul,smul_smul,half,z]
  · rw [traceDirac,radius_times hR r p u Du E,←sub_smul,smul_smul,half,t]
theorem wave {R:ℝ} (hR:R≠0) (r:ℕ) (p:Bool) (u Du:V)
    (E:Du=angularValue r R p • u) (K:V→ₗ[ℂ] V):
    (K u-canonicalRS R u Du=0 ↔ K u=(rsMass r p:ℂ) • u) ∧
    (K u-traceDirac R u Du=0 ↔ K u=(chiMass r p:ℂ) • u) :=by
  rcases first_order hR r p u Du E with ⟨a,b⟩
  rw [a,b];exact ⟨sub_eq_zero,sub_eq_zero⟩
theorem bottom:
    rsMass 0 false= -1 ∧ dimensionlessM 0 false=0 ∧
    chiMass 0 true= -1/2 ∧ 3/2-|chiMass 0 true|=1 ∧
    chiMass 1 true=0 ∧ energy (chiMass 1 true)=3/2 :=by
  norm_num [rsMass,dimensionlessM,rawRS,chiMass,energy]
theorem gauge_threshold (r:ℕ) (p:Bool):dimensionlessM r p=0 ↔r=0 ∧p=false :=by
  simpa [dimensionlessM] using raw_zero r p
end AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
#print axioms AdS4CFT3.D4FluxFreundRubinSpinorMassOperators.first_order
