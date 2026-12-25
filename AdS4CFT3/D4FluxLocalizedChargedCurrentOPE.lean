import AdS4CFT3.D4FluxHopfFIAsymptotic
import AdS4CFT3.D4FluxTopologicalCurrentExchange
import AdS4CFT3.M2UnitGNOCurrentLimitCore
import AdS4CFT3.M2UnitGNOSingleParticleResponse

/-! # A boundary determination of the charged scalar/current OPE

Use the exact q/k finite-sphere Ward residue together with the localized
FI susceptibility. This route makes no use of a bulk Killing vector:
at rank one it gives q²/16 exactly. Its fixed-k large-rank leading term
is precisely that from the 11d mixed graviphoton. Retain the one historical
single-mass Hessian asymptotic as one explicit input in this direct-check
layer; all other FI calibration, including both mass directions and
finite-N positivity of the undeformed partition, comes from imported
independently proved boundary theorems. The exact rank-one result does
not use the asymptotic input. -/
noncomputable section
namespace AdS4CFT3.D4FluxLocalizedChargedCurrentOPE
open Real Filter Gravity
open scoped Topology
open MassGas.TwoSource (localizedTauTop axialHessianRate)
open D4FluxHopfFIAsymptotic (growth tauLeading backgrounds bulk)
open D4FluxTopologicalCurrentDictionary (permitted unitCharge coefficient)
open D4FluxTopologicalCurrentExchange (normalized)
def J (k n:ℕ):ℝ:=localizedTauTop k n/(4*π^2)
def square (k n:ℕ) (q:ℤ):ℝ:=(unitCharge k q:ℝ)^2/(4*localizedTauTop k n)
theorem measured (k n:ℕ) (q:ℤ) (S:ℝ) (s:0<S) (t:0<localizedTauTop k n):
    normalized (coefficient k q S) S (J k n)^2=square k n q :=by
  have j:0<J k n:=by unfold J;positivity
  rw [D4FluxTopologicalCurrentExchange.measured_square _ _ _ _ s j,J,square]
  field_simp [pi_ne_zero,t.ne'] <;>ring
theorem charge_relation (k:ℕ) (q:ℤ) (H:permitted k q):
    (q:ℝ)=(k:ℝ)*(unitCharge k q:ℝ):=by exact_mod_cast D4FluxTopologicalCurrentDictionary.reconstruction k q H
/-- Exact free-orbifold rank-one two-point derivative plus the current
Ward tensor, not evaluation of a large-N formula at N=1. -/
theorem one (k:ℕ) (K:0<k) (q:ℤ) (H:permitted k q):
    square k 1 q=(q:ℝ)^2/16 :=by
  rw [square,MassGas.TwoSource.unit_GNO_rank_one_ward K,charge_relation k q H]
  have kn:(k:ℝ)≠0:=by positivity
  field_simp [kn] <;>ring
theorem leading {k:ℕ} (K:0<k) (q:ℤ) (H:permitted k q) (rate:axialHessianRate k):
    Tendsto (fun n=>growth n*square k n q) atTop (𝓝 (3*π*(q:ℝ)^2/(64*sqrt (2*(k:ℝ))))) :=by
  have B:Tendsto (fun n=>localizedTauTop k n/growth n) atTop (𝓝 (tauLeading k)):=
    MassGas.TwoSource.all_level_topological_tau_of_axial K rate
  have l:0<tauLeading k:=D4FluxHopfFIAsymptotic.positive_leading K
  have h:=(tendsto_const_nhds (x:=(unitCharge k q:ℝ)^2/4)).div B l.ne'
  have val:((unitCharge k q:ℝ)^2/4)/tauLeading k=3*π*(q:ℝ)^2/(64*sqrt (2*(k:ℝ))):=by
    rw [tauLeading,charge_relation k q H]
    have kn:(k:ℝ)≠0:=by positivity
    have root:0<sqrt (2*(k:ℝ)):=by positivity
    field_simp [kn,pi_ne_zero,root.ne'] <;>ring
  rw [val] at h;apply h.congr;intro n
  simp only [Pi.div_apply,square,div_div_eq_mul_div];ring
/-- The same fixed-k family has two independent derivations: from the
original S³ localized source and from metric/dual-form mixing. -/
theorem independent_normalizations {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell)
    (rate:axialHessianRate k):
    Tendsto (fun n=>(localizedTauTop k n-bulk k R ell n)/growth n) atTop (𝓝 0) ∧
    Tendsto (fun n=>localizedTauTop k n/bulk k R ell n) atTop (𝓝 1) :=
  D4FluxHopfFIAsymptotic.match_tau K H _ (MassGas.TwoSource.all_level_topological_tau_of_axial K rate)
end AdS4CFT3.D4FluxLocalizedChargedCurrentOPE
#print axioms AdS4CFT3.D4FluxLocalizedChargedCurrentOPE.one
#print axioms AdS4CFT3.D4FluxLocalizedChargedCurrentOPE.leading
#print axioms AdS4CFT3.D4FluxLocalizedChargedCurrentOPE.independent_normalizations
