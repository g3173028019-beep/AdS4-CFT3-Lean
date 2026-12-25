import AdS4CFT3.MellinDoublePole
import AdS4CFT3.MellinAnomalous
/-! # Protected input to unprotected double-trace prediction, with M2 flux
The CFT interpretation uses the standard Mellin right-contour prescription
and the nondegenerate singlet lightcone OPE at V=1. The Barnes integrals,
local logarithmic pole and relative couplings are checked separately.
There is no independent microscopic *unprotected* finite-N construction here. -/
namespace AdS4CFT3.MellinUnprotectedBridge
open Real Filter MellinWardAnsatz MellinWardCertificate MellinAnomalous
open MellinDoublePole MellinExchangeMoment
open scoped Topology
noncomputable section

theorem line_clean (v:ℝ):clean (line v) ∧ clean (complement v):=by
  refine ⟨qa v,?_⟩
  have hr:(complement v).re=3/2:=by unfold complement;rw [Complex.sub_re,line_re];norm_num
  exact MellinNormalization.lineReg hr
theorem actual_log {U:ℝ} (hU:0<U) (v:ℝ) (l:ℂ) :
    Tendsto (fun s:ℂ=>(s-2)*(powU U s-(U:ℂ))*Complex.Gamma (1-s/2)^2*pref l (line v) s)
      (𝓝[≠] 2) (𝓝 (2*(U:ℂ)*(log U:ℂ)*pref l (line v) 2)) :=
  log_residue hU (line_clean v).1 (line_clean v).2 (by rw [line_re];norm_num) l

/-- Every universally Ward-compatible normalized member of the full
two-derivative Witten ansatz predicts the same singlet anomalous dimension. -/
theorem stress_to_long (q:Par ℂ) (cT:ℝ) (γ:ℂ) (w:Ward q)
    (normal:∀σ τ:ℂ,MellinNormalization.coeff q.sc 1 σ τ=(64/cT:ℝ)*StressGlue.Y₁₁ σ τ)
    (ope:logCoeff q.sc=(2/35:ℂ)*γ/2) :
    q=phys (MellinNormalization.coupling cT:ℂ) ∧ γ= -1120/((π:ℂ)^2*(cT:ℂ)):=by
  have hq:=(MellinWardCertificate.normalized q cT).1 ⟨w,normal⟩
  refine ⟨hq,?_⟩
  rw [hq] at ope
  exact (unprotected cT γ).1 ope

theorem m2 {k N:ℕ} {R ell:ℝ} (hk:0<k) (hR:0<R) (he:0<ell) (hn:0<N)
    (hf:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N) :
    -1120/(π^2*STUContact.bootstrapCT (R/2) (Gravity.reducedNewton ell R k))=
    -105/(2*π*sqrt (2*(k:ℝ)*(N:ℝ)^3)):=by
  have h:=StressRadialBridge.m2 hk hR he hn hf
  unfold StressRadialBridge.fluxLaw at h
  calc
    _= -35/(8*π^2)*(256/STUContact.bootstrapCT (R/2) (Gravity.reducedNewton ell R k)):=by ring
    _=_:=by rw [h];field_simp [pi_ne_zero,show sqrt (2*(k:ℝ)*(N:ℝ)^3)≠0 by positivity];ring
#print axioms stress_to_long
#print axioms m2
end
end AdS4CFT3.MellinUnprotectedBridge
