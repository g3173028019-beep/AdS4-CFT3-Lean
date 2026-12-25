import AdS4CFT3.BulkDiskRNLeadingEntropy
import AdS4CFT3.D4FluxHopfCurrentNormalization

/-!
# Disk distinguishability in integer ABJM topological-current units

The disk Maxwell answer is proportional to the *inverse* separated
current two-point coefficient. Its normalization therefore matters:
the Hopf coordinate of period 2π on S⁷/ℤₖ gives integer topological
charge, not covering charge. Combining the two independently calculated
quantities yields π³ k²/[5√(2kN³)] at tree level. This is the electric,
Dirichlet channel, with no magnetic sources or scheme contact terms.
No full nonlinear uplift of a generic charged brane is asserted.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkDiskModular.Maxwell
open D4FluxHopfCurrentNormalization Gravity

theorem CJ_response {L R g2 : ℝ} (lp : 0<L) (rp : 0<R) (g : 0<g2) (ρ Jx Jy : ℝ) :
    boostEnergy L g2 R (currentMode g2 ρ Jx Jy)=
      4*R^4/(15*CJ (1/g2))*(ρ^2+Jx^2+Jy^2) := by
  rw [normalized_current_energy lp g rp]; unfold CJ
  field_simp [g.ne',pi_ne_zero] <;> ring

theorem RN_current_normalized {L R G g2 : ℝ} (lp : 0<L) (rp : 0<R) (gp : 0<G) (g : 0<g2) (m ρ : ℝ) :
    HasDerivAt (RN.modularDeficit L G m (RN.electricQ L G g2 (g2*ρ)) R)
      (4*R^4*ρ^2/(15*CJ (1/g2))) 0 := by
  apply (RN.fixed_current_coefficient lp gp g rp m ρ).congr_deriv
  unfold CJ; field_simp [g.ne',pi_ne_zero] <;> ring

theorem ABJM_ball {k N : ℕ} {r₇ ell L R : ℝ} (K : 0<k) (n : 0<N) (r : 0<r₇) (E : 0<ell)
    (lp : 0<L) (rp : 0<R) (flux : (6/r₇)*(r₇^7*unitLensVolume k)=(2*π*ell)^6*N)
    (ρ Jx Jy : ℝ) :
    let g2:=(totalInv (reducedNewton ell r₇ k) r₇ k)⁻¹
    boostEnergy L g2 R (currentMode g2 ρ Jx Jy)=
      π^3*(k:ℝ)^2/(5*sqrt (2*(k:ℝ)*(N:ℝ)^3))*R^4*(ρ^2+Jx^2+Jy^2) := by
  let gInv:=totalInv (reducedNewton ell r₇ k) r₇ k
  have P : 0<gInv := by dsimp [gInv]; rw [total]; exact div_pos (sq_pos_of_pos r) (by have P:=reducedNewton_pos E r K; positivity)
  change boostEnergy L gInv⁻¹ R (currentMode gInv⁻¹ ρ Jx Jy)=_
  rw [CJ_response lp rp (inv_pos.mpr P),one_div,inv_inv]
  have C:=(two_point K r E flux).1
  change CJ gInv=_ at C; rw [C]
  have np:0<(N:ℝ):=by exact_mod_cast n
  have kp:0<(k:ℝ):=by exact_mod_cast K
  have sp:0<sqrt (2*(k:ℝ)*(N:ℝ)^3):=by positivity
  field_simp [pi_ne_zero,sp.ne',kp.ne'] <;> ring

theorem current_rescaling {L R g2 : ℝ} (lp : 0<L) (rp : 0<R) (g : 0<g2)
    {s : ℝ} (S : s≠0) (ρ Jx Jy : ℝ) :
    boostEnergy L (g2/s^2) R (currentMode (g2/s^2) (s*ρ) (s*Jx) (s*Jy))=
      boostEnergy L g2 R (currentMode g2 ρ Jx Jy) := by
  rw [normalized_current_energy lp (div_pos g (sq_pos_of_ne_zero S)) rp,normalized_current_energy lp g rp]
  field_simp [S] <;> ring

#print axioms CJ_response
#print axioms ABJM_ball
#print axioms RN_current_normalized
end AdS4CFT3.BulkDiskModular.Maxwell
