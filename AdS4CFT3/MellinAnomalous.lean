import AdS4CFT3.MellinSinglet
import AdS4CFT3.MellinExchangeMoment
/-! # Direct and crossed singlet contributions to the unprotected log
Each exchange uses the contour on which its own variable has real part
1/2. The crossed kernels agree by crossing, not by passing through a
dynamical pole. The integral values are computed, not borrowed from CFT
tables. -/
namespace AdS4CFT3.MellinAnomalous
open Real MeasureTheory MellinSinglet MellinSpin BarnesProfile BarnesFirst MellinExchangeMoment
noncomputable section

lemma qa (y:ℝ) : Regular (line y) ∧ line y≠0 ∧ line y+2≠0 :=by
  have hr:=line_re y
  constructor
  · intro m h;rw [h,Complex.ofReal_re,MellinScalarTower.pole] at hr;linarith [Nat.cast_nonneg (α:=ℝ) m]
  · constructor <;>intro e
    · rw [e,Complex.zero_re] at hr;norm_num at hr
    · have hh:=congrArg Complex.re e;norm_num [Complex.add_re,hr] at hh
def complement (v:ℝ):=2-line v
lemma sum (v:ℝ):line v+complement v=2:=by unfold complement;ring
lemma one (v:ℝ):K₀ v*dir 2 (line v) (complement v) =
    (π:ℂ)*K₀ v+(-6*(π:ℂ))*K₁ v+(3*(π:ℂ))*K₂ v+0*X v :=by
  rw [direct_slice,(shifted v).1,(shifted v).2];unfold complement line;ring
lemma tthree (v:ℝ):K₀ v*tchan 2 (line v) (complement v)=
    (16*(π:ℂ)/70)*K₀ v+(2*(π:ℂ)/70)*K₁ v+0*K₂ v+(-(sqrt π:ℂ)/2)*X v :=by
  have hr:=qa v
  rw [t_slice (sum _) hr.2.1 hr.2.2 hr.1,(shifted v).1,←master_product];unfold line;ring
lemma uthree (v:ℝ):K₀ v*uchan 2 (complement v) (line v)=K₀ v*tchan 2 (line v) (complement v) :=by
  have hr:=qa v
  rw [u_slice (show complement v+line v=2 by rw [add_comm,sum]) hr.2.1 hr.2.2 hr.1,t_slice (sum _) hr.2.1 hr.2.2 hr.1]

def directI :=B (fun v=>K₀ v*dir 2 (line v) (complement v))
def contactI :=B (fun v=>K₀ v*ct 2 (line v) (complement v))
def crossT :=B (fun v=>K₀ v*tchan 2 (line v) (complement v))
def crossU :=B (fun v=>K₀ v*uchan 2 (complement v) (line v))

theorem contributions :
    directI=0 ∧ contactI=18*(π:ℂ)/35 ∧ crossT= -53*(π:ℂ)/70 ∧ crossU=crossT :=by
  constructor
  · unfold directI;simp_rw [one];rw [linear];ring
  constructor
  · unfold contactI;simp_rw [contact_slice (line _) (complement _) (sum _)]
    have h:=linear (18*(π:ℂ)/35) 0 0 0
    simp only [zero_mul,zero_add,add_zero,zero_div,mul_zero] at h
    simpa only [mul_comm] using h
  constructor
  · unfold crossT;simp_rw [tthree];rw [linear]
    have hs:=congrArg Complex.ofReal (Real.sq_sqrt pi_pos.le)
    push_cast at hs;linear_combination -hs
  · unfold crossU crossT;simp_rw [uthree]

/-- Right s-contour is clockwise and carries ds/(4πi); with a double
external Gamma pole the U log U contribution is the negative of these
remaining Barnes integrals. (The local residue is independently proved.) -/
def logCoeff (l:ℂ):= -l*(directI+contactI+crossT+crossU)
theorem computed (l:ℂ):logCoeff l=(π:ℂ)*l:=by
  unfold logCoeff;rw [contributions.1,contributions.2.1,contributions.2.2.2,contributions.2.2.1];ring

/-- Standard lightcone OPE input at V=1: only the undegenerate lowest
singlet scalar contributes, with free squared OPE weight 2/35 and the
derivative of its U^{Δ/2} power contributing 1/2. -/
theorem gamma_iff (γ l:ℂ) : logCoeff l=(2/35:ℂ)*γ/2 ↔ γ=35*(π:ℂ)*l :=by
  rw [computed];constructor <;>intro h
  · linear_combination -35*h
  · linear_combination -h/35
theorem unprotected (ct:ℝ) (γ:ℂ) :
    logCoeff (MellinNormalization.coupling ct)=(2/35:ℂ)*γ/2 ↔ γ= -1120/((π:ℂ)^2*(ct:ℂ)) :=by
  rw [gamma_iff,MellinNormalization.coupling];push_cast
  have hp:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  congr 1;field_simp [hp];ring
#print axioms contributions
#print axioms unprotected
end
end AdS4CFT3.MellinAnomalous
