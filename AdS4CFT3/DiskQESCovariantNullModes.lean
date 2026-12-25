import AdS4CFT3.DiskQESCovariantNullExtremality
import AdS4CFT3.DiskQESAngularProjection
import AdS4CFT3.RenyiDiskJacobiCore

/-!
# Exact finite noncircular *extremal* cuts of the vacuum AdS₄ cone

A general null cut is isometric to the hemisphere but is not generally
extremal in the second normal direction. For a boundary *inverse*
radius with an arbitrary real sine/cosine pair we construct the unique
axis-regular separated branch (uniqueness not needed here). Nonlinear
log-radius and time are recovered only after the harmonic extension.
This is not the linearized HRT graph of a spacelike boundary harmonic.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Renyi.Disk Harmonic

def modeCut (n b c s t φ : ℝ) := b+U n t*wave n c s φ
def coneLog (f : ℝ) := -log f
def coneTime (σ f : ℝ) := nullTime σ (coneLog f)
def radialCurrent (f : ℝ→ℝ→ℝ) (φ t : ℝ) := radialWeight t*deriv (fun x=>f x φ) t
def angleCurrent (f : ℝ→ℝ→ℝ) (t φ : ℝ) := angularWeight t*deriv (f t) φ
def transverseEuler (f : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  deriv (radialCurrent f φ) t+deriv (angleCurrent f t) φ

theorem mode_range {n : ℝ} (N : 0<n) {t : ℝ} (T : t∈Icc (0:ℝ) 1) : U n t∈Icc (0:ℝ) 1 := by
  rcases T.2.eq_or_lt with E|ht1
  · rw [E,(center N).2.1]; exact ⟨le_rfl,zero_le_one⟩
  have C : ContinuousOn (U n) (Icc 0 t) := fun x h=>
    (UD n h.1 (h.2.trans_lt ht1)).continuousAt.continuousWithinAt
  have M : AntitoneOn (U n) (Icc (0:ℝ) t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f':=vel n) (convex_Icc _ _) C
      (fun x h=>(UD n (interior_subset h).1 ((interior_subset h).2.trans_lt ht1)).hasDerivWithinAt)
      (by intro x h; have tx:=interior_subset h; have B0:=rpow_pos_of_pos (pos tx.1 (tx.2.trans_lt ht1)) (n/2)
          have g:=gap tx.1 (tx.2.trans_lt ht1)
          unfold vel; change -n*(n+x)*x/(1-x^2)*B n x≤0
          exact mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.le) (add_nonneg N.le tx.1)) tx.1) g.le) B0.le)
  have L : 0≤U n t := by unfold U B; exact mul_nonneg (rpow_nonneg (pos T.1 ht1).le _) (by nlinarith only [mul_nonneg N.le T.1])
  exact ⟨L,by simpa only [U_zero] using M (left_mem_Icc.mpr T.1) (right_mem_Icc.mpr T.1) T.1⟩

theorem modeCut_positive {n b c s t : ℝ} (N : 0<n) (T : t∈Icc (0:ℝ) 1)
    (B : |c|+|s|<b) (φ : ℝ) : 0<modeCut n b c s t φ := by
  have A:=mode_range N T
  have V : |wave n c s φ|≤|c|+|s| := by
    unfold wave
    calc _≤|c*cos (n*φ)|+|s*sin (n*φ)| := abs_add_le _ _
         _≤_ := by rw [abs_mul,abs_mul]; nlinarith only
                     [mul_le_mul_of_nonneg_left (abs_cos_le_one (n*φ)) (abs_nonneg c),
                      mul_le_mul_of_nonneg_left (abs_sin_le_one (n*φ)) (abs_nonneg s)]
  have P : |U n t*wave n c s φ|≤|c|+|s| := by
    rw [abs_mul,abs_of_nonneg A.1]; exact (mul_le_of_le_one_left (abs_nonneg _) A.2).trans V
  unfold modeCut; linarith only [B,P,neg_abs_le (U n t*wave n c s φ)]

theorem exact_inverse {f : ℝ} (F : 0<f) (σ : ℝ) :
    inverseRadius (coneLog f)=f ∧ coneTime σ f=σ*(f⁻¹-1) := by
  unfold inverseRadius coneTime nullTime coneLog; rw [neg_neg,exp_log F,exp_neg,exp_log F]; exact ⟨rfl,rfl⟩

theorem actual_mode_currents {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n b c s φ : ℝ) :
    radialCurrent (modeCut n b c s) φ t=J n t*wave n c s φ ∧
    angleCurrent (modeCut n b c s) t φ=w t*U n t*waveFlux n c s φ := by
  have V:=(((UD n T.1.le T.2).mul_const (wave n c s φ)).const_add b).deriv
  have W:=(((angular_deriv n c s φ).const_mul (U n t)).const_add b).deriv
  have C:=current n T.1 T.2; rw [(UD n T.1.le T.2).deriv] at C
  unfold radialCurrent angleCurrent; change p t*deriv (fun x=>b+U n x*wave n c s φ) t=_ ∧
    w t*deriv (fun y=>b+U n t*wave n c s y) φ=_
  rw [V,W,←C]; constructor <;> ring

theorem extremal_null_mode {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (n b c s φ : ℝ) :
    transverseEuler (modeCut n b c s) t φ=0 := by
  have D : HasDerivAt (radialCurrent (modeCut n b c s) φ) (n^2*w t*U n t*wave n c s φ) t := by
    apply ((JD n T.1 T.2).mul_const (wave n c s φ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x hx using (actual_mode_currents hx n b c s φ).1
  have E : angleCurrent (modeCut n b c s) t=(fun y=>w t*U n t*waveFlux n c s y) :=
    funext (fun y=>(actual_mode_currents T n b c s y).2)
  unfold transverseEuler; rw [D.deriv,E]
  change _+deriv (fun y=>w t*U n t*wave n (n*s) (-n*c) y) φ=0
  rw [((angular_deriv n (n*s) (-n*c) φ).const_mul (w t*U n t)).deriv]
  unfold waveFlux wave; ring

theorem boundary_and_axis {n : ℝ} (N : 0<n) (b c s φ : ℝ) :
    modeCut n b c s 0 φ=b+wave n c s φ ∧ modeCut n b c s 1 φ=b := by
  simp [modeCut,U_zero,(center N).2.1]

theorem closed_boundary (n : ℕ) (b c s t φ : ℝ) :
    modeCut n b c s t (φ+2*π)=modeCut n b c s t φ := by rw [modeCut,periodic]; rfl

#print axioms extremal_null_mode
#print axioms modeCut_positive
end AdS4CFT3.DiskQES.Covariant
