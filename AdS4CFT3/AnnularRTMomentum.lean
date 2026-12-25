import AdS4CFT3.AnnularRTMeridian

/-!
# Cyclic scale momentum and supported catenoid slopes

The unconstrained rotational annulus Lagrangian is strictly convex in
the logarithmic-radius slope. The conserved momentum q consequently
determines a unique slope wherever the turning margin is positive.
At its zero the inverse slope blows up: this is the true waist,
not an artificial join between two unrelated cap solutions.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def radicand (t p : ℝ) := 1+ang t*p^2
def flux (t p : ℝ) := ang t*p/(t^2*sqrt (radicand t p))
def margin (t q : ℝ) := ang t-q^2*t^4
def branchSlope (t q : ℝ) := q*t^2/(sqrt (ang t)*sqrt (margin t q))
def intercept (t q : ℝ) := sqrt (margin t q)/(t^2*sqrt (ang t))

theorem radicand_pos {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p : ℝ) : 0<radicand t p :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (ang_pos I).le (sq_nonneg p))

theorem lag_derivative {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p : ℝ) :
    HasDerivAt (lag t) (flux t p) p := by
  have A := (((hasDerivAt_id' p).fun_pow 2).const_mul (ang t)).const_add 1
  apply ((A.sqrt (radicand_pos I p).ne').div_const (t^2)).congr_deriv
  unfold flux radicand; field_simp [(sqrt_pos.mpr (radicand_pos I p)).ne',I.1.ne']; ring

theorem flux_derivative {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p : ℝ) :
    HasDerivAt (flux t) (ang t/(t^2*(sqrt (radicand t p))^3)) p := by
  have A : HasDerivAt (radicand t) (2*ang t*p) p := by
    apply ((((hasDerivAt_id' p).fun_pow 2).const_mul (ang t)).const_add 1).congr_deriv; ring
  have C := (A.sqrt (radicand_pos I p).ne').const_mul (t^2)
  have s := sq_sqrt (radicand_pos I p).le
  have sp := sqrt_pos.mpr (radicand_pos I p)
  apply (((hasDerivAt_id' p).const_mul (ang t)).div C (mul_pos (sq_pos_of_pos I.1) sp).ne').congr_deriv
  field_simp [sp.ne',I.1.ne']
  dsimp [radicand] at s ⊢
  linear_combination (norm:=ring_nf) (ang t)*s

theorem flux_strict_mono {t : ℝ} (I : t∈Ioo (0:ℝ) 1) : StrictMono (flux t) := by
  apply strictMono_of_deriv_pos
  intro p; rw [(flux_derivative I p).deriv]
  exact div_pos (ang_pos I) (mul_pos (sq_pos_of_pos I.1) (pow_pos (sqrt_pos.mpr (radicand_pos I p)) 3))

theorem branch_radicand {t q : ℝ} (I : t∈Ioo (0:ℝ) 1) (J : 0<margin t q) :
    radicand t (branchSlope t q)=ang t/margin t q := by
  have a := ang_pos I
  unfold radicand branchSlope
  rw [div_pow,mul_pow,mul_pow,sq_sqrt a.le,sq_sqrt J.le]
  field_simp [a.ne',J.ne']; unfold margin; ring

theorem branch_root {t q : ℝ} (I : t∈Ioo (0:ℝ) 1) (J : 0<margin t q) :
    sqrt (radicand t (branchSlope t q))=sqrt (ang t)/sqrt (margin t q) := by
  rw [branch_radicand I J,sqrt_div (ang_pos I).le]

theorem branch_flux {t q : ℝ} (I : t∈Ioo (0:ℝ) 1) (J : 0<margin t q) :
    flux t (branchSlope t q)=q := by
  have sq := sq_sqrt (ang_pos I).le
  unfold flux; rw [branch_root I J]; unfold branchSlope
  field_simp [I.1.ne',(sqrt_pos.mpr (ang_pos I)).ne',(sqrt_pos.mpr J).ne']
  linear_combination (norm:=ring_nf) -q*sq

theorem conserved_slope_iff {t q p : ℝ} (I : t∈Ioo (0:ℝ) 1) (J : 0<margin t q) :
    flux t p=q ↔ p=branchSlope t q := by
  constructor
  · intro h; exact (flux_strict_mono I).injective (h.trans (branch_flux I J).symm)
  · rintro rfl; exact branch_flux I J

theorem branch_action {t q : ℝ} (I : t∈Ioo (0:ℝ) 1) (J : 0<margin t q) :
    lag t (branchSlope t q)=intercept t q+q*branchSlope t q := by
  change sqrt (radicand t (branchSlope t q))/t^2=_
  rw [branch_root I J]; unfold intercept branchSlope
  have A := sq_sqrt (ang_pos I).le
  have B := sq_sqrt J.le
  field_simp [I.1.ne',(sqrt_pos.mpr (ang_pos I)).ne',(sqrt_pos.mpr J).ne']
  change (sqrt (margin t q))^2=ang t-q^2*t^4 at B
  linear_combination (norm:=ring_nf) A-B

#print axioms conserved_slope_iff
#print axioms branch_action
end AdS4CFT3.AnnularRT
