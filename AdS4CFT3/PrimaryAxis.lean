import AdS4CFT3.BoostStone
import Mathlib.Analysis.Analytic.Binomial

/-! # The actual scalar primary and its one-axis conformal descendants
These states live inside the positive PBW Hilbert space already matched to
normalizable global AdS solutions. Their norms are computed from K=P† and
the conformal bracket, not imposed from a reproducing kernel. -/
namespace AdS4CFT3.PrimaryAxis
open MvPolynomial CartesianHarmonics HilbertPackets BoostBounds BoostAnalytic BoostUnitary
open BallJacobi JacobiNorm CanonicalShapovalov
open scoped Topology InnerProductSpace BigOperators ComplexConjugate
noncomputable section

def vac (d : Dimension) : Boundary d := (1:CPoly)
def level (d : Dimension) (i : Fin 3) : ℕ→Boundary d
  | 0=>vac d
  | n+1=>P d i (level d i n)
theorem grade (d : Dimension) (i : Fin 3) (n : ℕ) : Hom d n (level d i n) := by
  induction n with
  | zero => exact isHomogeneous_one _ _
  | succ n ih => exact Pdeg d i ih

def step (d : Dimension) (n : ℕ) : ℝ := ((n:ℝ)+1)*(2*d.val+n)

theorem lower (d : Dimension) (i : Fin 3) (n : ℕ) :
    K d i (level d i (n+1))=(step d n:ℂ) • level d i n := by
  induction n with
  | zero =>
    change K d i (P d i (level d i 0))=_
    rw [comm d i (grade d i 0),Kdeg0 d i (grade d i 0),map_zero,zero_add]
    simp [step]
  | succ n ih =>
    rw [level,comm d i (grade d i (n+1)),ih,map_smul]
    change (step d n:ℂ) • level d i (n+1)+_ • level d i (n+1)=_ • level d i (n+1)
    rw [←add_smul];congr 1;unfold step;push_cast;ring

theorem gram (d : Dimension) (i : Fin 3) (n : ℕ) :
    inner ℂ (level d i n) (level d i n)=((n.factorial:ℂ)*(rising (2*d.val) n:ℂ)) := by
  induction n with
  | zero =>
    change B _ 1 1=_
    rw [normalized];simp [rising]
  | succ n ih =>
    change inner ℂ (P d i (level d i n)) (level d i (n+1))=_
    rw [Padj,lower,inner_smul_right,ih,rising_succ_right,step,Nat.factorial_succ];push_cast;ring

theorem orth (d : Dimension) (i : Fin 3) {n m : ℕ} (hm : n≠m) :
    inner ℂ (level d i n) (level d i m)=0 :=
  FullGram.degree_orth (adj _) (herm _) hm (grade d i n) (grade d i m)

theorem factorial_le (d : Dimension) (n : ℕ) : (n.factorial:ℝ)≤rising (2*d.val) n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.factorial_succ,rising_succ_right];push_cast
    apply mul_le_mul _ ih (by positivity) (by have := d.property;positivity)
    have := d.property;linarith

theorem norm_le (d : Dimension) (i : Fin 3) (n : ℕ) : ‖level d i n‖≤rising (2*d.val) n := by
  have g:=congrArg Complex.re (gram d i n)
  have hn : ‖level d i n‖^2=(n.factorial:ℝ)*rising (2*d.val) n := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
    simpa [Complex.mul_re] using g
  have hp := rising_pos (by have:=d.property;positivity : 0<2*d.val) n
  nlinarith [mul_le_mul_of_nonneg_right (factorial_le d n) hp.le,norm_nonneg (level d i n)]

def part (d : Dimension) (i : Fin 3) (z : ℂ) (n : ℕ) : H d :=
  (z^n/n.factorial) • (↑(level d i n):H d)
def state (d : Dimension) (i : Fin 3) (z : ℂ) : H d := ∑' n,part d i z n

theorem part_norm (d : Dimension) (i : Fin 3) (z : ℂ) (n : ℕ) :
    ‖part d i z n‖=‖z‖^n/n.factorial*‖level d i n‖ := by
  simp [part,norm_smul,norm_div,norm_pow,UniformSpace.Completion.norm_coe]

theorem absolute (d : Dimension) (i : Fin 3) {z : ℂ} (hz : ‖z‖<1) :
    Summable (fun n=>‖part d i z n‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (f:=maj (2*d.val) ‖z‖) _
    (maj_summable (by have:=d.property;positivity) (norm_nonneg z) hz)
  intro n;rw [part_norm,maj]
  exact (mul_le_mul_of_nonneg_left (norm_le d i n) (by positivity : 0≤‖z‖^n/(n.factorial:ℝ))).trans_eq (by ring)

theorem element (d : Dimension) (i : Fin 3) (z w : ℂ) (m n : ℕ) :
    inner ℂ (part d i z m) (part d i w n)=if m=n then
      ((conj z*w)^n/n.factorial)*(rising (2*d.val) n:ℂ) else 0 := by
  rw [part,part,inner_smul_left,inner_smul_right,UniformSpace.Completion.inner_coe]
  split_ifs with h
  · subst m;rw [gram,map_div₀,map_pow,map_natCast,mul_pow];field_simp [Nat.factorial_ne_zero] <;> ring
  · rw [orth d i h,mul_zero,mul_zero]

theorem series (d : Dimension) (i : Fin 3) {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1) :
    inner ℂ (state d i z) (state d i w)=
      ∑' n,((conj z*w)^n/n.factorial)*(rising (2*d.val) n:ℂ) := by
  unfold state
  change (innerSLFlip ℂ (∑' n,part d i w n)) (∑' m,part d i z m)=_
  rw [(innerSLFlip ℂ _).map_tsum (absolute d i hz).of_norm]
  apply tsum_congr;intro m
  change (innerSL ℂ (part d i z m)) (∑' n,part d i w n)=_
  rw [(innerSL ℂ _).map_tsum (absolute d i hw).of_norm,tsum_eq_single m]
  · simp [innerSL_apply_apply,element]
  · intro n hn;rw [innerSL_apply_apply,element,if_neg (Ne.symm hn)]

theorem choose_factor (x : ℝ) (n : ℕ) :
    Ring.choose ((x:ℂ)+(n:ℂ)-1) n=(rising x n:ℂ)/n.factorial := by
  rw [Ring.choose,show ((x:ℂ)+n-1)-n+1=(x:ℂ) by ring]
  apply (eq_div_iff (by exact_mod_cast n.factorial_ne_zero)).mpr
  rw [mul_comm,←nsmul_eq_mul,Ring.factorial_nsmul_multichoose_eq_ascPochhammer,Polynomial.ascPochhammer_smeval_eq_eval]
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [ascPochhammer_succ_right,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast,ih,rising_succ_right]
    push_cast;ring

theorem binomial (x : ℝ) {z : ℂ} (hz : ‖z‖<1) :
    (∑' n:ℕ,(z^n/n.factorial)*(rising x n:ℂ))=1/(1-z)^(x:ℂ) := by
  have hmem : z∈Metric.eball (0:ℂ) 1 := by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal];simpa using hz
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (x:ℂ)).hasSum_sub hmem
  simp only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,choose_factor,smul_eq_mul] at h
  rw [←h.tsum_eq];apply tsum_congr;intro n;ring

/-- Exact scalar primary two-point kernel on a complex radial line; both
states are actual normalizable vectors of the same completed correspondence. -/
theorem two_point (d : Dimension) (i : Fin 3) {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1) :
    inner ℂ (state d i z) (state d i w)=1/(1-conj z*w)^((2*d.val:ℝ):ℂ) := by
  rw [series d i hz hw];apply binomial
  rw [norm_mul,Complex.norm_conj];exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hw.le

#print axioms two_point

#print axioms series
end
end AdS4CFT3.PrimaryAxis
