import AdS4CFT3.PrimaryAxis
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Strong disk derivatives for the translated global primary
Absolute convergence is controlled up to every compact subinterval of
the unit disk; no boundedness of the creation generator is imposed. -/
namespace AdS4CFT3.PrimaryTransport
open HilbertPackets BoostBounds BoostAnalytic BoostUnitary BoostClosure BoostDeficiency PrimaryAxis BallJacobi JacobiNorm
open Filter Set
open scoped Topology BigOperators
noncomputable section
local instance (d : Dimension) : NormedSpace ℝ (H d) := BoostDynamics.realH d
local instance (priority := 2000) (d : Dimension) : Module ℝ (H d) := (BoostDynamics.realH d).toModule
local instance (d : Dimension) : IsScalarTower ℝ ℂ (H d) := IsScalarTower.restrictScalars ℝ ℂ (H d)

def coefficient (r : ℝ) (n : ℕ) := r^n/n.factorial
def vector (d : Dimension) (i : Fin 3) (r : ℝ) (n k : ℕ) : H d := coefficient r n • j d (level d i k)
def V (d : Dimension) (i : Fin 3) (r : ℝ) := ∑' n,vector d i r n n
def D (d : Dimension) (i : Fin 3) (r : ℝ) := ∑' n,vector d i r n (n+1)

theorem vector_cast (d : Dimension) (i : Fin 3) (r : ℝ) (n k : ℕ) :
    vector d i r n k=((coefficient r n:ℝ):ℂ) • j d (level d i k) := rfl
theorem V_eq (d : Dimension) (i : Fin 3) (r : ℝ) : V d i r=state d i (r:ℂ) := by
  unfold V state;apply tsum_congr;intro n
  rw [vector_cast,coefficient,part,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast];rfl

theorem vabs (d : Dimension) (i : Fin 3) {r : ℝ} (hr : |r|<1) :
    Summable (fun n=>‖vector d i r n n‖) := by
  have h:=PrimaryAxis.absolute d i (z:=(r:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs] using hr)
  apply h.congr;intro n;rw [vector_cast,coefficient,part,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast];rfl

theorem next_bound (d : Dimension) (i : Fin 3) {r B : ℝ} (hr : |r|≤B) (n : ℕ) :
    ‖vector d i r n (n+1)‖≤2*d.val*maj (2*d.val+1) B n := by
  rw [vector,norm_smul,Real.norm_eq_abs,coefficient,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤(n.factorial:ℝ))]
  change |r|^n/(n.factorial:ℝ)*‖(↑(level d i (n+1)):H d)‖≤_
  rw [UniformSpace.Completion.norm_coe]
  apply (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr n) (by positivity))
    (norm_le d i (n+1)) (norm_nonneg _) (by have:=le_trans (abs_nonneg _) hr;positivity)).trans_eq
  rw [rising_succ_left,maj];ring

theorem dabs (d : Dimension) (i : Fin 3) {r : ℝ} (hr : |r|<1) :
    Summable (fun n=>‖vector d i r n (n+1)‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (next_bound d i (le_refl |r|))
    ((maj_summable (by have:=d.property;positivity) (abs_nonneg r) hr).mul_left _)

theorem vder (d : Dimension) (i : Fin 3) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun s:ℝ=>vector d i s (n+1) (n+1)) (vector d i r n (n+1)) r := by
  have h : HasDerivAt (fun s:ℝ=>coefficient s (n+1)) (coefficient r n) r := by
    have hc:=((hasDerivAt_id r).pow (n+1)).div_const ((n+1).factorial:ℝ)
    apply hc.congr_deriv
    simp only [coefficient,id_eq,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_one]
    field_simp [Nat.factorial_ne_zero]
  exact h.smul_const _

/-- Strong differentiability of the primary coherent ray everywhere in |r|<1. -/
theorem V_der (d : Dimension) (i : Fin 3) {r : ℝ} (hr : |r|<1) : HasDerivAt (V d i) (D d i r) r := by
  let B := (1+|r|)/2
  have hB : 0<B := by dsimp [B];linarith [abs_nonneg r]
  have hB1 : B<1 := by dsimp [B];linarith
  have hrB : |r|<B := by dsimp [B];linarith
  have h1 : Summable (fun n=>2*d.val*maj (2*d.val+1) B n) :=
    (maj_summable (by have:=d.property;positivity) hB.le hB1).mul_left _
  have hzero : Summable (fun n=>vector d i 0 (n+1) (n+1)) := by simp [vector,coefficient]
  have htail := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n s=>vector d i s (n+1) (n+1)) (g':=fun n s=>vector d i s n (n+1))
    (t:=Ioo (-B) B) h1 isOpen_Ioo isPreconnected_Ioo (fun n s _=>vder d i n s)
    (fun n s hs=>next_bound d i (abs_lt.mpr hs).le n) (show 0∈Ioo (-B) B by exact ⟨by linarith,hB⟩)
    hzero (abs_lt.mp hrB)
  apply (htail.const_add (j d (vac d))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hrB).1 (abs_lt.mp hrB).2] with s hs
  have ss : |s|<1 := (abs_lt.mpr hs).trans hB1
  rw [V,(vabs d i ss).of_norm.tsum_eq_zero_add]
  simp [vector,coefficient,level]

#print axioms V_der
end
end AdS4CFT3.PrimaryTransport
