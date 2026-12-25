import AdS4CFT3.BallGenerators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Conjugating actual AdS₄ boosts to the PBW polynomial operators
On the open ball |y|<1, y=sinρ Ω, work with real tangent vectors
from hyperboloid boosts and ordinary derivatives along those tangents.
The phase and envelope are differentiated, not assumed invariant. -/
namespace AdS4CFT3.BallBoost
open CartesianHarmonics BallGenerators MvPolynomial GlobalWave
open scoped BigOperators
noncomputable section

abbrev Y := Fin 3→ℝ
def normSq (y : Y) := ∑ d,(y d)^2
def space (i : Fin 3) (y : Y) (j : Fin 3) := (if j=i then 1 else 0)-y i*y j
def shift (i : Fin 3) (a : ℝ) (y : Y) (s : ℝ) : Y := fun j => y j+s*(a*space i y j)
def clock (i : Fin 3) (b t : ℝ) (y : Y) (s : ℝ) := t+s*(b*y i)
def atY (p : CPoly) (y : Y) := eval (fun j => (y j:ℂ)) p

theorem shift_zero (i : Fin 3) (a : ℝ) (y : Y) : shift i a y 0=y := by ext j; simp [shift]
theorem clock_zero (i : Fin 3) (b t : ℝ) (y : Y) : clock i b t y 0=t := by simp [clock]
private theorem shift_deriv (i j : Fin 3) (a : ℝ) (y : Y) :
    HasDerivAt (fun s=>shift i a y s j) (a*space i y j) 0 := by
  simpa [shift] using ((hasDerivAt_id (0:ℝ)).mul_const (a*space i y j)).const_add (y j)

theorem dot_space (i : Fin 3) (y : Y) : ∑ j,y j*space i y j=y i*(1-normSq y) := by
  unfold space normSq
  simp [mul_sub,mul_ite,Finset.sum_sub_distrib,←Finset.mul_sum,mul_left_comm,pow_two]

private theorem radial_shift (i : Fin 3) (a : ℝ) (y : Y) :
    HasDerivAt (fun s => 1-normSq (shift i a y s)) (-2*a*y i*(1-normSq y)) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun j (_ : j∈Finset.univ) => (shift_deriv i j a y).pow 2)
  apply (h.const_sub 1).congr_deriv
  change -(∑ j,(2:ℝ)*(shift i a y 0 j)^(2-1:ℕ)*(a*space i y j))=_
  norm_num only [shift_zero,Nat.reduceSub,pow_one]
  have hd := dot_space i y
  simp_rw [show ∀ j, (2:ℝ)*y j*(a*space i y j)=(2*a)*(y j*space i y j) by intro j;ring]
  rw [←Finset.mul_sum,hd]; ring

private theorem pow_chain {g : ℝ→ℝ} (d γ : ℝ) (hg : 0<g 0)
    (hd : HasDerivAt g (γ*g 0) 0) :
    HasDerivAt (fun s=>g s^d) (d*γ*(g 0)^d) 0 := by
  have h := (Real.hasDerivAt_rpow_const (x:=g 0) (p:=d) (Or.inl hg.ne')).comp 0 hd
  apply h.congr_deriv
  rw [Real.rpow_sub hg,Real.rpow_one]
  field_simp [hg.ne']

theorem envelope_deriv (i : Fin 3) (a d : ℝ) (y : Y) (hy : normSq y<1) :
    HasDerivAt (fun s => (1-normSq (shift i a y s))^d)
      (-2*d*a*y i*(1-normSq y)^d) 0 := by
  let g := fun s : ℝ => 1-normSq (shift i a y s)
  have he : g 0=1-normSq y := by simp only [g,shift_zero]
  have hp : 0<g 0 := by rw [he]; linarith
  have hd : HasDerivAt g ((-2*a*y i)*g 0) 0 := by
    rw [he]; exact radial_shift i a y
  have h := pow_chain d (-2*a*y i) hp hd
  rw [he] at h
  exact h.congr_deriv (by ring)

theorem polynomial_deriv (i : Fin 3) (a : ℝ) (p : CPoly) (y : Y) :
    HasDerivAt (fun s=>atY p (shift i a y s))
      ((a:ℂ)*(atY (pderiv i p) y-(y i:ℂ)*atY (E p) y)) 0 := by
  have h := SphereRotation.eval_curve_deriv p (fun j s => (shift i a y s j:ℂ))
    (fun j => ((a*space i y j:ℝ):ℂ)) 0 (fun j => (shift_deriv i j a y).ofReal_comp)
  apply h.congr_deriv
  rw [shift_zero]
  simp [space,atY,E,mul_sub,sub_mul,ite_mul,Finset.sum_sub_distrib,Finset.mul_sum,
    mul_assoc,apply_ite]

def mode (Δ k : ℝ) (p : CPoly) (t : ℝ) (y : Y) :=
  phase (Δ+k) t * (((1-normSq y)^(Δ/2):ℝ):ℂ) * atY p y

/-- Genuine directional derivative of a spacetime function. -/
def boost (i : Fin 3) (a b : ℝ) (f : ℝ→Y→ℂ) (t : ℝ) (y : Y) :=
  deriv (fun s : ℝ => f (clock i b t y s) (shift i a y s)) 0

theorem boost_mode (i : Fin 3) (a b Δ k : ℝ) (p : CPoly) (t : ℝ) (y : Y) (hy : normSq y<1) :
    boost i a b (mode Δ k p) t y=
      phase (Δ+k) t*(((1-normSq y)^(Δ/2):ℝ):ℂ)*
      ((a:ℂ)*(atY (pderiv i p) y-(y i:ℂ)*atY (E p) y)
      -((Δ:ℂ)*(a:ℂ)+Complex.I*((Δ:ℂ)+(k:ℂ))*(b:ℂ))*(y i:ℂ)*atY p y) := by
  have hclock : HasDerivAt (clock i b t y) (b*y i) 0 := by
    change HasDerivAt (fun s : ℝ => t+s*(b*y i)) _ _
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (b*y i)).const_add t
  have ht := (phase_hasDerivAt (Δ+k) (clock i b t y 0)).scomp 0 hclock
  have hw := (envelope_deriv i a (Δ/2) y hy).ofReal_comp
  have h := (ht.mul hw).mul (polynomial_deriv i a p y)
  apply h.deriv.trans
  simp only [Pi.mul_apply,Function.comp_apply,Complex.real_smul,clock_zero,shift_zero]
  push_cast
  ring

#print axioms boost_mode

/-- The two real hyperboloid boosts: time-like axes cos(t) and sin(t).
Their tangent vectors are checked below by differentiating the
actual global AdS embedding. -/
def boostCos (i : Fin 3) (f : ℝ→Y→ℂ) (t : ℝ) (y : Y) :=
  boost i (Real.cos t) (-Real.sin t) f t y
def boostSin (i : Fin 3) (f : ℝ→Y→ℂ) (t : ℝ) (y : Y) :=
  boost i (Real.sin t) (Real.cos t) f t y

private theorem phase_step (ω t : ℝ) :
    phase (ω+1) t=phase ω t*((Real.cos t:ℂ)-Complex.I*(Real.sin t:ℂ)) ∧
    phase (ω-1) t=phase ω t*((Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ)) := by
  have hp : Complex.exp ((t:ℂ)*Complex.I)=(Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ) := by
    rw [Complex.exp_mul_I]; simp [mul_comm]
  have hm : Complex.exp ((-(t:ℂ))*Complex.I)=(Real.cos t:ℂ)-Complex.I*(Real.sin t:ℂ) := by
    rw [Complex.exp_mul_I]; simp; ring
  unfold phase; simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
  constructor
  · rw [←hm,←Complex.exp_add]; congr 1; ring
  · rw [←hp,←Complex.exp_add]; congr 1; ring

/-- Exact raising of the compact energy by an actual complex linear
combination of the two geometric directional derivatives. -/
theorem geometric_raise (i : Fin 3) (Δ k : ℝ) (p : CPoly) (t : ℝ) (y : Y) (hy : normSq y<1) :
    -boostCos i (mode Δ k p) t y+Complex.I*boostSin i (mode Δ k p) t y=
      mode Δ (k+1) (raise (Δ:ℂ) (k:ℂ) i p) t y := by
  rw [boostCos,boostSin,boost_mode _ _ _ _ _ _ _ _ hy,boost_mode _ _ _ _ _ _ _ _ hy]
  unfold mode
  rw [←add_assoc, (phase_step (Δ+k) t).1]
  simp only [raise,atY,map_sub,map_add,map_mul,eval_X,eval_C,Complex.ofReal_neg]
  ring_nf; simp [Complex.I_sq]; ring

/-- Exact lowering by the conjugate ambient boost combination. -/
theorem geometric_lower (i : Fin 3) (Δ k : ℝ) (p : CPoly) (t : ℝ) (y : Y) (hy : normSq y<1) :
    boostCos i (mode Δ k p) t y+Complex.I*boostSin i (mode Δ k p) t y=
      mode Δ (k-1) (lower (k:ℂ) i p) t y := by
  rw [boostCos,boostSin,boost_mode _ _ _ _ _ _ _ _ hy,boost_mode _ _ _ _ _ _ _ _ hy]
  unfold mode
  rw [←add_sub_assoc,(phase_step (Δ+k) t).2]
  simp only [lower,atY,map_sub,map_add,map_mul,eval_X,eval_C,Complex.ofReal_neg]
  ring_nf; simp [Complex.I_sq]

def sec (y : Y) := (1-normSq y)^(-(1/2:ℝ))
def coord0 (t : ℝ) (y : Y) := sec y * Real.cos t
def coord1 (t : ℝ) (y : Y) := sec y * Real.sin t
def coordY (j : Fin 3) (y : Y) := sec y * y j

/-- Push the real tangent curves through X_{−1}=S cos t, X_0=S sin t,
X_j=S y_j (S=(1−|y|²)^(−1/2)). Explicit derivatives are ambient
Lorentz boosts, not merely formal transformations of y and t. -/
theorem ambient_jets (i : Fin 3) (a b t : ℝ) (y : Y) (hy : normSq y<1) :
    HasDerivAt (fun s=>coord0 (clock i b t y s) (shift i a y s))
      (sec y*y i*(a*Real.cos t-b*Real.sin t)) 0 ∧
    HasDerivAt (fun s=>coord1 (clock i b t y s) (shift i a y s))
      (sec y*y i*(a*Real.sin t+b*Real.cos t)) 0 ∧
    ∀ j : Fin 3,HasDerivAt (fun s=>coordY j (shift i a y s))
      (if j=i then sec y*a else 0) 0 := by
  have hS : HasDerivAt (fun s=>sec (shift i a y s)) (a*y i*sec y) 0 := by
    apply (envelope_deriv i a (-(1/2:ℝ)) y hy).congr_deriv
    unfold sec; ring
  have hC : HasDerivAt (clock i b t y) (b*y i) 0 := by
    change HasDerivAt (fun s : ℝ => t+s*(b*y i)) _ _
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (b*y i)).const_add t
  refine ⟨?_,?_,?_⟩
  · apply (hS.mul ((Real.hasDerivAt_cos (clock i b t y 0)).comp 0 hC)).congr_deriv
    simp [clock_zero,shift_zero]; ring
  · apply (hS.mul ((Real.hasDerivAt_sin (clock i b t y 0)).comp 0 hC)).congr_deriv
    simp [clock_zero,shift_zero]; ring
  · intro j
    apply (hS.mul (shift_deriv i j a y)).congr_deriv
    by_cases hj : j=i <;> simp [space,hj,shift_zero] <;> ring

theorem ambient_cos_boost (i : Fin 3) (t : ℝ) (y : Y) (hy : normSq y<1) :
    let a := Real.cos t; let b := -Real.sin t
    HasDerivAt (fun s=>coord0 (clock i b t y s) (shift i a y s)) (coordY i y) 0 ∧
    HasDerivAt (fun s=>coord1 (clock i b t y s) (shift i a y s)) 0 0 ∧
    ∀ j : Fin 3,HasDerivAt (fun s=>coordY j (shift i a y s)) (if j=i then coord0 t y else 0) 0 := by
  dsimp only
  obtain ⟨h0,h1,hj⟩ := ambient_jets i (Real.cos t) (-Real.sin t) t y hy
  refine ⟨h0.congr_deriv ?_,h1.congr_deriv ?_,hj⟩
  · unfold coordY
    linear_combination ((sec y)*(y i))*(Real.sin_sq_add_cos_sq t)
  · ring

theorem ambient_sin_boost (i : Fin 3) (t : ℝ) (y : Y) (hy : normSq y<1) :
    let a := Real.sin t; let b := Real.cos t
    HasDerivAt (fun s=>coord0 (clock i b t y s) (shift i a y s)) 0 0 ∧
    HasDerivAt (fun s=>coord1 (clock i b t y s) (shift i a y s)) (coordY i y) 0 ∧
    ∀ j : Fin 3,HasDerivAt (fun s=>coordY j (shift i a y s)) (if j=i then coord1 t y else 0) 0 := by
  dsimp only
  obtain ⟨h0,h1,hj⟩ := ambient_jets i (Real.sin t) (Real.cos t) t y hy
  refine ⟨h0.congr_deriv ?_,h1.congr_deriv ?_,hj⟩
  · ring
  · unfold coordY
    linear_combination ((sec y)*(y i))*(Real.sin_sq_add_cos_sq t)

#print axioms geometric_raise
#print axioms geometric_lower
#print axioms ambient_cos_boost
#print axioms ambient_sin_boost
end
end AdS4CFT3.BallBoost

