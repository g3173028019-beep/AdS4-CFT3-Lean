import AdS4CFT3.ThermalHairPolarRadialFlux
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exact logarithmic-radial propagator of the polar AdS indicial system

In the conformal-volume/BF-Jordan coordinates the undamped angular
metric source is isolated. The size of the genuine propagator in the
five-coordinate maximum norm is at most one. Its four nonsource rows
gain a common three-quarter power; this estimate keeps the scalar
logarithmic resonance rather than diagonalizing it away.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.SpectralUV
open Real Set Filter
open scoped Topology

def gen (y : Cell) : Cell := pack (-y 0) (-2*y 1) 0 (-(3/2)*y 3+y 4) (-(3/2)*y 4)
def weight (a q : ℝ) : ℂ := Real.exp (-a*q)
def step (q : ℝ) (y : Cell) : Cell :=
  pack (weight 1 q*y 0) (weight 2 q*y 1) (y 2)
    (weight (3/2) q*(y 3+(q:ℂ)*y 4)) (weight (3/2) q*y 4)

@[simp] theorem step_zero (v : Cell) : step 0 v=v:=by
  funext i;fin_cases i <;> simp [step,weight,pack]

theorem weight_norm (a q : ℝ) : ‖weight a q‖=Real.exp (-a*q) := by
  change ‖((Real.exp (-a*q):ℝ):ℂ)‖=_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem weight_add (a p q : ℝ) : weight a (p+q)=weight a p*weight a q:=by
  simp only [weight,mul_add,Real.exp_add,Complex.ofReal_mul]

theorem step_semigroup (a b : ℝ) (v : Cell) : step (a+b) v=step a (step b v):=by
  funext i;fin_cases i <;> dsimp [step,pack] <;> rw [weight_add] <;> push_cast <;> ring

theorem jordan_decay {q : ℝ} (h : 0≤q) :
    Real.exp (-(3/2:ℝ)*q)*(1+q)≤1 ∧
    Real.exp (-(3/2:ℝ)*q)*(1+q)≤2*Real.exp (-(3/4:ℝ)*q) := by
  have a:1+q≤Real.exp ((3/2:ℝ)*q):=
    (by linarith : 1+q≤(3/2:ℝ)*q+1) |>.trans (Real.add_one_le_exp _)
  have b:1+q≤2*Real.exp ((3/4:ℝ)*q):=by linarith [Real.add_one_le_exp ((3/4:ℝ)*q)]
  constructor
  · apply (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add];ring_nf;simp
  · apply (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq
    rw [←mul_left_comm,←Real.exp_add];ring_nf

theorem row_norm {a q : ℝ} (v : Cell) (i : Fin 5) :
    ‖weight a q*v i‖≤Real.exp (-a*q)*‖v‖:=by
  rw [norm_mul,weight_norm];exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (Real.exp_pos _).le

theorem jordan_row_norm {q : ℝ} (h : 0≤q) (v : Cell) :
    ‖step q v 3‖≤(Real.exp (-(3/2:ℝ)*q)*(1+q))*‖v‖:=by
  change ‖weight (3/2) q*(v 3+(q:ℂ)*v 4)‖≤_
  rw [norm_mul,weight_norm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,add_mul,one_mul]
  exact add_le_add (norm_le_pi_norm v 3) (mul_le_mul_of_nonneg_left (norm_le_pi_norm v 4) h)

theorem step_norm {q : ℝ} (h : 0≤q) (v : Cell) : ‖step q v‖≤‖v‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro i
  have bound (a : ℝ) (p : 0≤a) (j : Fin 5) : ‖weight a q*v j‖≤‖v‖:=
    (row_norm v j).trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith)))
  fin_cases i
  · exact bound 1 (by norm_num) 0
  · exact bound 2 (by norm_num) 1
  · exact norm_le_pi_norm v 2
  · exact (jordan_row_norm h v).trans (mul_le_of_le_one_left (norm_nonneg _) (jordan_decay h).1)
  · exact bound (3/2) (by norm_num) 4

theorem step_transient {q : ℝ} (h : 0≤q) (v : Cell) {i : Fin 5} (ni : i≠2) :
    ‖step q v i‖≤(2*Real.exp (-(3/4:ℝ)*q))*‖v‖ := by
  have bound (a : ℝ) (p : 3/4≤a) (j : Fin 5) : ‖weight a q*v j‖≤(2*Real.exp (-(3/4:ℝ)*q))*‖v‖:=by
    apply (row_norm v j).trans;apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have e:Real.exp (-a*q)≤Real.exp (-(3/4:ℝ)*q):=Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-(3/4:ℝ)*q)]
  fin_cases i
  · exact bound 1 (by norm_num) 0
  · exact bound 2 (by norm_num) 1
  · exact (ni rfl).elim
  · exact (jordan_row_norm h v).trans (mul_le_mul_of_nonneg_right (jordan_decay h).2 (norm_nonneg _))
  · exact bound (3/2) (by norm_num) 4

theorem weight_reverse_jet (a T s : ℝ) :
    HasDerivAt (fun t=>weight a (T-t)) ((a:ℂ)*weight a (T-s)) s := by
  have h:=(((hasDerivAt_const s T).fun_sub (hasDerivAt_id' s)).const_mul (-a)).exp.ofReal_comp
  apply h.congr_deriv;simp [weight];ring

theorem reverse_jet {T s : ℝ} {y : ℝ→Cell} {f : Cell}
    (h : HasDerivAt y (gen (y s)+f) s) :
    HasDerivAt (fun t=>step (T-t) (y t)) (step (T-s) f) s := by
  have j (i : Fin 5):=hasDerivAt_pi.mp h i
  have w (a : ℝ):=weight_reverse_jet a T s
  have q:=((hasDerivAt_const s T).fun_sub (hasDerivAt_id' s)).ofReal_comp
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · apply ((w 1).fun_mul (j 0)).congr_deriv;dsimp [gen,step,pack];push_cast;ring
  · apply ((w 2).fun_mul (j 1)).congr_deriv;dsimp [gen,step,pack];push_cast;ring
  · simpa [gen,step,pack] using j 2
  · apply ((w (3/2)).fun_mul ((j 3).fun_add (q.fun_mul (j 4)))).congr_deriv
    dsimp [gen,step,pack];push_cast;ring
  · apply ((w (3/2)).fun_mul (j 4)).congr_deriv;dsimp [gen,step,pack];push_cast;ring

#print axioms step_transient
#print axioms reverse_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.SpectralUV
