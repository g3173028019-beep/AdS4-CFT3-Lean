import AdS4CFT3.MellinLoopRegge
/-! # The sign, strict spin monotonicity and vanishing Regge tail of γ^{R|R⁴}
These are uniform consequences of the positive resummed integral, not
extrapolations of low-spin data. Restrict to even physical spins ℓ≥6. -/
namespace AdS4CFT3.MellinLoopAsymptotic
open Real MeasureTheory Set Filter Finset MellinInversionZeta MellinInversionResolvent
open MellinInversionFamily (E st physicalEuler)
open MellinInversionTower (cut)
open MellinCrossedChannels (a₃ b₃)
open MellinLoopRegge
open scoped Topology
noncomputable section
def shape (x:ℝ):=cut a₃ b₃ x
theorem shape_pos {x:ℝ}(hx:0<x):0<shape x:=by
  have s:=sqrt_pos.mpr hx;have h:0<MellinInversionFubini.theta x:=by unfold MellinInversionFubini.theta;positivity [arctan_pos.mpr s]
  unfold shape cut;norm_num [a₃,b₃,Fin.sum_univ_succ];positivity
def f (n:ℕ)(x:ℝ):=st n 0 x*shape x
def M (n:ℕ):=∫x,f n x ∂nu
theorem fi (n:ℕ)(hn:7<n):Integrable (f n) nu:=MellinInversionTower.converges a₃ b₃ hn
theorem f_eq (n:ℕ){x:ℝ}(hx:0<x):f n x=E n x*shape x:=by rw [f,physicalEuler n hx]
theorem f_pos (n:ℕ){x:ℝ}(hx:0<x):0<f n x:=by rw [f_eq _ hx];exact mul_pos (E_pos _ hx) (shape_pos hx)
theorem M_pos (n:ℕ)(hn:7<n):0<M n:=by apply pos_on measurableSet_Ioi (by simp) (fi n hn);intro x hx;exact f_pos n hx
theorem f_antitone {x:ℝ}(hx:0<x):Antitone (fun n=>f n x):=by
  intro n m h;change f m x≤f n x;rw [f_eq _ hx,f_eq _ hx];exact mul_le_mul_of_nonneg_right (E_antitone hx h) (shape_pos hx).le
theorem M_dec {n m:ℕ}(hn:7<n)(hm:n≤m):M m≤M n:=by
  apply integral_mono_ae (fi _ (by omega)) (fi _ hn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact f_antitone hx hm
theorem limit:Tendsto (fun j=>M (j+8)) atTop (𝓝 0):=by
  have d:=tendsto_integral_of_dominated_convergence (F:=fun j=>f (j+8)) (f:=fun _=>0) (μ:=nu) (f 8)
    (fun j=>(fi _ (by omega)).aestronglyMeasurable) (fi _ (by decide))
    (fun j=>by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
               rw [Real.norm_eq_abs,abs_of_nonneg (f_pos _ hx).le];exact f_antitone hx (by omega))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        simp_rw [f_eq _ hx];simpa using ((E_limit hx).comp (tendsto_add_atTop_nat 8)).mul_const (shape x))
  simpa [M] using d
def C:ℝ:=MellinProtectedLoop.scale/π^2
theorem C_pos:0<C:=by unfold C MellinProtectedLoop.scale;positivity
theorem physical (j:ℕ)(hj:6≤j):MellinLongLoop.shift j= -C*(mag j:ℝ)*M (j+2):=by
  rw [MellinLongLoop.all_spins j hj];unfold M f shape
  rw [MellinInversionTower.moments a₃ b₃ (by omega)];unfold MellinLongLoop.A MellinLongLoop.B C
  rw [MellinLoopRegge.simple];push_cast;field_simp [pi_ne_zero] <;>ring
theorem negative (j:ℕ)(hj:6≤j):MellinLongLoop.shift j<0:=by
  rw [physical j hj];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr C_pos) (mag_pos j)) (M_pos _ (by omega))
theorem increasing (j:ℕ)(hj:6≤j):MellinLongLoop.shift j<MellinLongLoop.shift (j+1):=by
  rw [physical j hj,physical _ (by omega)]
  have dd:(mag (j+1):ℝ)<(mag j:ℝ):=by exact_mod_cast decreasing j
  have step:=mul_lt_mul_of_pos_right dd (M_pos (j+2) (by omega))
  have cmp:=mul_le_mul_of_nonneg_left (M_dec (n:=j+2) (m:=j+1+2) (by omega) (by omega)) (mag_pos (j+1)).le
  rw [mul_assoc,mul_assoc];exact mul_lt_mul_of_neg_left (cmp.trans_lt step) (neg_lt_zero.mpr C_pos)
theorem vanishes:Tendsto (fun j=>MellinLongLoop.shift (j+6)) atTop (𝓝 0):=by
  have anti:Antitone mag:=antitone_nat_of_succ_le (fun j=>(decreasing j).le)
  have bound (j:ℕ):(mag (j+6):ℝ)≤(mag 6:ℝ):=by exact_mod_cast anti (by omega:6≤j+6)
  have h:=squeeze_zero (fun j=>mul_nonneg (mag_pos (j+6)).le (M_pos (j+8) (by omega)).le)
        (fun j=>mul_le_mul_of_nonneg_right (bound j) (M_pos (j+8) (by omega)).le)
        (by simpa using limit.const_mul (mag 6:ℝ))
  have eq (j:ℕ):MellinLongLoop.shift (j+6)= -C*((mag (j+6):ℝ)*M (j+8)):=by rw [physical _ (by omega),mul_assoc]
  simp_rw [eq];simpa using h.const_mul (-C)
#print axioms negative
#print axioms increasing
#print axioms vanishes
end
end AdS4CFT3.MellinLoopAsymptotic
