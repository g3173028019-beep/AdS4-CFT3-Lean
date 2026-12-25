import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Power gain for a driven AdS Euler mode

If r u′=−a u+f and rᵇ f is bounded, all exponents b<a propagate
through the radial evolution. The comparison function is differentiated
on each finite interval, not integrated from an unprescribed UV endpoint.
This will control each transient metric and BF coordinate before identifying
the resonant scalar boundary data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter
open scoped Topology

lemma power_ode_weight {a r : ℝ} (p : 0<r) {u f : ℝ→ℂ}
    (J : HasDerivAt u ((-(a:ℂ)*u r+f r)/(r:ℂ)) r) :
    HasDerivAt (fun t=>(t^a:ℝ)*u t) ((r^(a-1):ℝ)*f r) r := by
  have W:=((Real.hasDerivAt_rpow_const (p:=a) (Or.inl p.ne')).ofReal_comp).fun_mul J
  apply W.congr_deriv
  rw [Real.rpow_sub p,Real.rpow_one];push_cast;field_simp [Complex.ofReal_ne_zero.mpr p.ne'] <;> ring

theorem damped_gain {a b c K : ℝ} (cp : 0<c) (ab : b<a) (k : 0≤K) {u f : ℝ→ℂ}
    (J : ∀r,c≤r → HasDerivAt u ((-(a:ℂ)*u r+f r)/(r:ℂ)) r)
    (B : ∀r,c≤r → ‖f r‖≤K/r^b) {t : ℝ} (ct : c≤t) :
    t^b*‖u t‖≤c^b*‖u c‖+K/(a-b) := by
  let v:=fun r : ℝ=>(r^a:ℝ)*u r
  let M:=fun r : ℝ=>‖v c‖+K/(a-b)*(r^(a-b)-c^(a-b))
  have D (r : ℝ) (h : c≤r):=power_ode_weight (cp.trans_le h) (J r h)
  have M' (r : ℝ) (h : c≤r):HasDerivAt M (K*r^(a-b-1)) r:=by
    have s:=((Real.hasDerivAt_rpow_const (p:=a-b) (Or.inl (cp.trans_le h).ne')).sub_const (c^(a-b))).const_mul (K/(a-b))
    apply (s.const_add ‖v c‖).congr_deriv
    field_simp [(sub_pos.mpr ab).ne'] <;> ring
  have X:=image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f:=v) (a:=c) (b:=t) (B:=M)
    (fun r h=>(D r h.1).continuousAt.continuousWithinAt)
    (fun r h=>(D r h.1).hasDerivWithinAt)
    (show ‖v c‖≤M c by simp [M])
    (fun r h=>(M' r h.1).continuousAt.continuousWithinAt)
    (fun r h=>(M' r h.1).hasDerivWithinAt)
    (fun r h=>show ‖(r^(a-1):ℝ)*(f r)‖≤K*r^(a-b-1) by
      have p:=cp.trans_le h.1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos p _)]
      calc
        _ ≤ r^(a-1)*(K/r^b):=mul_le_mul_of_nonneg_left (B r h.1) (Real.rpow_nonneg p.le _)
        _ = _ := by rw [show a-b-1=(a-1)-b by ring,Real.rpow_sub p (a-1) b];ring)
    (right_mem_Icc.mpr ct)
  have pt:=cp.trans_le ct
  have n (r : ℝ) (h : 0<r) : ‖v r‖=r^a*‖u r‖:=by
    dsimp [v];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos h _)]
  change ‖v t‖≤‖v c‖+_*(t^(a-b)-c^(a-b)) at X
  rw [n t pt,n c cp] at X
  have B0:K/(a-b)*c^(a-b)≥0:=mul_nonneg (div_nonneg k (sub_pos.mpr ab).le) (Real.rpow_nonneg cp.le _)
  have ht:0<t^(a-b):=Real.rpow_pos_of_pos pt _
  have hc:c^(a-b)≤t^(a-b):=Real.rpow_le_rpow cp.le ct (sub_pos.mpr ab).le
  have eq (r : ℝ) (p : 0<r):r^a=r^(a-b)*r^b:=by rw [←Real.rpow_add p];congr 1;ring
  rw [eq t pt,eq c cp] at X
  refine le_of_mul_le_mul_left ?_ ht
  have hgt:=mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.rpow_nonneg cp.le b) (norm_nonneg (u c)))
  nlinarith only [X,B0,hgt]

#print axioms damped_gain
end AdS4CFT3.Scalar.Thermal.Polar.UV
