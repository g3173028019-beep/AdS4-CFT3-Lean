import AdS4CFT3.DiskQESNonradialFullQuartic

/-!
# Exact area change caused by the cubic displacement of a two-dimensional graph

Rationalization of the true Gram roots gives the area difference
between εh₀ and εh₀+ε³h₃. Divided by ε⁴ it has a regular extension
at ε=0 equal to the measured Jacobi cross term. A bound by the sum
of quadratic energies permits integration without a separate
quartic-integrability premise for the correcting shape.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES
open AnnularRT

def crossDensity (t p q r s : ℝ) := radialWeight t*p*r+angularWeight t*q*s

def areaCorrectionQuot (eps t p q r s : ℝ) :=
  (2*crossDensity t p q r s+2*eps^2*quadratic t r s)/
    (gramRoot t (eps*p+eps^3*r) (eps*q+eps^3*s)+gramRoot t (eps*p) (eps*q))

theorem cross_density_identity {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r s : ℝ):
    crossDensity t p q r s=(K t (p+r) (q+s)-K t p q-K t r s)/(2*t^2) := by
  unfold crossDensity radialWeight angularWeight K
  field_simp [T.1.ne',(ang_pos T).ne'] <;>ring

theorem exact_area_correction {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (eps p q r s : ℝ):
    subDensity t (eps*p+eps^3*r) (eps*q+eps^3*s)-subDensity t (eps*p) (eps*q)=
      eps^4*areaCorrectionQuot eps t p q r s := by
  let A:=gramRoot t (eps*p+eps^3*r) (eps*q+eps^3*s)
  let B:=gramRoot t (eps*p) (eps*q)
  have P:0<A:=root_pos T _ _
  have Q:0<B:=root_pos T _ _
  have H:A^2-B^2=eps^4*(2*t^2*crossDensity t p q r s+2*eps^2*t^2*quadratic t r s):=by
    unfold A B;rw [root_sq T,root_sq T]
    unfold K crossDensity quadratic radialWeight angularWeight
    field_simp [T.1.ne',(ang_pos T).ne'] <;>ring
  unfold subDensity density areaCorrectionQuot
  change A/t^2-gramRoot t 0 0/t^2-(B/t^2-gramRoot t 0 0/t^2)=
    eps^4*((2*crossDensity t p q r s+2*eps^2*quadratic t r s)/(A+B))
  field_simp [T.1.ne',(add_pos P Q).ne']
  linear_combination H

theorem quadratic_cross_bounds {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r s : ℝ):
    ‖crossDensity t p q r s‖≤quadratic t p q+quadratic t r s := by
  have P:0≤radialWeight t:=div_nonneg (ang_pos T).le (sq_nonneg _)
  have Q:0≤angularWeight t:=one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (ang_pos T).le)
  have L:=mul_nonneg P (sq_nonneg (p+r))
  have M:=mul_nonneg Q (sq_nonneg (q+s))
  have R:=mul_nonneg P (sq_nonneg (p-r))
  have S:=mul_nonneg Q (sq_nonneg (q-s))
  rw [Real.norm_eq_abs,abs_le]
  unfold crossDensity quadratic
  constructor <;> nlinarith only [L,M,R,S]

theorem gram_root_at_least_one {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q : ℝ):
    1≤gramRoot t p q := by
  unfold gramRoot
  calc (1:ℝ)=sqrt 1:=sqrt_one.symm
    _≤sqrt (1+K t p q):=sqrt_le_sqrt (by linarith only [K_nonneg T p q])

theorem correction_quot_bound {t : ℝ} (T : t∈Ioo (0:ℝ) 1) {eps : ℝ} (E : |eps|≤1)
    (p q r s : ℝ):
    ‖areaCorrectionQuot eps t p q r s‖≤quadratic t p q+2*quadratic t r s := by
  have A:=gram_root_at_least_one T (eps*p+eps^3*r) (eps*q+eps^3*s)
  have B:=gram_root_at_least_one T (eps*p) (eps*q)
  have D:0<gramRoot t (eps*p+eps^3*r) (eps*q+eps^3*s)+gramRoot t (eps*p) (eps*q):=by linarith
  have E2:eps^2≤1:=by rw [←sq_abs];nlinarith only [E,abs_nonneg eps]
  have C:=quadratic_cross_bounds T p q r s
  have P:=quadratic_nonneg (Ioo_subset_Icc_self T) p q
  have Q:=quadratic_nonneg (Ioo_subset_Icc_self T) r s
  unfold areaCorrectionQuot
  rw [norm_div,Real.norm_of_nonneg D.le]
  apply (div_le_iff₀ D).mpr
  calc
    _≤‖2*crossDensity t p q r s‖+‖2*eps^2*quadratic t r s‖:=norm_add_le _ _
    _=2*‖crossDensity t p q r s‖+2*eps^2*quadratic t r s:=by
      rw [show ‖2*crossDensity t p q r s‖=2*‖crossDensity t p q r s‖ by
        rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)],
        Real.norm_of_nonneg (show 0≤2*eps^2*quadratic t r s by positivity)]
    _≤2*(quadratic t p q+2*quadratic t r s):=by
      nlinarith only [C,mul_le_mul_of_nonneg_right E2 Q]
    _≤_:=by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (show 2≤gramRoot t (eps*p+eps^3*r) (eps*q+eps^3*s)+gramRoot t (eps*p) (eps*q) by linarith only [A,B]) (by positivity)

theorem correction_quot_zero (t p q r s : ℝ):
    areaCorrectionQuot 0 t p q r s=crossDensity t p q r s := by
  unfold areaCorrectionQuot;norm_num

theorem correction_quot_cont {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r s : ℝ):
    Continuous (fun eps=>areaCorrectionQuot eps t p q r s) := by
  have A : Continuous (fun eps:ℝ=>2*crossDensity t p q r s+2*eps^2*quadratic t r s):=by fun_prop
  have B : Continuous (fun eps:ℝ=>gramRoot t (eps*p+eps^3*r) (eps*q+eps^3*s)+gramRoot t (eps*p) (eps*q)):=by
    unfold gramRoot K;fun_prop
  exact A.div B (fun eps=>(add_pos (root_pos T _ _) (root_pos T _ _)).ne')

#print axioms exact_area_correction
#print axioms correction_quot_bound
end AdS4CFT3.DiskQES
