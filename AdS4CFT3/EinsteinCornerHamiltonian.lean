import AdS4CFT3.EinsteinCornerOpeningAtlas

/-!
# Finite-angle Hamilton–Jacobi density of the AdS₄ Einstein wedge

u=1/H and x²=h⁻²−u² resolves the turning singularity. The
dimensionless radial area and half opening are α=√(1+r)/√(1+r+u²)
and β=p/[r√(1+r)√(1+r+u²)], with r=u²+x² and p=u√(1+u²).
Their Legendre combination has the simple density
1−α+pβ=1−x² W, W=√(1+r+u²)/(r√(1+r)). This is the conjugate
quantity for the actual fixed-z wedge, not a free shape parameter.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.Hamilton

def a (u x : ℝ) := sqrt (1+radialSq u x)
def d (u x : ℝ) := sqrt (1+radialSq u x+u^2)
def p (u : ℝ) := u*sqrt (1+u^2)
def pSlope (u : ℝ) := (1+2*u^2)/sqrt (1+u^2)
def weight (u x : ℝ) := d u x/(radialSq u x*a u x)
def halfAngle (u x : ℝ) := p u/(radialSq u x*a u x*d u x)
def conjugate (u x : ℝ) := 1-x^2*weight u x
def displacement (u x : ℝ) := u*x*weight u x

theorem a_pos (u x : ℝ) : 0<a u x := by have h:=radialSq_nonneg u x; unfold a; positivity
theorem d_pos (u x : ℝ) : 0<d u x := by have h:=radialSq_nonneg u x; unfold d; positivity
theorem r_pos {u : ℝ} (h : 0<u) (x : ℝ) : 0<radialSq u x := by unfold radialSq; positivity
theorem a_sq (u x : ℝ) : a u x^2=1+radialSq u x := sq_sqrt (by have h:=radialSq_nonneg u x; positivity)
theorem d_sq (u x : ℝ) : d u x^2=1+radialSq u x+u^2 := sq_sqrt (by have h:=radialSq_nonneg u x; positivity)
theorem p_sq (u : ℝ) : p u^2=u^2*(1+u^2) := by unfold p; rw [mul_pow,sq_sqrt (by positivity)]

theorem physical_density (u x : ℝ) : densityU u x=a u x/d u x := by
  unfold densityU a d; rw [←sqrt_div (by have h:=radialSq_nonneg u x; positivity)]
  congr 1; unfold radialSq; ring

theorem physical_opening {u : ℝ} (h : 0<u) (x : ℝ) :
    peak u x*damping u x=halfAngle u x := by
  unfold peak damping halfAngle p; rw [physical_density,←a_sq]
  field_simp [(r_pos h x).ne',(a_pos u x).ne',(d_pos u x).ne'] <;> ring

theorem conjugation {u : ℝ} (h : 0<u) (x : ℝ) :
    1-densityU u x+p u*halfAngle u x=conjugate u x := by
  have J : radialSq u x*a u x^2-p u^2=x^2*d u x^2 := by rw [a_sq,d_sq,p_sq]; unfold radialSq; ring
  rw [physical_density]; unfold halfAngle conjugate weight
  field_simp [(r_pos h x).ne',(a_pos u x).ne',(d_pos u x).ne']
  linear_combination (norm:=ring_nf) -J

theorem momentum_slope (u : ℝ) : HasDerivAt p (pSlope u) u := by
  have z : 0<1+u^2 := by positivity
  apply ((hasDerivAt_id' u).fun_mul ((((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt z.ne')).congr_deriv
  unfold pSlope; field_simp [(sqrt_pos.mpr z).ne']
  norm_num1
  nlinarith only [sq_sqrt z.le]

theorem log_weight_chain {r a₀ d₀ : ℝ→ℝ} {t vr va vd : ℝ}
    (R : HasDerivAt r vr t) (A : HasDerivAt a₀ va t) (D : HasDerivAt d₀ vd t)
    (rp : r t≠0) (ap : a₀ t≠0) (dp : d₀ t≠0) :
    HasDerivAt (fun q=>d₀ q/(r q*a₀ q))
      ((d₀ t/(r t*a₀ t))*(vd/d₀ t-vr/r t-va/a₀ t)) t := by
  apply (D.fun_div (R.fun_mul A) (mul_ne_zero rp ap)).congr_deriv
  field_simp [rp,ap,dp] <;> ring

theorem a_jet_u (u x : ℝ) : HasDerivAt (fun v=>a v x) (u/a u x) u := by
  have s:=radialSq_nonneg u x
  apply (((((hasDerivAt_id' u).fun_pow 2).add_const (x^2)).const_add 1).sqrt (show 1+radialSq u x≠0 by positivity)).congr_deriv
  unfold a radialSq; ring

theorem d_jet_u (u x : ℝ) : HasDerivAt (fun v=>d v x) (2*u/d u x) u := by
  have s:=radialSq_nonneg u x
  have h:=(hasDerivAt_id' u).fun_pow 2
  apply (((((h.add_const (x^2)).const_add 1).fun_add h)).sqrt (show 1+radialSq u x+u^2≠0 by positivity)).congr_deriv
  unfold d radialSq; ring

theorem a_jet_x (u x : ℝ) : HasDerivAt (a u) (x/a u x) x := by
  have s:=radialSq_nonneg u x
  apply (((((hasDerivAt_id' x).fun_pow 2).const_add (u^2)).const_add 1).sqrt (show 1+radialSq u x≠0 by positivity)).congr_deriv
  unfold a radialSq; ring

theorem d_jet_x (u x : ℝ) : HasDerivAt (d u) (x/d u x) x := by
  have s:=radialSq_nonneg u x
  apply ((((((hasDerivAt_id' x).fun_pow 2).const_add (u^2)).const_add 1).add_const (u^2)).sqrt (show 1+radialSq u x+u^2≠0 by positivity)).congr_deriv
  unfold d radialSq; ring

def weightU (u x : ℝ) := weight u x*(2*u/d u x^2-2*u/radialSq u x-u/a u x^2)
def weightX (u x : ℝ) := weight u x*(x/d u x^2-2*x/radialSq u x-x/a u x^2)

theorem weight_jet_u {u : ℝ} (h : 0<u) (x : ℝ) : HasDerivAt (fun v=>weight v x) (weightU u x) u := by
  have R : HasDerivAt (fun v=>radialSq v x) (2*u) u := by
    apply (((hasDerivAt_id' u).fun_pow 2).add_const (x^2)).congr_deriv; ring
  apply (log_weight_chain R (a_jet_u u x) (d_jet_u u x) (r_pos h x).ne' (a_pos u x).ne' (d_pos u x).ne').congr_deriv
  unfold weightU weight; ring

theorem weight_jet_x {u : ℝ} (h : 0<u) (x : ℝ) : HasDerivAt (weight u) (weightX u x) x := by
  have R : HasDerivAt (radialSq u) (2*x) x := by
    apply (((hasDerivAt_id' x).fun_pow 2).const_add (u^2)).congr_deriv; ring
  apply (log_weight_chain R (a_jet_x u x) (d_jet_x u x) (r_pos h x).ne' (a_pos u x).ne' (d_pos u x).ne').congr_deriv
  unfold weightX weight; ring

#print axioms physical_opening
#print axioms conjugation
#print axioms weight_jet_u
end AdS4CFT3.EinsteinCorner.Hamilton
