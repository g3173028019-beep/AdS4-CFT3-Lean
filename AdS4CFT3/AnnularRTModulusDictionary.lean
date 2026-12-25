import AdS4CFT3.AnnularRTHyperbolicInversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Boundary data dictionary: the annular modulus is a conformal invariant

For the two disjoint disk contours, normalized inversion radii are u/a
and (d−u)/b. Their quotient λ>1 obeys (λ+1/λ)/2=(d²−a²−b²)/(2ab)
independently of where the limiting points are placed. Thus a rotational
annulus of half width W corresponds to a center separation satisfying
d²=a²+b²+2ab cosh(2W). This is a geometric statement, not a mutual
information or saddle dominance assumption.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def insideRadius (a u : ℝ) := u/a
def outsideRadius (b d u : ℝ) := (d-u)/b
def modulusRatio (a b d u : ℝ) := outsideRadius b d u/insideRadius a u
def circlesInvariant (a b d : ℝ) := (d^2-a^2-b^2)/(2*a*b)

theorem image_radius_squares {a b d u v : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v) :
    (insideRadius a u)^2=u/v ∧ (outsideRadius b d u)^2=(d-u)/(d-v) := by
  have vp := C.lo.trans C.ordered
  have e := sub_pos.mpr C.hi
  constructor
  · unfold insideRadius; rw [div_pow]; field_simp [ha.ne',vp.ne']; linear_combination (norm:=ring_nf) u*C.product
  · unfold outsideRadius; rw [div_pow]; field_simp [hb.ne',e.ne']; linear_combination (norm:=ring_nf) (d-u)*C.shiftedProduct

theorem image_radius_order {a b d u v : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v) :
    0 < insideRadius a u ∧ insideRadius a u<1 ∧ 1<outsideRadius b d u := by
  have h := C.shiftedProduct
  have L := sub_pos.mpr C.hi
  have E : d-v<d-u := by linarith only [C.ordered]
  have q := mul_lt_mul_of_pos_left E (L.trans E)
  refine ⟨div_pos C.lo ha,(div_lt_one ha).mpr C.radiusBetween.1,(one_lt_div hb).mpr ?_⟩
  by_contra! n; have w := pow_le_pow_left₀ (L.trans E).le n 2
  nlinarith only [h,q,w]

theorem modulusRatio_invariant {a b d u v : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v) :
    (modulusRatio a b d u+(modulusRatio a b d u)⁻¹)/2=circlesInvariant a b d := by
  have up := C.lo; have dp := sub_pos.mpr (C.ordered.trans C.hi)
  have prod := C.product; have shift := C.shiftedProduct
  unfold modulusRatio outsideRadius insideRadius circlesInvariant
  field_simp [ha.ne',hb.ne',up.ne',dp.ne']
  linear_combination (norm:=ring_nf) -(d*(d-u))*prod-d*u*shift

theorem modulusRatio_gt_one {a b d u v : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v) :
    1<modulusRatio a b d u := by
  obtain ⟨ip,i,o⟩ := image_radius_order ha hb C
  exact (one_lt_div ip).mpr (i.trans o)

theorem cosh_log_modulus {a b d u v : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v) :
    cosh (log (modulusRatio a b d u))=circlesInvariant a b d := by
  have p := zero_lt_one.trans (modulusRatio_gt_one ha hb C)
  rw [cosh_eq,exp_log p,exp_neg,exp_log p]
  exact modulusRatio_invariant ha hb C

theorem physical_separation_law {a b d u v W : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v)
    (fit : exp (2*W)=modulusRatio a b d u) :
    d^2=a^2+b^2+2*a*b*cosh (2*W) := by
  have E := cosh_log_modulus ha hb C
  rw [←fit,log_exp] at E
  unfold circlesInvariant at E; field_simp [ha.ne',hb.ne'] at E; linarith only [E]

theorem equal_disks_separation_law {a d u v W : ℝ} (ha : 0<a) (C : Coaxial a a d u v)
    (fit : exp (2*W)=modulusRatio a a d u) : d=2*a*cosh W := by
  have E := physical_separation_law ha ha C fit
  rw [cosh_two_mul] at E
  have dp := (C.lo.trans C.ordered).trans C.hi
  apply (sq_eq_sq₀ dp.le (by positivity)).mp
  linear_combination (norm:=ring_nf) E-2*a^2*(cosh_sq_sub_sinh_sq W)

#print axioms physical_separation_law
end AdS4CFT3.AnnularRT
