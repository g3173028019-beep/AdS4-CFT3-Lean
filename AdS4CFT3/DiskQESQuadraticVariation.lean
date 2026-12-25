import AdS4CFT3.DiskQESJacobiGreen

/-!
# The FLM shape term lowers the generalized entropy only at the next order

The area prefactor is L²/(4G). For h_phys=(4G/L²)h, the part
depending on the displacement at order 4G/L² is the hemisphere
Jacobi quadratic form plus the bulk-entropy linear functional.
The identity here is an actual integrated square completion, with
the UV and axis boundary terms evaluated. Competitors need not
be rotational: an arbitrary angular slope costs nonnegative energy.
Other one-loop effects, metric backreaction and counterterms are
not equated to this particular shape contribution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES
open AnnularRT

def quadratic (t p q : ℝ) := (radialWeight t*p^2+angularWeight t*q^2)/2
def jacobiArea (g q : ℝ→ℝ) := ∫t in (0:ℝ)..1,quadratic t (g t) (q t)
def shapeScore (j h g q : ℝ→ℝ) := jacobiArea g q+∫t in (0:ℝ)..1,j t*h t

/-- A radial ray of a fixed-boundary comparison surface. The finite
Jacobi area condition excludes moving the boundary anchor with UV
divergent gradient. Angular derivatives of genuine maps may be used
for q; the inequality actually holds for any finite-energy q. -/
structure FixedRay (h g q : ℝ→ℝ) : Prop where
  height : ContinuousOn h (Icc 0 1)
  gradient : ContinuousOn g (Icc 0 1)
  deriv : ∀t∈Ioo (0:ℝ) 1, HasDerivAt h (g t) t
  anchor : h 0=0
  finite : IntervalIntegrable (fun t=>quadratic t (g t) (q t)) volume 0 1

theorem closed_radial_energy (j : ℝ→ℝ) {t : ℝ} (T : 0≤t) :
    quadratic t (slope j t) 0 = -tailSource j t*slope j t/2 := by
  rcases T.lt_or_eq with pos|eq
  · have F:=radial_current pos j
    unfold quadratic; simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero]
    rw [←F]; ring
  · subst t; rw [(slopes_at_ends j).1]; simp [quadratic]

theorem jacobi_form_finite {j : ℝ→ℝ} (J : Continuous j) :
    ContinuousOn (fun t=>quadratic t (slope j t) 0) (Icc (0:ℝ) 1) := by
  have a : Continuous (tailSource j) := continuous_iff_continuousAt.mpr (fun t=>(tail_d J t).continuousAt)
  have C : Continuous (fun t=> -tailSource j t*slope j t/2) := (a.neg.mul (slope_regular J)).div_const 2
  exact C.continuousOn.congr (fun t T=>closed_radial_energy j T.1)

theorem minimizing_ray {j : ℝ→ℝ} (J : Continuous j) :
    FixedRay (displacement j) (slope j) (fun _=>0) where
  height := (displacement_regular J).continuousOn
  gradient := (slope_regular J).continuousOn
  deriv := fun t _=>displacement_d J t
  anchor := anchored j
  finite := (jacobi_form_finite J).intervalIntegrable_of_Icc zero_le_one

theorem pointwise_completion {j : ℝ→ℝ} {t : ℝ} (T : 0<t) (h g q : ℝ) :
    quadratic t g q+j t*h-(quadratic t (slope j t) 0+j t*displacement j t)-
      quadratic t (g-slope j t) q =
      j t*(h-displacement j t)-tailSource j t*(g-slope j t) := by
  have H:=radial_current T j
  rw [←neg_eq_iff_eq_neg.mpr H]; unfold quadratic; ring

theorem bulk_work_cancel {j h g q : ℝ→ℝ} (J : Continuous j) (H : FixedRay h g q) :
    (∫t in (0:ℝ)..1,j t*(h t-displacement j t)-tailSource j t*(g t-slope j t))=0 := by
  have Tc : Continuous (tailSource j) := continuous_iff_continuousAt.mpr (fun t=>(tail_d J t).continuousAt)
  have Dcont:=(displacement_regular J).continuousOn (s:=Icc (0:ℝ) 1)
  have Gcont:=(slope_regular J).continuousOn (s:=Icc (0:ℝ) 1)
  let primitive := fun t=> -tailSource j t*(h t-displacement j t)
  have C : ContinuousOn primitive (Icc (0:ℝ) 1) := (Tc.neg.continuousOn).mul (H.height.sub Dcont)
  have I : IntervalIntegrable (fun t=>j t*(h t-displacement j t)-tailSource j t*(g t-slope j t)) volume 0 1 :=
    ((J.continuousOn.mul (H.height.sub Dcont)).sub (Tc.continuousOn.mul (H.gradient.sub Gcont))).intervalIntegrable_of_Icc zero_le_one
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C (fun t T=> by
    have Z : HasDerivAt (fun x=> -tailSource j x) (j t) t := by
      simpa only [zero_sub,neg_neg] using (tail_d J t).const_sub 0
    apply (Z.fun_mul ((H.deriv t T).fun_sub (displacement_d J t))).congr_deriv
    ring) I
  simpa [primitive,tailSource,H.anchor,anchored] using F

theorem quadratic_nonneg {t : ℝ} (T : t∈Icc (0:ℝ) 1) (p q : ℝ) : 0≤quadratic t p q := by
  have a : 0≤ang t := by unfold ang; nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith [T.1])]
  unfold quadratic radialWeight angularWeight; positivity

theorem flat_ray : FixedRay (fun _=>0) (fun _=>0) (fun _=>0) where
  height := continuousOn_const
  gradient := continuousOn_const
  deriv := fun t _=>hasDerivAt_const t 0
  anchor := rfl
  finite := by simpa [quadratic] using (intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=1) (c:=(0:ℝ)))

end AdS4CFT3.DiskQES
