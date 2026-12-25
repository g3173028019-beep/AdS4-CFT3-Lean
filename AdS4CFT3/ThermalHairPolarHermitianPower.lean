import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A common two-end Green power lemma for the physical master channels

One real multiplier covers the complex-frequency gravitational and BF
systems and the separate static identity. Positivity is pointwise; the
two endpoint limits, rather than assumed energy integrability, suffice
even with a regular-singular horizon and logarithmic conformal modes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Power
open Complex Filter Set
open scoped Topology ComplexConjugate

theorem multiplier_jet {u p : ℝ→ℂ} {r : ℝ} {v w : ℂ} (a : HasDerivAt u v r)
    (b : HasDerivAt p w r) (c : ℂ) :
    HasDerivAt (fun t=>(c*(p t*conj (u t))).re)
      (c*(w*conj (u r)+p r*conj v)).re r := by
  have k:HasDerivAt (fun t=>conj (u t)) (conj v) r:=by simpa only [Complex.star_def] using a.star
  have j:HasDerivAt (fun t=>c*(p t*conj (u t))) (c*(w*conj (u r)+p r*conj v)) r :=(b.fun_mul k).const_mul c
  simpa only [Function.comp_def,Complex.reCLM_apply] using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt r j

theorem polarization (k a b : ℝ) (z u p : ℂ) :
    (conj z*((((a:ℂ)*z^2+(b:ℂ))*u)*conj u+p*conj ((k:ℂ)*p))).re=
      z.re*(k*normSq p+(a*normSq z+b)*normSq u) := by
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply];ring

theorem multiplier_limit {F : Filter ℝ} {u p : ℝ→ℂ} {v w : ℂ} (a : Tendsto u F (𝓝 v)) (b : Tendsto p F (𝓝 w)) (c : ℂ) :
    Tendsto (fun t=>(c*(p t*conj (u t))).re) F (𝓝 (c*(w*conj v)).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp ((b.mul (Complex.continuous_conj.continuousAt.tendsto.comp a)).const_mul c)

theorem zero_ends {R : ℝ} {work density : ℝ→ℝ}
    (jet : ∀r,R<r → HasDerivAt work (density r) r) (pos : ∀r,R<r → 0≤density r)
    (ir : Tendsto work (𝓝[>]R) (𝓝 0)) (uv : Tendsto work atTop (𝓝 0)) :
    ∀r,R<r → work r=0 ∧ density r=0 := by
  have mono:MonotoneOn work (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun r h=>(jet r h).continuousAt.continuousWithinAt
    · exact fun r h=>(jet r (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro r hr;have h:R<r:=interior_subset hr;rw [(jet r h).deriv];exact pos r h
  have van (r : ℝ) (h : R<r) : work r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto uv;filter_upwards [eventually_ge_atTop r] with s e using mono h (h.trans_le e) e
    · apply le_of_tendsto ir;filter_upwards [Ioo_mem_nhdsGT h] with s e using mono e.1 h e.2.le
  intro r h
  have j:HasDerivAt work 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds h] with t ht using van t ht)
  exact ⟨van r h,(jet r h).unique j⟩

#print axioms multiplier_jet
#print axioms zero_ends
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Power
