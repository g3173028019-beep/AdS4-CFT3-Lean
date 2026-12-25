import Mathlib

/-!
# Normalized scalar potential bound from an exact UV cancellation face

The corrected scalar potential is a rational smooth expression in
the compactified physical data. An exact vanishing face, rather than
a Taylor expansion truncated in the logarithmically growing BF
amplitude, gives a quantitative bound after division by rho.
This lemma states the precise analytic mechanism: local C¹ control
and a displacement O(rho) from the face suffice. It is applied to
the actual normalized coefficients after the algebraic cancellation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

theorem smooth_face_quotient_bounded
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:E→ℝ} {a:E} {x y:ℝ→E} {rho:ℝ→ℝ} {C:ℝ}
    (hf:ContDiffAt ℝ 1 f a)
    (X:Tendsto x atTop (𝓝 a)) (Y:Tendsto y atTop (𝓝 a))
    (Z:∀ᶠ r in atTop,f (y r)=0)
    (P:∀ᶠ r in atTop,0<rho r)
    (B:∀ᶠ r in atTop,‖x r-y r‖≤C*rho r) (cp:0≤C):
    ∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,‖f (x r)/rho r‖≤K:=by
  obtain ⟨k,t,ht,hk⟩:=hf.exists_lipschitzOnWith
  refine ⟨(k:ℝ)*C,mul_nonneg k.coe_nonneg cp,?_⟩
  filter_upwards [X.eventually ht,Y.eventually ht,Z,P,B] with r xr yr z p b
  have h:=hk.dist_le_mul (x r) xr (y r) yr
  rw [dist_eq_norm,dist_eq_norm,z,sub_zero] at h
  have h':‖f (x r)‖≤(k:ℝ)*(C*rho r):=h.trans (mul_le_mul_of_nonneg_left b k.coe_nonneg)
  rw [norm_div,Real.norm_of_nonneg p.le]
  apply (div_le_iff₀ p).mpr
  simpa only [mul_assoc] using h'

/-- A finite radial interval between controlled UV and IR zones
cannot hide an unbounded finite continuous potential coefficient. -/
theorem compact_radial_coefficient_bound {R a b : ℝ} (ha:R<a) (hab:a≤b) {f:ℝ→ℝ}
    (C:ContinuousOn f (Ioi R))
    {A B:ℝ} (ap:0 ≤ A) (bp:0≤B)
    (L:∀r∈Ioo R a,‖f r‖ ≤ A) (U:∀r≥b,‖f r‖≤B):
    ∃ K:ℝ,0≤K ∧ ∀r>R,‖f r‖≤K:=by
  have sub:Icc a b⊆Ioi R:=fun r h=>ha.trans_le h.1
  have cc:ContinuousOn (fun r=>‖f r‖) (Icc a b):=(C.mono sub).norm
  have ne:(Icc a b).Nonempty:=⟨a,le_rfl,hab⟩
  obtain ⟨r,hr,hmax⟩:=isCompact_Icc.exists_isMaxOn ne cc
  refine ⟨max (max A B) ‖f r‖,le_trans (norm_nonneg _) (le_max_right _ _),?_⟩
  intro t ht
  by_cases ta:t<a
  · exact (L t ⟨ht,ta⟩).trans ((le_max_left A B).trans (le_max_left _ _))
  by_cases tb:b≤t
  · exact (U t tb).trans ((le_max_right A B).trans (le_max_left _ _))
  exact (hmax (show t∈Icc a b from ⟨le_of_not_gt ta,le_of_not_ge tb⟩)).trans (le_max_right _ _)

open Complex ComplexConjugate

def twoPotential (a b c:ℝ) (X Y:ℂ):ℝ:=
  a*normSq X+2*b*(conj X*Y).re+c*normSq Y

theorem cross_real_bound (X Y:ℂ):
    |2*(conj X*Y).re|≤normSq X+normSq Y:=by
  rw [abs_le]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  constructor
  · nlinarith [sq_nonneg (X.re+Y.re),sq_nonneg (X.im+Y.im)]
  · nlinarith [sq_nonneg (X.re-Y.re),sq_nonneg (X.im-Y.im)]

theorem twoPotential_lower_bound {a b c K:ℝ} (h:0≤K)
    (A:|a|≤K) (B:|b|≤K) (C:|c|≤K) (X Y:ℂ):
    -2*K*(normSq X+normSq Y)≤twoPotential a b c X Y:=by
  have x:=normSq_nonneg X
  have y:=normSq_nonneg Y
  have a0:=mul_le_mul_of_nonneg_right (abs_le.mp A).1 x
  have c0:=mul_le_mul_of_nonneg_right (abs_le.mp C).1 y
  have b0:|b*(2*(conj X*Y).re)|≤K*(normSq X+normSq Y):=by
    rw [abs_mul]
    exact mul_le_mul B (cross_real_bound X Y) (abs_nonneg _) h
  unfold twoPotential
  nlinarith [(abs_le.mp b0).1]

theorem scaled_weight_gram_lower {A G eta m delta:ℝ}
    (a:0<A) (g:0<G) (h:0 ≤ m) (hm:|eta| ≤ m) (dp:0<delta)
    (da:delta*(1+2*m^2) ≤ A) (dg:2*delta ≤ G) (X Y:ℂ):
    delta*(normSq X+normSq Y)≤
      A*normSq X+G*normSq (Y+(eta:ℂ)*X):=by
  have eta0:eta^2 ≤ m^2:=sq_le_sq.mpr (by simpa [abs_of_nonneg h] using hm)
  have E:normSq Y≤2*normSq (Y+(eta:ℂ)*X)+2*eta^2*normSq X:=by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    nlinarith [sq_nonneg (Y.re+2*eta*X.re),sq_nonneg (Y.im+2*eta*X.im)]
  have X0:=normSq_nonneg X
  have V0:=normSq_nonneg (Y+(eta:ℂ)*X)
  have e1:=mul_le_mul_of_nonneg_right eta0 X0
  have e2:delta*(normSq X+normSq Y)≤delta*((1+2*m^2)*normSq X+2*normSq (Y+(eta:ℂ)*X)):=by
    apply mul_le_mul_of_nonneg_left _ dp.le
    linarith
  have e3:=mul_le_mul_of_nonneg_right da X0
  have e4:=mul_le_mul_of_nonneg_right dg V0
  nlinarith

theorem normalized_potential_weight_comparison {a b c K A G eta m delta:ℝ}
    (h:0≤K) (ha:|a|≤K) (hb:|b|≤K) (hc:|c|≤K)
    (aa:0<A) (gg:0<G) (mm:0 ≤ m) (etaB:|eta| ≤ m) (dp:0<delta)
    (da:delta*(1+2*m^2) ≤ A) (dg:2*delta ≤ G) (X Y:ℂ):
    -(2*K/delta)*(A*normSq X+G*normSq (Y+(eta:ℂ)*X))≤twoPotential a b c X Y:=by
  have v:=twoPotential_lower_bound h ha hb hc X Y
  have w:=scaled_weight_gram_lower aa gg mm etaB dp da dg X Y
  have W:0≤2*K/delta:=by positivity
  have q:=mul_le_mul_of_nonneg_left w W
  have e:(2*K/delta)*delta=2*K:=div_mul_cancel₀ _ dp.ne'
  rw [←mul_assoc,e] at q
  linarith

#print axioms smooth_face_quotient_bounded
#print axioms normalized_potential_weight_comparison
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
