import AdS4CFT3.WilsonThermalDictionary
/-! Fixed-turning-depth Wilson variational principle and classification
of positive-slope stationary graphs with a regular vertical turn.
The conserved quantity is the canonical momentum of the true
Nambu–Goto static integrand, not the RT momentum. -/
noncomputable section
namespace AdS4CFT3.WilsonThermal
open Real Set Filter MeasureTheory
open scoped Topology
def admissible (Z:ℝ)(p:ℝ→ℝ):Prop:=
  IntegrableOn p (Ioo (0:ℝ) 1) ∧ IntegrableOn (fun t=>counter Z t (p t)) (Ioo (0:ℝ) 1)
def graphWidth (Z:ℝ)(p q:ℝ→ℝ):ℝ:=
  Z*((∫t in Ioo (0:ℝ) 1,p t)+(∫t in Ioo (0:ℝ) 1,q t))
def graphPotential (Z:ℝ)(p q:ℝ→ℝ):ℝ:=
  ((∫t in Ioo (0:ℝ) 1,counter Z t (p t))+(∫t in Ioo (0:ℝ) 1,counter Z t (q t))-2)/Z

def momentum (Z t p:ℝ):ℝ:=
  black (Z*t)*p/(t^2*sqrt (1+black (Z*t)*p^2))

theorem branch_bound {Z:ℝ}(hz:Z∈Ioo 0 1){p:ℝ→ℝ}(hp:admissible Z p):
    offset Z+sqrt (black Z)*(∫t in Ioo (0:ℝ) 1,p t)≤∫t in Ioo (0:ℝ) 1,counter Z t (p t):=by
  have ci:=calibration_integrable (Ioo_subset_Icc_self hz)
  have hi:=hp.1.const_mul (sqrt (black Z))
  have H:=integral_mono_ae (ci.add hi) hp.2
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact point_bound hz ht (p t))
  change (∫t in Ioo (0:ℝ) 1,calibration Z t+sqrt (black Z)*p t)≤_ at H
  rw [integral_add ci hi,integral_const_mul] at H
  exact H

theorem fixed_depth_min {Z:ℝ}(hz:Z∈Ioo 0 1){p q:ℝ→ℝ}(hp:admissible Z p)(hq:admissible Z q)
    (w:graphWidth Z p q=width Z):
    potential Z≤graphPotential Z p q:=by
  have L:=branch_bound hz hp
  have R:=branch_bound hz hq
  have e:(∫t in Ioo (0:ℝ) 1,p t)+(∫t in Ioo (0:ℝ) 1,q t)=2*slopeIntegral Z:=by
    unfold graphWidth width at w
    unfold slopeIntegral
    apply (mul_left_cancel₀ hz.1.ne')
    linarith
  rw [potential_identity hz]
  unfold graphPotential
  apply (le_div_iff₀ hz.1).mpr
  rw [show 2/Z*(offset Z+sqrt (black Z)*slopeIntegral Z-1)*Z=2*(offset Z+sqrt (black Z)*slopeIntegral Z-1) by field_simp [hz.1.ne'] <;>ring]
  linarith [congrArg (fun r:ℝ=>sqrt (black Z)*r) e]

theorem slope_momentum {Z t:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    momentum Z t (turnSlope Z t)=sqrt (black Z):=by
  have tz:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
  have b:=StripThermal.black_pos tz
  have q0:=q_bounds hz ht
  have a:=sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ q0.1.le q0.2 (by norm_num : 2≠0)))
  have f:=sqrt_pos.mpr b
  unfold momentum
  rw [slope_sqrt_exact hz ht]
  unfold turnSlope
  set B:=sqrt (black (Z*t))
  set A:=sqrt (1-q Z t^2)
  have Bn:B≠0:=f.ne'
  have An:A≠0:=a.ne'
  have Bs:B^2=black (Z*t):=sq_sqrt b.le
  have Q:q Z t*B=sqrt (black Z)*t^2:=by
    unfold q
    change (sqrt (black Z)*t^2/B)*B=_
    field_simp [Bn]
  change black (Z*t)*(q Z t/(A*B))/(t^2*(1/A))=sqrt (black Z)
  rw [←Bs]
  field_simp [Bn,An,ht.1.ne']
  nlinarith

theorem momentum_p_deriv {Z t:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1)(p:ℝ):
    HasDerivAt (momentum Z t) (black (Z*t)/(t^2*(sqrt (1+black (Z*t)*p^2))^3)) p:=by
  have tz:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
  have B:=StripThermal.black_pos tz
  let b:=black (Z*t)
  have r:0<1+b*p^2:=by dsimp [b];positivity
  have D:HasDerivAt (fun x:ℝ=>sqrt (1+b*x^2)) (2*b*p/(2*sqrt (1+b*p^2))) p:=by
    have h:=(((hasDerivAt_id' p).pow 2).const_mul b).const_add 1
    convert h.sqrt r.ne' using 1 <;>simp only [Pi.pow_apply] <;>ring
  have H:=((hasDerivAt_id' p).const_mul b).fun_div (D.const_mul (t^2)) (mul_ne_zero (pow_ne_zero 2 ht.1.ne') (sqrt_pos.mpr r).ne')
  convert H using 1
  · unfold momentum;rfl
  · change b/(t^2*(sqrt (1+b*p^2))^3)=_
    set Q:=sqrt (1+b*p^2)
    have Qn:Q≠0:=(sqrt_pos.mpr r).ne'
    have Qs:Q^2=1+b*p^2:=sq_sqrt r.le
    field_simp [Qn,ht.1.ne']
    nlinarith [congrArg (fun x:ℝ=>b*t^2*x) Qs]

theorem momentum_strict {Z t:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1):
    StrictMono (momentum Z t):=by
  apply strictMono_of_deriv_pos
  intro p
  rw [(momentum_p_deriv hz ht p).deriv]
  have tz:Z*t∈Ioo 0 1:=⟨mul_pos hz.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hz.1).trans_le (by simpa using hz.2.le)⟩
  have b:=StripThermal.black_pos tz
  have r:0<1+black (Z*t)*p^2:=by positivity
  exact div_pos b (mul_pos (sq_pos_of_pos ht.1) (pow_pos (sqrt_pos.mpr r) _))

theorem momentum_unique {Z t p:ℝ}(hz:Z∈Ioo 0 1)(ht:t∈Ioo 0 1)
    (h:momentum Z t p=sqrt (black Z)):p=turnSlope Z t:=by
  apply (momentum_strict hz ht).injective
  exact h.trans (slope_momentum hz ht).symm

#print axioms fixed_depth_min
#print axioms momentum_unique
end AdS4CFT3.WilsonThermal
