import AdS4CFT3.DiskThermalModular
/-! Rotationally invariant deformations of the vacuum hemisphere.
z=R exp(u)t, ρ=R exp(u)√(1−t²), with the physical blackening function
1−m exp(3u)t³ (dimensionless mass m). The actual induced determinant
is computed prior to any perturbative truncation. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology
def shapeBlack (m t u:ℝ):ℝ:=1-m*exp (3*u)*t^3
def shapeMetric (m t u p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![((1+t*p)^2/shapeBlack m t u+(sqrt (1-t^2)*p-t/sqrt (1-t^2))^2)/t^2,0;0,(1-t^2)/t^2]
def shapeRadicand (m t u p:ℝ):ℝ:=
  (1-t^2)*(1+t*p)^2/shapeBlack m t u+((1-t^2)*p-t)^2
def shapeDensity (m t u p:ℝ):ℝ:=sqrt (shapeMetric m t u p).det

theorem shape_area {m t u p:ℝ}(ht:t∈Ioo 0 1)(hf:0<shapeBlack m t u):
    shapeDensity m t u p=sqrt (shapeRadicand m t u p)/t^2:=by
  have g:0<1-t^2:=sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
  have q:0<sqrt (1-t^2):=sqrt_pos.mpr g
  unfold shapeDensity shapeMetric
  rw [Matrix.det_fin_two]
  change sqrt ((((1+t*p)^2/shapeBlack m t u+(sqrt (1-t^2)*p-t/sqrt (1-t^2))^2)/t^2)*((1-t^2)/t^2)-0*0)=_
  simp only [mul_zero,sub_zero]
  have eq:(((1+t*p)^2/shapeBlack m t u+(sqrt (1-t^2)*p-t/sqrt (1-t^2))^2)/t^2)*((1-t^2)/t^2)
    =shapeRadicand m t u p/(t^2)^2:=by
    unfold shapeRadicand
    set Q:=sqrt (1-t^2)
    have ss:Q^2=1-t^2:=sq_sqrt g.le
    have n:Q≠0:=q.ne'
    rw [←ss]
    field_simp [hf.ne',n,ht.1.ne']
  rw [eq,Real.sqrt_div (by unfold shapeRadicand;positivity),sqrt_sq (sq_nonneg _)]

theorem pure_shape_radicand (t u p:ℝ):
    shapeRadicand 0 t u p=1+(1-t^2)*p^2:=by
  unfold shapeRadicand shapeBlack
  simp;ring

theorem fixed_shape_thermal (m t:ℝ):
    shapeRadicand m t 0 0=(1-m*t^5)/(1-m*t^3) ∨ 1-m*t^3=0:=by
  by_cases h:1-m*t^3=0
  · exact Or.inr h
  · left
    unfold shapeRadicand shapeBlack
    simp
    field_simp [h,show 1-t^3*m≠0 by rw [mul_comm];exact h] <;>ring

def trial (t:ℝ):ℝ:= -(t^3+t^5)/8
def trialD (t:ℝ):ℝ:= -(3*t^2+5*t^4)/8
def kinetic (t:ℝ):ℝ:=(1-t^2)/t^2
def sourceD (t:ℝ):ℝ:=(1-t^2)*t^2
def sourceV (t:ℝ):ℝ:=3*t*(1-t^2)/2
def constTerm (t:ℝ):ℝ:=(1-t^2)*t^4/2-(1-t^2)^2*t^4/8
def quadratic (t v p:ℝ):ℝ:=kinetic t*p^2/2+sourceD t*p+sourceV t*v+constTerm t

theorem trial_derivative (t:ℝ):HasDerivAt trial (trialD t) t:=by
  unfold trial trialD
  convert ((((hasDerivAt_id' t).pow 3).fun_add ((hasDerivAt_id' t).pow 5)).neg).div_const 8 using 1
  norm_num <;>ring

theorem trial_flux {t:ℝ}(ht:t∈Ioo 0 1):
    kinetic t*trialD t+sourceD t= -3*(1-t^2)^2/8:=by
  unfold kinetic trialD sourceD
  field_simp [ht.1.ne'];ring

theorem flux_derivative (t:ℝ):
    HasDerivAt (fun t:ℝ=> -3*(1-t^2)^2/8) (sourceV t) t:=by
  unfold sourceV
  convert ((((hasDerivAt_id' t).pow 2).const_sub (1:ℝ)).pow 2).const_mul (-3/8) using 1 <;>norm_num <;>ring

theorem quadratic_completion (t v p:ℝ):
    quadratic t v p-quadratic t (trial t) (trialD t)=
      kinetic t*(p-trialD t)^2/2+(kinetic t*trialD t+sourceD t)*(p-trialD t)+sourceV t*(v-trial t):=by
  unfold quadratic;ring

#print axioms shape_area
#print axioms trial_derivative
#print axioms flux_derivative
#print axioms quadratic_completion
end AdS4CFT3.DiskThermal
