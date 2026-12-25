import AdS4CFT3.TwistedRomansGeometry
/-! # Original magnetic flux and extremal throat.
The Maxwell equations are checked by actual coordinate derivatives of
the densitized antisymmetric field, using the Lorentzian determinant.
The horizon is a double zero and the near-horizon lapse coefficient
gives AdS2 radius 1/2 in unit AdS4 radius. -/
noncomputable section
namespace AdS4CFT3.Twisted.Romans
open Real Graviton Renyi.Shape.Tensor Finset
open scoped Topology

def volumeDensity (x:Point):ℝ:=2*x.r^2/x.ρ^2
theorem actual_volume {x:Point}(r:1/sqrt 2<x.r)(z:x.ρ≠0):
    sqrt (-(∏i:I,(fields i x).x))=volumeDensity x:=by
  have rp:0<x.r:=(by positivity : 0<1/sqrt 2).trans r
  have h:=lapse_pos r
  have e:-(∏i:I,(fields i x).x)=(volumeDensity x)^2:=by
    simp [Fin.prod_univ_four,fields,jet,radial,spread,hor,volumeDensity]
    field_simp [h.ne',z] <;> ring
  rw [e,Real.sqrt_sq (by unfold volumeDensity;positivity)]

def densitizedFlux (x:Point)(i j:I):ℝ:=
  volumeDensity x*magneticForm x.ρ i j/((fields i x).x*(fields j x).x)
theorem densitizedFlux_exact {x:Point}(r:1/sqrt 2<x.r)(z:x.ρ≠0)(i j:I):
    densitizedFlux x i j=if i=2 ∧ j=3 then 1/x.r^2 else if i=3 ∧ j=2 then -(1/x.r^2) else 0:=by
  have rp:0<x.r:=(by positivity : 0<1/sqrt 2).trans r
  have f:=lapse_pos r
  fin_cases i <;> fin_cases j <;>norm_num [densitizedFlux,volumeDensity,magneticForm,fields,jet,radial,spread,hor] <;>field_simp [rp.ne',f.ne',z]

theorem maxwell_divergence {x:Point}(r:1/sqrt 2<x.r)(z:x.ρ≠0)(j:I):
    (∑i:I,deriv (fun t=>densitizedFlux (step x i t) i j) 0)=0:=by
  have ro(i:I):∀ᶠ t:ℝ in 𝓝 0,1/sqrt 2<(step x i t).r:=by
    have hc:Continuous (fun t=>(step x i t).r):=by unfold step;split_ifs <;> fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using r)
  have zo(i:I):∀ᶠ t:ℝ in 𝓝 0,(step x i t).ρ≠0:=by
    have hc:Continuous (fun t=>(step x i t).ρ):=by unfold step;split_ifs <;> fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using z)
  have p(i:I):deriv (fun t=>densitizedFlux (step x i t) i j) 0=0:=by
    have ev:(fun t=>densitizedFlux (step x i t) i j)=ᶠ[𝓝 0] fun _=>densitizedFlux x i j:=by
      filter_upwards [ro i,zo i] with t rt zt
      rw [densitizedFlux_exact rt zt,densitizedFlux_exact r z]
      fin_cases i <;>fin_cases j <;>simp [step]
    rw [Filter.EventuallyEq.deriv_eq ev];simp
  simp only [p,sum_const_zero]

def horizonRadius:ℝ:=1/sqrt 2
theorem horizonRadius_pos:0<horizonRadius:=by unfold horizonRadius;positivity
theorem horizon_lapse_data:lapse horizonRadius=0 ∧ lapseD horizonRadius=0 ∧ lapseDD horizonRadius=8:=by
  have h:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  have z:Real.sqrt 2≠0:=by positivity
  constructor
  · unfold lapse horizonRadius;field_simp [z];nlinarith
  constructor
  · unfold lapseD horizonRadius;field_simp [z];nlinarith [congrArg (fun t:ℝ=>t*sqrt 2) h]
  · unfold lapseDD horizonRadius;field_simp [z];nlinarith [congrArg (fun t:ℝ=>t^2) h]

#print axioms actual_volume
#print axioms maxwell_divergence
#print axioms horizon_lapse_data
end AdS4CFT3.Twisted.Romans
