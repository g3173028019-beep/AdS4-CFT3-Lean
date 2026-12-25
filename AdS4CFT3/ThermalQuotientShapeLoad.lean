import AdS4CFT3.ThermalQuotientPohozaev
import AdS4CFT3.ThermalQuotientGravitySource

/-! Horizon-radius deformation of the vacuum hyperbolic black hole.
Using z=√u turns the logarithmically unbounded formal unit-u load into
a genuinely continuous transformed density, including the BF endpoint. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qVacMass (R:ℝ):ℝ:=(R^3-R)/2
def qShapeShift (R:ℝ):ℝ:=1-1/R^2
def qShapeB (u:ℝ):ℝ:=u/(1+sqrt u)
def qShapeBD (u:ℝ):ℝ:=(2+sqrt u)/(2*(1+sqrt u)^2)
def qBDerivFlux (u:ℝ):ℝ:=qShapeWeight u*deriv qStatic u
def qShapeBracket (u:ℝ):ℝ:=(1-u)*qShapeBD u*qLogSlope u-9/(16*(1+sqrt u))
def qSquareLoad (z:ℝ):ℝ:= -4*z*qRed (z^2)^2*qShapeBracket (z^2)
lemma qSchwarzschild_weight {R u:ℝ}(A:0<R)(U:0<u):
    sqrt u*qBlack (R/sqrt u) (qVacMass R)/R^2=qP u+qShapeShift R*qShapeWeight u:=by
  have S:=Real.sq_sqrt U.le;have H:0<sqrt u:=Real.sqrt_pos.mpr U
  rw[qBlack,qVacMass,qP,qShapeShift,qShapeWeight,Real.rpow_neg U.le,←Real.sqrt_eq_rpow]
  field_simp[A.ne',U.ne',H.ne'];ring_nf;rw[S,show sqrt u^3=u*sqrt u by rw[pow_succ,S] ];ring
lemma qShapeB_flux {u:ℝ}(U:0<u):qShapeB u*qP u=qShapeWeight u:=by
  rw[qShapeB,qP,qShapeWeight,Real.rpow_neg U.le,←Real.sqrt_eq_rpow];have H:=Real.sqrt_pos.mpr U;field_simp[H.ne',show 1+sqrt u≠0 by positivity];nlinarith [Real.sq_sqrt U.le,congrArg (fun x:ℝ=>x*sqrt u) (Real.sq_sqrt U.le)]
lemma qShapeB_jet {u:ℝ}(U:0<u):HasDerivAt qShapeB (qShapeBD u) u:=by
  have H:=Real.sqrt_pos.mpr U
  apply ((hasDerivAt_id u).fun_div ((Real.hasDerivAt_sqrt U.ne').const_add 1) (by positivity)).congr_deriv
  unfold qShapeBD;dsimp;field_simp[H.ne',show 1+sqrt u≠0 by positivity];nlinarith [Real.sq_sqrt U.le]
lemma qMass_independent {u:ℝ}(U:0<u):qP u*deriv qStatic u*qStatic u=(1-u)*qRed u^2*qLogSlope u:=by
  unfold qLogSlope;have N: qStatic u≠0:=(qStatic_pos U).ne'
  apply (mul_right_cancel₀ N);field_simp[N]
  have A:=qP_mass U;linear_combination deriv qStatic u*A
lemma qBase_power {u:ℝ}(U:0<u):qShapeB u*u^(-(5/2):ℝ)*qStatic u^2=qRed u^2/(1+sqrt u):=by
  unfold qShapeB qStatic;rw[mul_pow,←Real.rpow_mul_natCast U.le]
  have A:u^(-(5/2):ℝ)*u^((3/4:ℝ)*(2:ℕ))=u⁻¹:=by rw[←Real.rpow_add U,show (-(5/2):ℝ)+(3/4)*(2:ℕ)= -1 by norm_num,Real.rpow_neg U.le,Real.rpow_one]
  calc _=(u*(u^(-(5/2):ℝ)*u^((3/4:ℝ)*(2:ℕ))))*qRed u^2/(1+sqrt u):=by ring
       _=_:=by rw[A,mul_inv_cancel₀ U.ne',one_mul]
lemma qShapeLoad_from_KG {u:ℝ}(U:u∈Ioo (0:ℝ) 1):qStatic u*deriv qBDerivFlux u=qRed u^2*qShapeBracket u:=by
  have E:qBDerivFlux=ᶠ[𝓝 u] fun x=>qShapeB x*(qP x*deriv qStatic x):=by
    filter_upwards[Ioi_mem_nhds U.1] with x X;rw[qBDerivFlux,←qShapeB_flux X];ring
  rw[E.deriv_eq,((qShapeB_jet U.1).fun_mul (qPdiv_static U)).deriv,qShapeBracket]
  rw[show 9/(16*(1+sqrt u))=(9/16:ℝ)/(1+sqrt u) by rw[div_div] ];linear_combination (qShapeBD u)*(qMass_independent U.1)-(9/16:ℝ)*(qBase_power U.1)
lemma qQuarterRedSq:Tendsto (fun u:ℝ=>u^(1/2:ℝ)*qRed u^2) (𝓝[>]0) (𝓝 0):=by
  have X:Tendsto (fun u:ℝ=>u^(1/4:ℝ)) (𝓝[>]0) (𝓝 0):=by simpa using (Real.continuous_rpow_const (show (0:ℝ)≤1/4 by norm_num)).continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply (show Tendsto (fun u:ℝ=>u^(1/4:ℝ)*(u^(1/8:ℝ)*qRed u)^2) (𝓝[>]0) (𝓝 0) by simpa using X.mul (qScaled_zero.pow 2)).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;rw[mul_pow,←mul_assoc,←Real.rpow_mul_natCast (show 0≤u from le_of_lt U),←Real.rpow_add (show 0<u from U)];norm_num
lemma qSquare_zero:Tendsto (fun z:ℝ=>z^2) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;refine ⟨?_,?_⟩
  · simpa [Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  · filter_upwards[self_mem_nhdsWithin] with z Z;exact sq_pos_of_pos (show 0<z from Z)
lemma qShapeBracket_limit:Tendsto qShapeBracket (𝓝[>]0) (𝓝 (3/4-9/16:ℝ)):=by
  have D:Continuous qShapeBD:=((continuous_const.add Real.continuous_sqrt).div (continuous_const.mul ((continuous_const.add Real.continuous_sqrt).pow 2)) fun x=>by positivity)
  have X:Tendsto (fun u:ℝ=>1-u) (𝓝[>]0) (𝓝 1):=by simpa using tendsto_const_nhds.sub (show Tendsto (fun u:ℝ=>u) (𝓝[>]0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have B:Continuous (fun u:ℝ=>9/(16*(1+sqrt u))):=continuous_const.div (continuous_const.mul (continuous_const.add Real.continuous_sqrt)) (fun x=>show 16*(1+sqrt x)≠0 by positivity)
  convert ((X.mul ((D.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds)).mul qSlope_limit).sub ((B.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds) using 1 <;> first | rfl | norm_num[qShapeBD,qShapeBracket]
lemma qSquareLoad_cont:ContinuousOn qSquareLoad (Icc 0 1):=by
  intro z Z;rcases Z.1.eq_or_lt with E|P
  · subst z
    have A:Tendsto (fun z:ℝ=>z*qRed (z^2)^2) (𝓝[>]0) (𝓝 0):=by
      apply (qQuarterRedSq.comp qSquare_zero).congr';filter_upwards[self_mem_nhdsWithin] with z Z
      change (z^2)^(1/2:ℝ)*_=_;rw[←Real.sqrt_eq_rpow,Real.sqrt_sq (show 0≤z from le_of_lt Z)]
    have C:ContinuousWithinAt qSquareLoad (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qSquareLoad 0=0 by simp[qSquareLoad] ]
      convert ((A.const_mul (-4:ℝ)).mul (qShapeBracket_limit.comp qSquare_zero)) using 1
      · ext z;unfold qSquareLoad;dsimp;ring
      · simp
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono Icc_subset_Ici_self
  · have H:=sq_pos_of_pos P;have W:ContinuousAt qShapeBracket (z^2):=by
      have Q:=qSlope_cont_pos H
      have K: Continuous qShapeBD:=(continuous_const.add Real.continuous_sqrt).div (continuous_const.mul ((continuous_const.add Real.continuous_sqrt).pow 2)) fun x=>by positivity
      exact (((continuousAt_const.sub continuousAt_id).mul K.continuousAt).mul Q).sub (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add Real.continuous_sqrt.continuousAt)) (show 16*(1+sqrt (z^2))≠0 by positivity))
    have Z2:ContinuousAt (fun x:ℝ=>x^2) z:=by fun_prop
    have J:ContinuousAt (fun x:ℝ=>qRed (x^2)) z:=(qRed_cont H).comp (f:=fun x:ℝ=>x^2) Z2
    have K:ContinuousAt (fun x:ℝ=>qShapeBracket (x^2)) z:=W.comp (f:=fun x:ℝ=>x^2) Z2
    exact ((((continuousAt_const.mul continuousAt_id).mul (J.pow 2)).mul K):ContinuousAt qSquareLoad z).continuousWithinAt
#print axioms qShapeLoad_from_KG
#print axioms qSquareLoad_cont
end
end AdS4CFT3.Scalar.Thermal
