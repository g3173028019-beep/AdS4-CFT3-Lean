import AdS4CFT3.ThermalQuotientShapeLoad

/-! The radius-perturbation load is measured from the bulk differential
equation. Integration by parts includes both actual endpoints: neither a
horizon nor a logarithmic UV surface term has been silently dropped. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qShapeSurface (u:ℝ):ℝ:=qShapeB u*(1-u)*qRed u^2*qLogSlope u
lemma qShapeSurface_flux {u:ℝ}(U:0<u):qShapeSurface u=qStatic u*qBDerivFlux u:=by
  unfold qShapeSurface qBDerivFlux;rw[←qShapeB_flux U];linear_combination -(qShapeB u)*(qMass_independent U)
lemma qShapeSurface_cont:ContinuousOn qShapeSurface (Icc 0 1):=by
  intro u U;rcases U.1.eq_or_lt with E|P
  · subst u
    have V:Tendsto (fun u:ℝ=>sqrt u) (𝓝[>]0) (𝓝 0):=by simpa using Real.continuous_sqrt.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have W:Tendsto (fun u:ℝ=>1-u) (𝓝[>]0) (𝓝 1):=by simpa using tendsto_const_nhds.sub (show Tendsto (fun u:ℝ=>u) (𝓝[>]0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    have J:=((qQuarterRedSq.mul V).div ((tendsto_const_nhds (x:=(1:ℝ))).add V) (by norm_num)).mul W |>.mul qSlope_limit
    have C:ContinuousWithinAt qShapeSurface (Ioi 0) 0:=by
      rw[ContinuousWithinAt,show qShapeSurface 0=0 by simp[qShapeSurface,qShapeB] ]
      apply (show Tendsto (fun u:ℝ=>u^(1/2:ℝ)*qRed u^2*sqrt u/(1+sqrt u)*(1-u)*qLogSlope u) (𝓝[>]0) (𝓝 0) by simpa using J).congr'
      filter_upwards[self_mem_nhdsWithin] with x X;unfold qShapeSurface qShapeB;rw[←Real.sqrt_eq_rpow];field_simp[show 1+sqrt x≠0 by positivity];linear_combination (qRed x^2*(1-x)*qLogSlope x)*(Real.sq_sqrt (show 0≤x from le_of_lt X))
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono Icc_subset_Ici_self
  · have B:ContinuousAt qShapeB u:=(qShapeB_jet P).continuousAt
    exact (((B.mul (continuousAt_const.sub continuousAt_id)).mul ((qRed_cont P).pow 2)).mul (qSlope_cont_pos P)).continuousWithinAt
def qShapePrim (u:ℝ):ℝ:= -2*qShapeSurface u+2*(∫x in (0:ℝ)..u,qShapeDensity x)
lemma qShapePrim_cont:ContinuousOn qShapePrim (Icc 0 1):=by
  have I:ContinuousOn (fun u=>∫x in (0:ℝ)..u,qShapeDensity x) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' qShape_integrable (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
  exact (continuousOn_const.mul qShapeSurface_cont).add (continuousOn_const.mul I)
lemma qShapePrim_jet {u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt qShapePrim (-2*qStatic u*deriv qBDerivFlux u) u:=by
  have W:DifferentiableAt ℝ qShapeWeight u:=(Real.hasDerivAt_sqrt U.1.ne').differentiableAt.sub differentiableAt_id
  have B:DifferentiableAt ℝ qBDerivFlux u:=W.mul (qStatic_diff2 U.1)
  have S:qShapeSurface=ᶠ[𝓝 u] fun x=>qStatic x*qBDerivFlux x:=by filter_upwards[Ioi_mem_nhds U.1] with x X using qShapeSurface_flux X
  have J:=((qStatic_diff U.1).hasDerivAt.fun_mul B.hasDerivAt).congr_of_eventuallyEq S
  have C:ContinuousOn qShapeDensity (Ioi 0):=fun x X=>( (Real.continuous_sqrt.continuousAt.sub continuousAt_id).mul ((qStatic_diff2 X).continuousAt.pow 2)).continuousWithinAt
  have I:HasDerivAt (fun v=>∫x in (0:ℝ)..v,qShapeDensity x) (qShapeDensity u) u:=by
    apply intervalIntegral.integral_hasDerivAt_right _ _ (C.continuousAt (Ioi_mem_nhds U.1))
    · apply qShape_integrable.mono_set;rw[uIcc_of_le U.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right U.2.le
    · exact ⟨Ioi 0,Ioi_mem_nhds U.1,C.aestronglyMeasurable measurableSet_Ioi⟩
  apply ((J.const_mul (-2)).add (I.const_mul 2)).congr_deriv;unfold qShapeDensity qBDerivFlux;ring
theorem transformed_shape_overlap:(∫z in Ioo (0:ℝ) 1,qSquareLoad z)=2*qShapeOverlap:=by
  have Z:ContinuousOn (fun z:ℝ=>qShapePrim (z^2)) (Icc 0 1):=qShapePrim_cont.comp (by fun_prop) fun z Z=>⟨sq_nonneg _,by nlinarith [mul_nonneg Z.1 (sub_nonneg.mpr Z.2)]⟩
  have D(z:ℝ)(V:z∈Ioo (0:ℝ) 1):HasDerivAt (fun x:ℝ=>qShapePrim (x^2)) (qSquareLoad z) z:=by
    have U:z^2∈Ioo (0:ℝ) 1:=⟨sq_pos_of_pos V.1,by nlinarith [mul_pos (sub_pos.mpr V.2) (show 0<1+z by linarith [V.1])]⟩
    apply ((qShapePrim_jet U).comp z ((hasDerivAt_id z).pow 2)).congr_deriv
    unfold qSquareLoad;simp only[id_eq,pow_one,mul_one];linear_combination (-4*z)*(qShapeLoad_from_KG U)
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one Z D (qSquareLoad_cont.intervalIntegrable_of_Icc zero_le_one)
  rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at F
  simpa[qShapePrim,qShapeSurface,qShapeB,qShapeOverlap] using F
#print axioms transformed_shape_overlap
end
end AdS4CFT3.Scalar.Thermal
