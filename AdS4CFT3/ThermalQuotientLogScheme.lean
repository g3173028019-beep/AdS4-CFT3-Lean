import AdS4CFT3.ThermalQuotientRenormalizedMass

/-! Conversion from the reference-mode subtraction to the standard BF
inverse-log counterterm. A refined logarithmic flux estimate follows from
the actual hypergeometric ODE and fixes the finite scheme conversion. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def qRedFluxError (u:ℝ):ℝ:=(1-u)*(u*deriv qRed u)+1/2
lemma qRedFluxError_jet {u:ℝ}(U:0<u):HasDerivAt qRedFluxError (3/16*qRed u) u:=by
  apply ((((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).fun_mul ((hasDerivAt_id u).fun_mul (qRed_diff2 U).hasDerivAt)).add_const (1/2:ℝ)).congr_deriv
  simp only[id_eq,one_mul,mul_one,Pi.sub_apply];linear_combination qReduced_gauss U
lemma qRedFluxError_limit:Tendsto qRedFluxError (𝓝[>]0) (𝓝 0):=by
  have W:Tendsto (fun u:ℝ=>1-u) (𝓝[>]0) (𝓝 1):=by simpa using tendsto_const_nhds.sub (show Tendsto (fun u:ℝ=>u) (𝓝[>]0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  convert (W.mul qRed_flux).add_const (1/2:ℝ) using 1 <;> first | rfl | norm_num
lemma qZeroPow {x:ℝ}(X:0<x):Tendsto (fun u:ℝ=>u^x) (𝓝[>]0) (𝓝 0):=by simpa [Real.zero_rpow X.ne'] using ((Real.continuous_rpow_const X.le).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
lemma qFlux_error_refined:Tendsto (fun u:ℝ=>(u*deriv qRed u+1/2)*qRed u) (𝓝[>]0) (𝓝 0):=by
  have A:Tendsto (fun u:ℝ=>qRedFluxError u/u^(1/8:ℝ)) (𝓝[>]0) (𝓝 0):=by
    apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun u=>3/16*qRed u) (g':=fun u:ℝ=>1/8*u^(1/8-1:ℝ)) _ _ _ qRedFluxError_limit (qZeroPow (by norm_num)) _
    · filter_upwards[self_mem_nhdsWithin] with u U;exact qRedFluxError_jet U
    · filter_upwards[self_mem_nhdsWithin] with u U;exact Real.hasDerivAt_rpow_const (Or.inl (show 0<u from U).ne')
    · filter_upwards[self_mem_nhdsWithin] with u U;positivity[Real.rpow_pos_of_pos (show 0<u from U) (1/8-1:ℝ)]
    · have T: Tendsto (fun u:ℝ=>(3/2)*(u^(3/4:ℝ)*(u^(1/8:ℝ)*qRed u))) (𝓝[>]0) (𝓝 0):=by simpa using ((qZeroPow (show (0:ℝ)<3/4 by norm_num)).mul qScaled_zero).const_mul (3/2:ℝ)
      apply T.congr';filter_upwards[self_mem_nhdsWithin] with u U;have P:0<u:=U
      have E:u^(3/4:ℝ)*u^(1/8:ℝ)*u^(1/8-1:ℝ)=1:=by rw[←Real.rpow_add P,←Real.rpow_add P];norm_num
      change (3/2)*(u^(3/4:ℝ)*(u^(1/8:ℝ)*qRed u))=(3/16*qRed u)/(1/8*u^(1/8-1:ℝ));apply (eq_div_iff (show 1/8*u^(1/8-1:ℝ)≠0 by positivity)).mpr
      linear_combination (3/16*qRed u)*E
  have B:Tendsto (fun u:ℝ=>u*qRed u) (𝓝[>]0) (𝓝 0):=by
    apply (show Tendsto (fun u:ℝ=>u^(7/8:ℝ)*(u^(1/8:ℝ)*qRed u)) (𝓝[>]0) (𝓝 0) by simpa using (qZeroPow (show (0:ℝ)<7/8 by norm_num)).mul qScaled_zero).congr'
    filter_upwards[self_mem_nhdsWithin] with u U;rw[←mul_assoc,←Real.rpow_add (show 0<u from U)];norm_num
  apply (show Tendsto (fun u:ℝ=>qRedFluxError u/u^(1/8:ℝ)*(u^(1/8:ℝ)*qRed u)+(u*qRed u)*(u*deriv qRed u)) (𝓝[>]0) (𝓝 0) by simpa using (A.mul qScaled_zero).add (B.mul qRed_flux)).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;change qRedFluxError u/u^(1/8:ℝ)*(u^(1/8:ℝ)*qRed u)+(u*qRed u)*(u*deriv qRed u)=_
  rw[←mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos (show 0<u from U) (1/8:ℝ)).ne'];unfold qRedFluxError;ring

def qLogCounter (ℓ:ℝ)(v:ℝ→ℝ)(u:ℝ):ℝ:=(3/4-1/(2*(qLarge u+ℓ)))*(v u/u^(3/4:ℝ))^2
lemma qRed_over_offset (ℓ:ℝ):Tendsto (fun u:ℝ=>qRed u/(qLarge u+ℓ)) (𝓝[>]0) (𝓝 1):=by
  have E:Tendsto (fun u:ℝ=>1+ℓ*qRef u) (𝓝[>]0) (𝓝 1):=by simpa using (qRef_zero.const_mul ℓ).const_add 1
  apply (show Tendsto (fun u:ℝ=>(qRed u/qLarge u)/(1+ℓ*qRef u)) (𝓝[>]0) (𝓝 1) by simpa[Pi.div_def] using qRed_ratio.div E one_ne_zero).congr'
  filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;unfold qRef;rw[div_div,show qLarge u*(1+ℓ*(qLarge u)⁻¹)=qLarge u+ℓ by field_simp[(qLarge_pos U).ne']]
lemma finite_counterterm_conversion {h:ℝ→ℝ}(H:ContinuousOn h (Icc 0 1))(ℓ:ℝ):
    Tendsto (fun u=>qCounter h u-qLogCounter ℓ (qFromRatio h) u) (𝓝[>]0) (𝓝 ((3*Real.log 2-ℓ)/2*h 0^2)):=by
  have H0:=H 0 (left_mem_Icc.mpr zero_le_one);rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at H0
  have A:Tendsto (fun u:ℝ=>-u*qRed u^2*qLogSlope u) (𝓝[>]0) (𝓝 0):=by
    have S:Tendsto (fun u:ℝ=>sqrt u) (𝓝[>]0) (𝓝 0):=by simpa using Real.continuous_sqrt.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    apply (show Tendsto (fun u:ℝ=> -(sqrt u*(u^(1/2:ℝ)*qRed u^2))*qLogSlope u) (𝓝[>]0) (𝓝 0) by simpa using (S.mul qQuarterRedSq).neg.mul qSlope_limit).congr'
    filter_upwards[self_mem_nhdsWithin] with u U;rw[←Real.sqrt_eq_rpow];linear_combination (qRed u^2*qLogSlope u)*(Real.sq_sqrt (show 0≤u from le_of_lt U)).symm
  have B:Tendsto (fun u=>qRed u-qLarge u-ℓ) (𝓝[>]0) (𝓝 (3*Real.log 2-ℓ)):=by simpa [qLarge,neg_div,sub_neg_eq_add] using qRed_trace.sub_const ℓ
  have T:=((A.add qFlux_error_refined).add (((qRed_over_offset ℓ).mul B).div_const 2)).mul ((H0.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).pow 2)
  apply (show Tendsto (fun u:ℝ=>(-u*qRed u^2*qLogSlope u+(u*deriv qRed u+1/2)*qRed u+qRed u/(qLarge u+ℓ)*(qRed u-qLarge u-ℓ)/2)*h u^2) (𝓝[>]0) (𝓝 ((3*Real.log 2-ℓ)/2*h 0^2)) by simpa using T).congr'
  filter_upwards[self_mem_nhdsWithin,qLarge_top.eventually (eventually_ge_atTop (1-ℓ))] with u U K
  have P:0<u:=U;have N:qLarge u+ℓ≠0:=by linarith
  rw[qCounter,qMass_independent P,qLogCounter,qFromRatio,qStatic,qSlope_formula P];field_simp[N,(qRed_positive P).ne',(Real.rpow_pos_of_pos P (3/4:ℝ)).ne'] <;> ring
theorem minimal_scheme_mass_limit {h p:ℝ→ℝ}(H:QSourceRatio h p)(g γ t ℓ:ℝ):
    Tendsto (fun u=>qAreaMass g γ t (qFromRatio h) u+γ*qLogCounter ℓ (qFromRatio h) u)
      (𝓝[>]0) (𝓝 (qRenMass g γ t h p-γ*((3*Real.log 2-ℓ)/2*h 0^2))):=by
  apply ((full_exterior_mass_limit H g γ t).sub ((finite_counterterm_conversion H.hcont ℓ).const_mul γ)).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;rw[counterterm_local h (show 0<u from U)];ring
#print axioms qFlux_error_refined
#print axioms finite_counterterm_conversion
#print axioms minimal_scheme_mass_limit
end
end AdS4CFT3.Scalar.Thermal
