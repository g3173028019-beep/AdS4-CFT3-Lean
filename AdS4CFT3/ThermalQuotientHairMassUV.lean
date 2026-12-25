import AdS4CFT3.ThermalQuotientHairRobin
/-! The exact local branch mass, including its full finite part in the
BF counterterm scheme, is read from the endpoint n(0). -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem exact_hair_ren_mass (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)):
    qRenMass g γ (a^2*qCSection g γ (a^2,y)) (qHairH a y.1) (qHairP a y.1)=a^4*qEvUV y.2:=by
  let h:=qHairH a y.1;let p:=qHairP a y.1;let t:=a^2*qCSection g γ (a^2,y);have H:=qHairH_reg a y.1
  have A:=full_exterior_mass_limit H g γ t
  have B:Tendsto (fun u=>qMassSubtracted g γ t h u) (𝓝[>]0) (𝓝 (qRenMass g γ t h p)):=by
    apply A.congr';filter_upwards[self_mem_nhdsWithin] with u U;rw[qMassSubtracted,counterterm_local _ (show 0<u from U)];ring
  have C:Continuous (fun u=>a^4*qMassTailP y.2 u):=continuous_const.mul ((continuous_const.sub continuous_id).mul (qEvaluate_cont _))
  have D:Tendsto (fun u=>a^4*qMassTailP y.2 u) (𝓝[>]0) (𝓝 (a^4*qEvUV y.2)):=by
    have E:qEvaluate y.2 0=qEvUV y.2:=qEvaluate_apply _ qUZero
    simpa only[qMassTailP,sub_zero,one_mul,E] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply tendsto_nhds_unique B (D.congr' ?_)
  filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U using (exact_hair_subtracted_mass g γ a Y ⟨U.1,U.2.le⟩).symm
def qHairFree (μ κ g γ a:ℝ):ℝ:=
  let R:=qHairR g γ a
  qVacOffset R/γ+R^3*(a^4*qHairNS g γ (a^2)/γ+(κ-qCritical μ+Real.log R)*a^2/2)
def qHairReading (μ κ g γ a u:ℝ):ℝ:=
  let R:=qHairR g γ a;let v:=qHairSolution g γ a
  (qVacOffset R+R^3*(qAreaMass g γ (qShapeShift R) v u+γ*qLogCounter (Real.log (R/μ)) v u))/γ+R^3*κ*a^2/2
theorem exact_hair_free_cutoff {μ γ:ℝ}(M:0<μ)(Y:0<γ)(g:ℝ):∀ᶠ a:ℝ in 𝓝 0,∀κ:ℝ,
    Tendsto (qHairReading μ κ g γ a) (𝓝[>]0) (𝓝 (qHairFree μ κ g γ a)):=by
  filter_upwards[qHair_eventual g γ,hair_cone_exact g γ] with a A C κ
  let R:=qHairR g γ a;let y:=qHairState g γ (a^2);let t:=qHairT g γ a
  have H:=minimal_scheme_mass_limit (qHairH_reg a y.1) g γ t (Real.log (R/μ))
  rw[qHairH_zero,show qRenMass g γ t (qHairH a y.1) (qHairP a y.1)=_ from exact_hair_ren_mass g γ a A] at H
  have J:=(((H.const_mul (R^3)).const_add (qVacOffset R)).div_const γ).add_const (R^3*κ*a^2/2)
  convert J using 1
  · ext u;unfold qHairReading;dsimp only;rw[C.2.1];rfl
  · congr 1;change qVacOffset R/γ+R^3*(a^4*qEvUV y.2/γ+(κ-qCritical μ+Real.log R)*a^2/2)=_
    rw[Real.log_div C.1.ne' M.ne'];unfold qCritical;field_simp[Y.ne'] <;> ring
lemma qHairR_limit (g γ:ℝ):Tendsto (qHairR g γ) (𝓝 0) (𝓝 1):=by
  let w:=qBaseD g γ;have V:=qSection_smooth g γ (qBaseY g γ)
  have E:ContinuousAt (fun p:QSD=>Real.exp (p.1*qLSection γ p)) w:=Real.continuous_exp.continuousAt.comp (continuousAt_fst.mul V.1.continuousAt)
  have C:ContinuousAt (fun p:QSD=>qHInv p.1 (qLSection γ p) (qVSection g γ p)) w:=(Real.continuous_sqrt.continuousAt.comp (((E.pow 2).add continuousAt_const).sub ((continuousAt_const.mul continuousAt_fst).mul V.2.1.continuousAt))).sub E
  have D:Tendsto (fun a=>qHInv (a^2) (qLSection γ (qHairParam g γ a)) (qVSection g γ (qHairParam g γ a))) (𝓝 0) (𝓝 1):=by
    have H:=C.tendsto.comp (qHairParam_limit g γ);change Tendsto _ _ (𝓝 (qHInv 0 _ _)) at H;rw[qHInv_zero] at H;exact H
  unfold qHairR;simpa only[one_div_one,Pi.div_def] using (tendsto_const_nhds (x:=(1:ℝ))).div D (by norm_num:(1:ℝ)≠0)
lemma qHairR_tangent (g γ:ℝ):Tendsto (fun a:ℝ=>(qHairR g γ a-1)/a^2) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)):=by
  have R:=(qHairR_limit g γ).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  obtain ⟨_,C⟩:=qHairCS_jet g γ;have L:=C.hasDerivAt.continuousAt.tendsto.comp qSquare_value;rw[qHairCS_zero] at L
  have K:=(L.mul (R.pow 2)).div (R.add_const 1) (by norm_num:(1:ℝ)+1≠0)
  apply (show Tendsto (fun a:ℝ=>qHairCS g γ (a^2)*qHairR g γ a^2/(qHairR g γ a+1)) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)) by convert K using 1 <;> first|rfl|ring_nf).congr'
  filter_upwards[(hair_cone_exact g γ).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a A X;have N:a≠0:=X;let r:=qHairR g γ a;have P:0<r:=A.1
  have E:1-1/r^2=a^2*qHairCS g γ (a^2):=A.2.1
  change qHairCS g γ (a^2)*r^2/(r+1)=(r-1)/a^2;field_simp[P.ne'] at E;field_simp[N,show r+1≠0 by positivity];linear_combination -E
lemma qHairLog_tangent (g γ:ℝ):Tendsto (fun a:ℝ=>Real.log (qHairR g γ a)/a^2) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)):=by
  have C:ContinuousAt (dslope Real.log 1) 1:=continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
  have D:=C.tendsto.comp ((qHairR_limit g γ).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
  rw[dslope_same,(Real.hasDerivAt_log one_ne_zero).deriv] at D
  apply (show Tendsto (fun a:ℝ=>((qHairR g γ a-1)/a^2)*dslope Real.log 1 (qHairR g γ a)) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)) by simpa[Function.comp_def] using (qHairR_tangent g γ).mul D).congr'
  filter_upwards with a;have E:=sub_smul_dslope Real.log 1 (qHairR g γ a);rw[smul_eq_mul,Real.log_one,sub_zero] at E;rw[←E];ring
#print axioms exact_hair_free_cutoff
end
end AdS4CFT3.Scalar.Thermal
