import AdS4CFT3.ThermalQuotientFixedThermalCurve
import AdS4CFT3.ThermalQuotientCriticalTemperature
/-! Renormalized free energy at the same fixed temperature and coupling.
The reference is the actual bald horizon R_b(τ), not radius one. The
BF counterterm is read from the cutoff mass before taking a→0. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
theorem qFree_ren_mass (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)):
    qRenMass g γ (a^2*c) (qHairH a y.1) (qHairP a y.1)=a^4*qEvUV y.2:=by
  let h:=qHairH a y.1;let p:=qHairP a y.1;let t:=a^2*c;have H:=qHairH_reg a y.1
  have A:=full_exterior_mass_limit H g γ t
  have B:Tendsto (fun u=>qMassSubtracted g γ t h u) (𝓝[>]0) (𝓝 (qRenMass g γ t h p)):=by
    apply A.congr';filter_upwards[self_mem_nhdsWithin] with u U;rw[qMassSubtracted,counterterm_local _ (show 0<u from U)];ring
  have C:Continuous (fun u=>a^4*qMassTailP y.2 u):=continuous_const.mul ((continuous_const.sub continuous_id).mul (qEvaluate_cont _))
  have D:Tendsto (fun u=>a^4*qMassTailP y.2 u) (𝓝[>]0) (𝓝 (a^4*qEvUV y.2)):=by
    have E:qEvaluate y.2 0=qEvUV y.2:=qEvaluate_apply _ qUZero
    simpa only[qMassTailP,sub_zero,one_mul,E] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply tendsto_nhds_unique B (D.congr' ?_)
  filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U using (qFree_subtracted_mass g γ a c Y ⟨U.1,U.2.le⟩).symm
def qVacThermOffset (R τ:ℝ):ℝ:=let B:=qVacR τ;qVacMass R-qVacMass B-τ/4*(R^2-B^2)
lemma qVacTherm_factor (R τ:ℝ):qVacThermOffset R τ=(R-qVacR τ)^2*((R+2*qVacR τ)/2-τ/4):=by
  let B:=qVacR τ;have E:=qVacR_law τ;change 3*B-1/B=τ at E
  field_simp[show B≠0 from (qVacR_positive τ).ne'] at E
  change (R^3-R)/2-(B^3-B)/2-τ/4*(R^2-B^2)=(R-B)^2*((R+2*B)/2-τ/4)
  linear_combination ((R-B)/2)*E
def qFixedN (g γ s:ℝ):ℝ:=qEvUV (qFixedY g γ s).2
def qThermFree (g γ s:ℝ):ℝ:=let R:=qFixedR g γ s;let τ:=qFixedTau g γ s;qVacThermOffset R τ/γ+R^3*(s^2*qFixedN g γ s/γ+Real.log R*s/2)
def qThermReading (μ g γ a u:ℝ):ℝ:=let s:=a^2;let R:=qFixedR g γ s;let v:=qFixedField g γ a
  (qVacThermOffset R (qFixedTau g γ s)+R^3*(qAreaMass g γ (qShapeShift R) v u+γ*qLogCounter (Real.log (R/μ)) v u))/γ+R^3*qCritical μ*s/2
theorem fixed_free_energy_cutoff {μ γ:ℝ}(M:0<μ)(Y:0<γ)(g:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    Tendsto (qThermReading μ g γ a) (𝓝[>]0) (𝓝 (qThermFree g γ (a^2))):=by
  have SQ:Tendsto (fun a:ℝ=>a^2) (𝓝 0) (𝓝 0):=by simpa[Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards[SQ.eventually (fixed_boundary_integral g γ),SQ.eventually (fixed_boundary_shape g γ)] with a A C
  let s:=a^2;let R:=qFixedR g γ s;let y:=qFixedY g γ s;let c:=qFixedC g γ s;let t:=s*c;let V:=qVacThermOffset R (qFixedTau g γ s)
  have H:=minimal_scheme_mass_limit (qHairH_reg a y.1) g γ t (Real.log (R/μ))
  rw[qHairH_zero,show qRenMass g γ t (qHairH a y.1) (qHairP a y.1)=_ from qFree_ren_mass g γ a c A] at H
  have J:=(((H.const_mul (R^3)).const_add V).div_const γ).add_const (R^3*qCritical μ*s/2)
  convert J using 1
  · ext u;unfold qThermReading;dsimp only;rw[C];rfl
  · congr 1;change V/γ+R^3*(s^2*qEvUV y.2/γ+Real.log R*s/2)=_
    rw[Real.log_div (show R≠0 from (Real.exp_pos _).ne') M.ne'];unfold qCritical;dsimp only[s];field_simp[Y.ne'] <;> ring
lemma qFixedN_limit (g γ:ℝ):Tendsto (qFixedN g γ) (𝓝 0) (𝓝 (γ*(qFixBase g γ*qShapeOverlap+qBareFourth g γ/4))):=by
  obtain ⟨d,D⟩:=qFixedY_strict g γ
  have S:=qEvUV.continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp D.continuousAt.tendsto)
  change Tendsto (qFixedN g γ) _ (𝓝 (qEvUV (qFixedY g γ 0).2)) at S;rw[qFixedY_zero,qFree_read_mass] at S;exact S
def qFixedB (g γ s:ℝ):ℝ:=qVacR (qFixedTau g γ s)
lemma qFixedB_zero (g γ:ℝ):qFixedB g γ 0=1:=by rw[qFixedB,qFixedTau_zero,qVacR_two]
lemma qFixedB_jet (g γ:ℝ):HasDerivAt (qFixedB g γ) (-(qThermalSteep g γ)/4) 0:=by
  apply (qVacR_jet.comp_of_eq 0 (fixed_thermal_tangent g γ).hasDerivAt (qFixedTau_zero g γ).symm).congr_deriv;ring
lemma qHorizon_gap_jet (g γ:ℝ):HasDerivAt (fun s=>qFixedR g γ s-qFixedB g γ s) (-(qTemperatureCoeff γ)/4) 0:=by
  apply ((qFixedR_strict g γ).hasDerivAt.fun_sub (qFixedB_jet g γ)).congr_deriv;linear_combination (qThermal_steep_identity g γ)/4
lemma qHorizon_gap_ratio (g γ:ℝ):Tendsto (fun s:ℝ=>(qFixedR g γ s-qFixedB g γ s)/s) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)):=by
  simpa[smul_eq_mul,div_eq_mul_inv,qFixedB_zero,qFixedR_zero,mul_comm] using (qHorizon_gap_jet g γ).tendsto_slope_zero
#print axioms fixed_free_energy_cutoff
end
end AdS4CFT3.Scalar.Thermal
