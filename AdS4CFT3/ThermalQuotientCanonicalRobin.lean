import AdS4CFT3.ThermalQuotientCanonicalRadius

/-! Fixed-temperature cubic UV dictionary, obtained from the actual
finite trace in physical radius r=R/√u. Distinguish this measured data
from the later verification of the scalar residual in its metric. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qCanThirdCoeff (g γ:ℝ):ℝ:= -(g*qQuarticOverlap+γ*qGravityOverlap)+qTemperatureCoeff γ*qShapeOverlap
def qCanRobin (μ g γ s:ℝ):ℝ:=3*Real.log 2+Real.log μ-Real.log (qCanR g γ s)+s*qCanThirdCoeff g γ

theorem canonical_temperature_exact (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    0<qCanR g γ (a^2) ∧ Tendsto (qConeReading g γ (qCanR g γ (a^2)) (qCanonicalField g γ a)) (𝓝[<](1:ℝ)) (𝓝 2):=by
  have Z:Tendsto (fun a:ℝ=>a^2) (𝓝 0) (𝓝 0):=by simpa[Pi.pow_def] using (continuous_id.pow 2).continuousAt (x:=(0:ℝ)) |>.tendsto
  filter_upwards[Z.eventually (qCanC_pos g γ)] with a A
  have C:0<3-2*γ*qPotential g (qCanonicalField g γ a 1):=by
    convert A using 1;unfold qCanC qCanV qPotential qCanonicalField qMix;ring
  have H:=exact_fixed_temperature_radius g γ 2 (qCanonicalField_seed g γ a) C;dsimp only at H;rw[qCanR_matches] at H;exact ⟨H.1,H.2.1⟩

theorem canonical_source_trace {μ:ℝ}(M:0<μ)(g γ a:ℝ)(R:0<qCanR g γ (a^2)):
    Tendsto (fun u:ℝ=>qCanonicalField g γ a u/u^(3/4:ℝ)+a*Real.log (μ*sqrt u/qCanR g γ (a^2))) (𝓝[>]0) (𝓝 (a*qCanRobin μ g γ (a^2))):=by
  have J:=((qRed_trace.add_const (Real.log μ-Real.log (qCanR g γ (a^2)))).const_mul a).add ((qCanonicalThird_trace g γ).const_mul (a^3))
  apply (show Tendsto (fun u:ℝ=>a*(qRed u+Real.log u/2+(Real.log μ-Real.log (qCanR g γ (a^2))))+a^3*(qCanonicalThird g γ u/u^(3/4:ℝ))) (𝓝[>]0) (𝓝 (a*qCanRobin μ g γ (a^2))) by convert J using 1 <;> first | rfl | (unfold qCanRobin qCanThirdCoeff;ring_nf)).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;have H:0<u:=U
  rw[Real.log_div (mul_pos M (Real.sqrt_pos.mpr H)).ne' R.ne',Real.log_mul M.ne' (Real.sqrt_pos.mpr H).ne',Real.log_sqrt H.le]
  unfold qCanonicalField qMix qStatic;field_simp[(Real.rpow_pos_of_pos H (3/4:ℝ)).ne'] <;> ring
theorem canonical_robin_jet (μ g γ:ℝ):HasDerivAt (qCanRobin μ g γ) (-(g*qQuarticOverlap+γ*qGravityOverlap)+γ/4*(1+4*qShapeOverlap)^2) 0:=by
  have R:=canonical_radius_jet g γ
  have L:=(Real.hasDerivAt_log (show qCanR g γ 0≠0 by rw[qCanR_zero];norm_num)).comp 0 R
  apply (((hasDerivAt_const (0:ℝ) (3*Real.log 2+Real.log μ)).sub L).add ((hasDerivAt_id (0:ℝ)).mul_const (qCanThirdCoeff g γ))).congr_deriv
  rw[qCanR_zero,qCanThirdCoeff,shape_temperature_reciprocity];norm_num;ring
theorem fixed_temperature_shift_positive {γ:ℝ}(G:0<γ):0<γ/4*(1+4*qShapeOverlap)^2:=by
  have N:0<qTemperatureCoeff γ:=lt_of_lt_of_le (show 0<3/4*γ*qStatic 1^2 by positivity[qStatic_pos zero_lt_one]) (fixed_area_temperature_bounds G).1
  rw[shape_temperature_reciprocity] at N;have P:=pos_of_mul_pos_right N G.le;positivity
#print axioms canonical_temperature_exact
#print axioms canonical_source_trace
#print axioms canonical_robin_jet
end
end AdS4CFT3.Scalar.Thermal
