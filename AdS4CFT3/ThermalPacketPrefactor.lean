import AdS4CFT3.ThermalPacketEdge
import AdS4CFT3.ThermalPacketWatson
import AdS4CFT3.ThermalPacketBoundary

/-! A Gaussian endpoint law for one fixed genuine classical growing wave
packet. The spectral endpoint is not an L² mode: its hyperbolic density
vanishes quadratically, leaving t^{-3/2} in the squared spatial norm. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def packetPrefactor (s κ:ℝ):ℝ:=edgeMass s κ*Real.sqrt Real.pi/(8*(2*edgeD s (bandRate s κ 0))^(3/2:ℝ))
lemma edgeMass_pos {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):0<edgeMass s κ:=grow_radial_mass_pos S U 0 (edge_positive S U K)
lemma packetPrefactor_pos {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):0<packetPrefactor s κ:=by
  unfold packetPrefactor;apply div_pos (mul_pos (edgeMass_pos S U K) (Real.sqrt_pos.mpr Real.pi_pos))
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (by norm_num) (edgeD_pos S U (edge_positive S U K))) _)
lemma watsonCut_packet (s κ b t:ℝ):
    watsonCut (spectralAmp s κ) (fun k=>2*spectralGap s κ k) b t=Real.exp (-(2*bandRate s κ 0*t))*packSq s κ b t:=by
  unfold watsonCut packSq;rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo;intro k K
  dsimp only;let g:=bandRate s κ k;let g0:=bandRate s κ 0;let m:=radialMass (growField s k g)
  change k^2*(plWeight k/k^2*m)*Real.exp (-(2*((g0-g)/k^2))*k^2*t)=Real.exp (-(2*g0*t))*(plWeight k*m*Real.exp (2*g*t))
  have T:k≠0:=K.1.ne'
  rw[show -(2*((g0-g)/k^2))*k^2*t= -(2*g0*t)+2*g*t by field_simp[T] <;> ring,Real.exp_add];field_simp[T] <;> ring

theorem packet_prefactor_window {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃a b:ℝ,Win s κ a b ∧ Tendsto (fun t:ℝ=>t^(3/2:ℝ)*Real.exp (-(2*bandRate s κ 0*t))*packSq s κ b t)
      atTop (𝓝 (packetPrefactor s κ)):=by
  let g:=bandRate s κ 0;let D:=edgeD s g;let m:=edgeMass s κ;have G:0<g:=edge_positive S U K;have DP:0<D:=edgeD_pos S U G
  have AM:Measurable (spectralAmp s κ):= ((plWeight_cont.measurable.div (measurable_id.pow_const 2)).mul (growMass_meas s measurable_id (bandRate_meas S U κ)))
  have DM:Measurable (fun k=>2*spectralGap s κ k):=measurable_const.mul ((measurable_const.sub (bandRate_meas S U κ)).div (measurable_id.pow_const 2))
  have AA:=amplitude_germ S U K;have DD: Tendsto (fun k=>2*spectralGap s κ k) (𝓝[>]0) (𝓝 (2*D)):=(root_curvature S U K).const_mul 2
  let M:=|m/2|+1;have M0:0≤M:=by unfold M;positivity
  have E:∀ᶠ k:ℝ in 𝓝[>]0,|spectralAmp s κ k|≤M ∧ D≤2*spectralGap s κ k:=by
    filter_upwards [AA.abs.eventually_lt_const (show |edgeMass s κ/2|<M by unfold M m;linarith),
      DD.eventually_const_lt (show D<2*D by linarith)] with k X Y using ⟨X.le,Y.le⟩
  obtain ⟨v,V,H⟩:=(mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ)<1 from zero_lt_one)).mp E
  obtain ⟨q,Q⟩:=packet_window S U K (half_pos G) (half_lt_self G)
  let b:=min v q;have W:Win s κ (g/2) b:=window_shrink Q (lt_min V Q.2.1) (min_le_right _ _)
  have T:=watson_band AM DM W.2.1 DP (mul_pos (by norm_num : (0:ℝ)<2) DP) M0 (fun k P=>H ⟨P.1,P.2.trans_le (min_le_left _ _)⟩) AA DD
  have C:(edgeMass s κ/2)*gaussianEdge (2*D)=packetPrefactor s κ:=by
    unfold gaussianEdge packetPrefactor;rw[Real.rpow_neg (by positivity : 0≤2*D)];change _=m*Real.sqrt Real.pi/(8*(2*D)^(3/2:ℝ));ring
  rw[C] at T;refine ⟨g/2,b,W,T.congr (fun t=>?_ )⟩;rw[watsonCut_packet];ring

/-- One fixed classical Robin packet obeys a sharp late-time law with
strictly positive coefficient, beyond the leading logarithmic exponent:
‖Φ(t)‖²∼C t^{-3/2} e^{2γ₀t}. The only imported physical-space norm
interface is finite-band radial H² Parseval. -/
theorem sharp_packet_law {s κ:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃a b:ℝ,Win s κ a b ∧ 0<packetPrefactor s κ ∧ (∀t≥0,IntegrableOn (positionNormDensity s κ b t) (Ioo (0:ℝ) 1)) ∧
      (∀t u r:ℝ,u∈Ioo 0 1→spacetimeKG s (physicalPacket s κ b) t u r=0) ∧
      (∀t r:ℝ,Tendsto (fun u:ℝ=>(physicalPacket s κ b t u r/posPower (betaMinus s:ℂ) u-packetSource s κ b t r)/((u^s:ℝ):ℂ))
        (𝓝[>]0) (𝓝 ((κ:ℂ)*packetSource s κ b t r))) ∧
      Tendsto (fun t:ℝ=>t^(3/2:ℝ)*Real.exp (-(2*bandRate s κ 0*t))*positionNormSq s κ b t) atTop (𝓝 (packetPrefactor s κ)):=by
  obtain ⟨a,b,W,T⟩:=packet_prefactor_window S U K
  refine ⟨a,b,W,packetPrefactor_pos S U K,fun t X=>(physical_parseval P S U W X).1,fun t u r V=>physical_classical_KG S U W V t r,
    fun t r=>(physical_Robin_expansion S U W t r).2.2,T.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t X;rw[(physical_parseval P S U W X).2]
#print axioms sharp_packet_law
end
end AdS4CFT3.Scalar.Thermal
