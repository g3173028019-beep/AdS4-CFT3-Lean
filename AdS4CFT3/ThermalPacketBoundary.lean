import AdS4CFT3.ThermalPacketSpacetime
import AdS4CFT3.ThermalPacketUVSynthesis
import AdS4CFT3.ThermalExpansion

/-! The physical-space thermal instability is a solution of the actual
mixed boundary-value problem, not merely a local bulk wave equation.
The source, renormalized normal flux and fast falloff are one-sided
limits of the same finite-norm evolving field. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

private lemma synthesise_UV {s κ b:ℝ}(S:0<s)(U:s<1)(t r:ℝ)(n:ℕ)(N:n=0∨n=2)
    (A:ℝ→ℂ)(H:∀k∈Ioo (0:ℝ) b,Tendsto (fun u:ℝ=>uvProbe s t r n (label s κ k,u)) (𝓝[>]0) (𝓝 (A k))):
    Tendsto (sampleInt s κ b (uvProbe s t r n)) (𝓝[>]0) (𝓝 (∫k in Ioo (0:ℝ) b,A k)):=by
  obtain ⟨C,E⟩:=uvProbe_dom (κ:=κ) (b:=b) S U t r
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with u V using uvProbe_meas S U t r V n
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with u V
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k K
    rcases N with rfl|rfl;exact (E k K u V).1;exact (E k K u V).2
  · exact integrableOn_const (C:=C) (by simp [Real.volume_Ioo])
  · exact ae_restrict_mem measurableSet_Ioo |>.mono H

lemma packet_UV_limits {s κ b:ℝ}(S:0<s)(U:s<1)(t r:ℝ):
    Tendsto (uvPacket s κ b t r) (𝓝[>]0) (𝓝 (packetSource s κ b t r)) ∧
    Tendsto (fun u=>uvScale s u*deriv (uvPacket s κ b t r) u) (𝓝[>]0) (𝓝 ((s:ℂ)*packetResponse s κ b t r)):=by
  have J(k:ℝ):=by
    let g:=bandRate s κ k;have G:0≤g:=raw_nonneg s κ (max k 0)
    have X:0<abscissa s g:=by unfold abscissa;linarith
    exact stripped_traces (packetP g) ((packet_parts s k g).1 ▸ X.le) ((packet_parts s k g).2 ▸ X) S U
  constructor
  · apply synthesise_UV S U t r 0 (Or.inl rfl)
    intro k _;exact (J k).1.const_mul (beamWeight t r (label s κ k))
  · let B:=fun k=>beamWeight t r (label s κ k)*((s:ℂ)*responseDatum (packetA s k (bandRate s κ k)) (packetB s k (bandRate s κ k)) s)
    have Q:=synthesise_UV (κ:=κ) (b:=b) S U t r 2 (Or.inr rfl) B (by
      intro k K;apply ((J k).2.const_mul (beamWeight t r (label s κ k))).congr'
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with u V
      change _=beamWeight t r (label s κ k)*(uvScale s u*uvModDu s k (bandRate s κ k) u)
      change beamWeight t r (label s κ k)*(uvScale s u*deriv (uvMod s k (bandRate s κ k)) u)=_
      rw[(uvMod_deriv (g:=bandRate s κ k) S U k (raw_nonneg s κ (max k 0)) V).deriv])
    have E:(∫k in Ioo 0 b,B k)=(s:ℂ)*packetResponse s κ b t r:=by
      unfold packetResponse;rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo;intro k _;unfold B;ring
    rw[E] at Q
    apply Q.congr';filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with u V using (uvProbe_scale S U t r V).symm
lemma synthesized_Robin {s κ a b:ℝ}(W:Win s κ a b)(t r:ℝ):packetResponse s κ b t r=(κ:ℂ)*packetSource s κ b t r:=by
  unfold packetResponse packetSource;rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo;intro k K
  have E:=sub_eq_zero.mp (W.2.2 k K).2
  change responseDatum (packetA s k (bandRate s κ k)) (packetB s k (bandRate s κ k)) s=κ*sourceDatum (packetA s k (bandRate s κ k)) (packetB s k (bandRate s κ k)) s at E
  dsimp only;rw[E];ring

/-- ψ=u^{-Δ₋/2}Φ has ψ=A+κA u^s+o(u^s); both coefficients are
actual limits of Φ in position space, with arbitrary t and H² radius. -/
theorem physical_Robin_expansion {s κ a b:ℝ}(S:0<s)(U:s<1)(W:Win s κ a b)(t r:ℝ):
    let ψ:=fun u:ℝ=>physicalPacket s κ b t u r/posPower (betaMinus s:ℂ) u
    let A:=packetSource s κ b t r
    Tendsto ψ (𝓝[>]0) (𝓝 A) ∧
    Tendsto (fun u:ℝ=>uvScale s u*deriv ψ u) (𝓝[>]0) (𝓝 ((s:ℂ)*(κ:ℂ)*A)) ∧
    Tendsto (fun u:ℝ=>(ψ u-A)/((u^s:ℝ):ℂ)) (𝓝[>]0) (𝓝 ((κ:ℂ)*A)):=by
  simp only[←uvPacket_eq];obtain ⟨A,B⟩:=packet_UV_limits (κ:=κ) (b:=b) S U t r;rw[synthesized_Robin W t r] at B
  exact ⟨A,by simpa only[mul_assoc] using B,conormal_expansion S (fun u V=>(uvProbe_deriv S U t r V).differentiableAt) A B⟩

/-- For subcritical coupling there is a genuine classical mixed-boundary
solution of strictly positive finite spatial norm, whose exact long-time
growth exponent is the rate of the generalized zero-momentum edge. -/
theorem growing_Robin_solution {s κ:ℝ}(P:H2RadialPlancherel)(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃b>0,(∀t u r:ℝ,u∈Ioo 0 1→spacetimeKG s (physicalPacket s κ b) t u r=0) ∧
      (∀t r:ℝ,let ψ:=fun u:ℝ=>physicalPacket s κ b t u r/posPower (betaMinus s:ℂ) u;
                 Tendsto ψ (𝓝[>]0) (𝓝 (packetSource s κ b t r)) ∧
                 Tendsto (fun u:ℝ=>(ψ u-packetSource s κ b t r)/((u^s:ℝ):ℂ)) (𝓝[>]0) (𝓝 ((κ:ℂ)*packetSource s κ b t r))) ∧
      (∀t≥0,IntegrableOn (positionNormDensity s κ b t) (Ioo (0:ℝ) 1)) ∧
      0<positionNormSq s κ b 0 ∧ Tendsto (fun t:ℝ=>Real.log (positionNormSq s κ b t)/t) atTop (𝓝 (2*bandRate s κ 0)):=by
  have G:=edge_positive S U K;obtain ⟨b,W⟩:=packet_window S U K (half_pos G) (half_lt_self G)
  refine ⟨b,W.2.1,fun t u r V=>physical_classical_KG S U W V t r,fun t r=>⟨(physical_Robin_expansion S U W t r).1,(physical_Robin_expansion S U W t r).2.2⟩,
    fun t T=>(physical_parseval P S U W T).1,?_,physical_sharp_exponent P S U K W⟩
  rw[(physical_parseval P S U W (le_refl 0)).2];exact packSq_pos S U W (le_refl 0)

#print axioms growing_Robin_solution
end
end AdS4CFT3.Scalar.Thermal
