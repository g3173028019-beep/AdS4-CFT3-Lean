import AdS4CFT3.ThermalPacketUVBounds
import AdS4CFT3.ThermalPacketSampler

/-! The rescaled physical bulk field, its actual depth derivative and
uniformly controlled weighted normal derivative carry the same inverse
H² spherical transform. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def beamWeight (t r:ℝ)(p:ModePoint):ℂ:=(plWeight p.1:ℂ)*(Real.exp (p.2*t):ℂ)*sphericalMode p.1 r
def uvProbe (s t r:ℝ)(n:ℕ)(z:ModePoint×ℝ):ℂ:=beamWeight t r z.1 * (match n with
  | 0=>uvMod s z.1.1 z.1.2 z.2 | 1=>uvModDu s z.1.1 z.1.2 z.2 | _+2=>uvModFlux s z.1.1 z.1.2 z.2)
def uvPacket (s κ b t r:ℝ)(u:ℝ):ℂ:=sampleInt s κ b (uvProbe s t r 0) u
def packetSource (s κ b t r:ℝ):ℂ:=∫k in Ioo (0:ℝ) b,beamWeight t r (label s κ k)*
  sourceDatum (packetA s k (bandRate s κ k)) (packetB s k (bandRate s κ k)) s
def packetResponse (s κ b t r:ℝ):ℂ:=∫k in Ioo (0:ℝ) b,beamWeight t r (label s κ k)*
  responseDatum (packetA s k (bandRate s κ k)) (packetB s k (bandRate s κ k)) s
lemma beamWeight_cont (t r:ℝ):Continuous (beamWeight t r):=by
  have A:=sphereJet_cont.1.comp ((show Continuous (fun p:ModePoint=>p.1) from continuous_fst).prodMk (continuous_const (y:=r)))
  unfold beamWeight;apply Continuous.mul _ A;apply Continuous.mul
  · exact Complex.continuous_ofReal.comp (plWeight_cont.comp continuous_fst)
  · fun_prop
lemma uvPacket_eq (s κ b t u r:ℝ):uvPacket s κ b t r u=physicalPacket s κ b t u r/posPower (betaMinus s:ℂ) u:=by
  unfold physicalPacket hSynthesis uvPacket sampleInt;rw[div_eq_mul_inv,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo;intro k _
  simp only[uvProbe,beamWeight,label,uvMod,packSpec,growField,thermalField,stripped,radialWeight,packetP,packetA,packetB]
  field_simp[posPower_ne (betaMinus s:ℂ) u] <;> ring

lemma uvProbe_box {s κ b l h:ℝ}(S:0<s)(U:s<1)(L:0<l)(H:h<1)(t r:ℝ)(n:ℕ):
    ContinuousOn (uvProbe s t r n) (sampleBox s κ b l h):=by
  let B:=sampleBox s κ b l h
  let k:=fun z:ModePoint×ℝ=>z.1.1;let g:=fun z:ModePoint×ℝ=>z.1.2;let u:=fun z:ModePoint×ℝ=>z.2
  have K:ContinuousOn k B:=(continuous_fst.comp continuous_fst).continuousOn
  have G:ContinuousOn g B:=(continuous_snd.comp continuous_fst).continuousOn
  have Z:ContinuousOn u B:=continuous_snd.continuousOn
  have G0(z:ModePoint×ℝ)(J:z∈B):0≤g z:=J.1.2.1
  have V(z:ModePoint×ℝ)(J:z∈B):u z∈Ioo 0 1:=⟨L.trans_le J.2.1,J.2.2.trans_lt H⟩
  have M:=packetMoment_cont S U L K G Z G0 (fun z J=>J.2.1)
  have P:ContinuousOn (fun z=>packetP (g z)) B:=by unfold packetP horizonExp imaginaryMode;fun_prop
  have C:ContinuousOn (fun z=>(u z:ℂ)) B:=Complex.continuous_ofReal.comp_continuousOn Z
  have T:=posPower_contOn P (continuousOn_const.sub Z) (fun z J=>sub_pos.mpr (V z J).2)
  have D:ContinuousOn (fun z=> (-packetP (g z))/(1-(u z:ℂ))) B:=P.neg.div (continuousOn_const.sub C) (fun z J=>by exact_mod_cast (sub_pos.mpr (V z J).2).ne')
  have F:ContinuousOn (fun z=>uvMod s (k z) (g z) (u z)) B:=T.mul (M 0)
  have J:ContinuousOn (fun z=>uvModDu s (k z) (g z) (u z)) B:=T.mul ((D.mul (M 0)).sub ((pA_cont s K G).mul (M 1)))
  have Y:ContinuousOn (fun z=>uvScale s (u z)) B:=Complex.continuous_ofReal.comp_continuousOn ((Real.continuous_rpow_const (by linarith : 0≤1-s)).comp_continuousOn Z)
  have BW:ContinuousOn (fun z:ModePoint×ℝ=>beamWeight t r z.1) B:=((beamWeight_cont t r).comp continuous_fst).continuousOn
  rcases n with _|n;exact BW.mul F;rcases n with _|n;exact BW.mul J;exact BW.mul (Y.mul J)
set_option maxHeartbeats 900000 in
lemma uvProbe_deriv {s κ b u:ℝ}(S:0<s)(U:s<1)(t r:ℝ)(V:u∈Ioo 0 1):
    HasDerivAt (uvPacket s κ b t r) (sampleInt s κ b (uvProbe s t r 1) u) u:=by
  let l:=u/2;let h:=(1+u)/2;have L:0<l:=half_pos V.1;have H:h<1:=by unfold h;linarith [V.2]
  unfold uvPacket
  apply sample_deriv (F:=uvProbe s t r 0) (D:=uvProbe s t r 1) S U (show u∈Ioo l h from ⟨half_lt_self V.1,by unfold h;linarith [V.2]⟩) (uvProbe_box S U L H t r 0) (uvProbe_box S U L H t r 1)
  intro k _ v X
  change HasDerivAt (fun z=>beamWeight t r (label s κ k)*uvMod s k (bandRate s κ k) z) (beamWeight t r (label s κ k)*uvModDu s k (bandRate s κ k) v) v
  exact (uvMod_deriv S U k (raw_nonneg s κ (max k 0)) (u:=v) ⟨L.trans_le X.1,X.2.trans_lt H⟩).const_mul _
lemma uvProbe_scale {s κ b u:ℝ}(S:0<s)(U:s<1)(t r:ℝ)(V:u∈Ioo 0 1):
    uvScale s u*deriv (uvPacket s κ b t r) u=sampleInt s κ b (uvProbe s t r 2) u:=by
  rw[(uvProbe_deriv S U t r V).deriv];unfold sampleInt;rw[←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo
  intro k _;simp only[uvProbe,uvModFlux];ring
lemma uvProbe_meas {s κ b u:ℝ}(S:0<s)(U:s<1)(t r:ℝ)(V:u∈Ioo 0 1)(n:ℕ):
    AEStronglyMeasurable (fun k=>uvProbe s t r n (label s κ k,u)) (volume.restrict (Ioo (0:ℝ) b)):=by
  let l:=u/2;let h:=(1+u)/2;have L:0<l:=half_pos V.1;have H:h<1:=by unfold h;linarith [V.2]
  apply sample_meas S U (show u∈Icc l h from ⟨(half_lt_self V.1).le,by unfold h;linarith [V.2]⟩) (uvProbe_box S U L H t r n)
lemma uvProbe_dom {s κ b:ℝ}(S:0<s)(U:s<1)(t r:ℝ):∃C:ℝ,∀k∈Ioo (0:ℝ) b,∀u∈Ioo (0:ℝ) (1/2:ℝ),
    ‖uvProbe s t r 0 (label s κ k,u)‖≤C ∧ ‖uvProbe s t r 2 (label s κ k,u)‖≤C:=by
  let B:=modeBox s κ b
  let F:=fun p:ModePoint=>‖beamWeight t r p‖*(fieldCap s+uvMaj s p.1 p.2)
  have J:ContinuousOn (fun p:ModePoint=>uvMaj s p.1 p.2) B:=by
    have A:=pA_cont (V:=B) s continuous_fst.continuousOn continuous_snd.continuousOn
    have P:ContinuousOn (fun p:ModePoint=>packetP p.2) B:=by unfold packetP horizonExp imaginaryMode;fun_prop
    unfold uvMaj;fun_prop
  have Q:ContinuousOn F B:=(beamWeight_cont t r).norm.continuousOn.mul (continuousOn_const.add J)
  obtain ⟨C,E⟩:=(modeBox_comp s κ b).exists_bound_of_continuousOn Q
  refine ⟨C,?_⟩;intro k K u V;let g:=bandRate s κ k;have G:0≤g:=raw_nonneg s κ (max k 0)
  have M:0≤uvMaj s k g:=by unfold uvMaj;exact add_nonneg (mul_nonneg (by positivity) (fieldCap_nonneg s)) (mul_nonneg (norm_nonneg _) (fluxCap_nonneg s))
  have Z:=le_trans (le_abs_self (F (label s κ k))) (E _ (label_inside S U κ K))
  have V1:u∈Ioo 0 1:=⟨V.1,by linarith [V.2]⟩
  constructor
  · rw[uvProbe,norm_mul];exact (mul_le_mul_of_nonneg_left ((uvMod_amp_bound S U k G V1).trans (le_add_of_nonneg_right M)) (norm_nonneg _)).trans Z
  · rw[uvProbe,norm_mul];exact (mul_le_mul_of_nonneg_left ((uvMod_flux_bound S U k G V).trans (le_add_of_nonneg_left (fieldCap_nonneg s))) (norm_nonneg _)).trans Z

end
end AdS4CFT3.Scalar.Thermal
