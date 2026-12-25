import AdS4CFT3.ThermalPacketJets
import AdS4CFT3.ThermalPolarEquation

/-! Continuous separated jet families on compact momentum, rate and
interior depth sets; joint angular continuous jets of the true H² zonal mode.
No assumption of a smooth chosen growth-rate branch is needed. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000 in
lemma bulk_jet_cont {X:Type*}[TopologicalSpace X][FirstCountableTopology X]{V:Set X}{k g u:X→ℝ}{s h:ℝ}
    (S:0<s)(U:s<1)(P:0<h)(K:ContinuousOn k V)(G:ContinuousOn g V)(Z:ContinuousOn u V)(G0:∀x∈V,0≤g x)(L:∀x∈V,h≤u x)(R:∀x∈V,u x<1):
    ContinuousOn (fun t=>growField s (k t) (g t) (u t)) V ∧
    ContinuousOn (fun t=>fieldDu s (k t) (g t) (u t)) V ∧ ContinuousOn (fun t=>fieldDuu s (k t) (g t) (u t)) V:=by
  let p:=fun t=>packetP (g t);let c:=fun t=>(u t:ℂ)
  have J:ContinuousOn p V:=by unfold p packetP horizonExp imaginaryMode;fun_prop
  have C:ContinuousOn c V:=Complex.continuous_ofReal.comp_continuousOn Z
  have N0(t:X)(H:t∈V):c t≠0:=Complex.ofReal_ne_zero.mpr (P.trans_le (L _ H)).ne'
  have N1(t:X)(H:t∈V):1-c t≠0:=by unfold c;exact_mod_cast (sub_pos.mpr (R _ H)).ne'
  have T:ContinuousOn (fun t=>radialWeight (p t) (betaMinus s) (u t)) V:=
    (posPower_contOn J (continuousOn_const.sub Z) (fun t H=>sub_pos.mpr (R t H))).mul
    (posPower_contOn (p:=fun _=>(betaMinus s:ℂ)) continuousOn_const Z (fun t H=>P.trans_le (L t H)))
  have D:ContinuousOn (fun t=>packetDrift s (g t) (u t)) V:=(continuousOn_const.div C N0).sub (J.div (continuousOn_const.sub C) N1)
  have M:=packetMoment_cont S U P K G Z G0 L
  have A:=pA_cont s K G
  have F:ContinuousOn (fun t=>growField s (k t) (g t) (u t)) V:=T.mul (M 0)
  have F1:ContinuousOn (fun t=>fieldDu s (k t) (g t) (u t)) V:=T.mul ((A.neg.mul (M 1)).add (D.mul (M 0)))
  refine ⟨F,F1,?_⟩
  have Q:ContinuousOn (fun t=>kgPotential s (k t) (g t) (u t)) V:=by
    have A1:ContinuousOn (fun t=>(imaginaryMode (g t))^2) V:=by unfold imaginaryMode;fun_prop
    have A2:ContinuousOn (fun t=>(angularSpec (k t):ℂ)/4) V:=by unfold angularSpec;fun_prop
    exact ((A1.div (continuousOn_const.mul (continuousOn_const.sub C)) (fun t H=>mul_ne_zero (by norm_num) (N1 _ H))).sub A2).sub (continuousOn_const.div (continuousOn_const.mul C) (fun t H=>mul_ne_zero (by norm_num) (N0 _ H)))
  exact ((((continuousOn_const.add C).div_const (2:ℂ)).mul F1).sub (Q.mul F)).div (C.mul (continuousOn_const.sub C)) (fun t H=>mul_ne_zero (N0 t H) (N1 t H))

lemma joint_pWave {X:Type*}[TopologicalSpace X]{p:X→ℂ}{r θ:X→ℝ}(P:Continuous p)(R:Continuous r)(T:Continuous θ):
    Continuous (fun x=>pWave (p x) (r x) (θ x)):=by
  apply continuousOn_univ.mp;apply posPower_contOn P.continuousOn
  · unfold polarDen;fun_prop
  · exact fun x _=>polarDen_pos _ _
set_option maxHeartbeats 750000 in
lemma sphereJet_cont : Continuous (fun z:ℝ×ℝ=>sphericalMode z.1 z.2) ∧ Continuous (fun z:ℝ×ℝ=>sphericalT z.1 z.2) ∧ Continuous (fun z:ℝ×ℝ=>sphericalTT z.1 z.2):=by
  let d:=fun z:(ℝ×ℝ)×ℝ=> -(horoExp z.1.1)
  have D:Continuous d:=by unfold d horoExp;fun_prop
  have R:Continuous (fun z:(ℝ×ℝ)×ℝ=>z.1.2):=continuous_snd.comp continuous_fst
  have T:Continuous (fun z:(ℝ×ℝ)×ℝ=>z.2):=continuous_snd
  have V0:=joint_pWave D R T;have V1:=joint_pWave (D.sub continuous_const) R T (p:=fun z=>d z-1)
  have V2:=joint_pWave (D.sub continuous_const) R T (p:=fun z=>d z-2)
  have X:Continuous (fun z:(ℝ×ℝ)×ℝ=>(polarDenT z.1.2 z.2:ℂ)):=by unfold polarDenT;fun_prop
  have Y:Continuous (fun z:(ℝ×ℝ)×ℝ=>(polarDen z.1.2 z.2:ℂ)):=by unfold polarDen;fun_prop
  have C (F:((ℝ×ℝ)×ℝ)→ℂ)(H:Continuous F):Continuous (fun z=>angleMean (fun θ=>F (z,θ))):=by
    have E:Continuous (fun z=>∫θ in Icc (0:ℝ) Real.pi,F (z,θ)):=continuous_parametric_integral_of_continuous (f:=fun z θ=>F (z,θ)) H isCompact_Icc
    apply (E.const_mul _).congr;intro z;unfold angleMean;rw[setIntegral_congr_set Ioo_ae_eq_Icc]
  refine ⟨C (fun z=>pWave (d z) z.1.2 z.2) V0,C (fun z=>pT (d z) z.1.2 z.2) ((D.mul V1).mul X),?_⟩
  exact C (fun z=>pTT (d z) z.1.2 z.2) ((((D.mul (D.sub continuous_const)).mul V2).mul (X.pow 2)).add ((D.mul V1).mul Y))

end
end AdS4CFT3.Scalar.Thermal
