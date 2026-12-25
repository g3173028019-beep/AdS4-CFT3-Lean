import AdS4CFT3.ThermalQuotientEnergyContinuity
import AdS4CFT3.ThermalQuotientMassShapeIdentity

/-! Exact amplitude factorization of the BF-subtracted mass on the
isothermal branch. Dominated convergence is across the entire exterior,
with two integrable but potentially unbounded endpoint weights. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qEnX (g γ s u:ℝ):ℝ:=Real.exp (-s*qCanL g γ s u)
def qEnK (g γ:ℝ)(p:ℝ×ℝ)(u:ℝ):ℝ:=qEnX g γ p.1 u*(p.1*(1-u)*qEnergyP g γ u^2/2)
def qEnS (g γ:ℝ)(p:ℝ×ℝ)(u:ℝ):ℝ:=qEnX g γ p.1 u*(p.2*(1+p.1*qEnergyA g γ u)^2)
def qEnQ (g γ:ℝ)(p:ℝ×ℝ)(u:ℝ):ℝ:=qEnX g γ p.1 u*(g/4*(1+p.1*qEnergyH g γ u)^4)
def qEnG (g γ:ℝ)(p:ℝ×ℝ)(u:ℝ):ℝ:=qEnX g γ p.1 u*(γ*(1+p.1*qEnergyA g γ u)^2*(1+p.1*qEnergyH g γ u)^2)
def qEnergyJ (w:ℝ→ℝ)(F:(ℝ×ℝ)→ℝ→ℝ)(p:ℝ×ℝ):ℝ:=∫u in (0:ℝ)..1,w u*F p u
def qEnergyN (g γ:ℝ)(p:ℝ×ℝ):ℝ:=qEnergyJ (qGreenSlope qUnit) (qEnK g γ) p+qEnergyJ qShapeDensity (qEnS g γ) p+
  qEnergyJ qQuarticDensity (qEnQ g γ) p+qEnergyJ qGravityMassDensity (qEnG g γ) p
def QJoint (F:(ℝ×ℝ)→ℝ→ℝ):Prop:=Continuous (fun y:(ℝ×ℝ)×ℝ=>F y.1 (qClamp y.2))
lemma qEn_cont (g γ:ℝ):QJoint (qEnK g γ) ∧ QJoint (qEnS g γ) ∧ QJoint (qEnQ g γ) ∧ QJoint (qEnG g γ):=by
  let X:=fun y:(ℝ×ℝ)×ℝ=>qClamp y.2
  have M:Continuous X:=(show Continuous qClamp by unfold qClamp;fun_prop).comp continuous_snd
  have K:= (qEnergyP_cont g γ).comp_continuous M (fun y=>qClamp_mem y.2)
  have A:= (qEnergyA_cont g γ).comp_continuous M (fun y=>qClamp_mem y.2)
  have H:= (qEnergyH_cont g γ).comp_continuous M (fun y=>qClamp_mem y.2)
  have S:Continuous (fun y:(ℝ×ℝ)×ℝ=>y.1.1):=continuous_fst.comp continuous_fst
  have T:Continuous (fun y:(ℝ×ℝ)×ℝ=>y.1.2):=continuous_snd.comp continuous_fst
  have E:Continuous (fun y:(ℝ×ℝ)×ℝ=>qEnX g γ y.1.1 (X y)):=Real.continuous_exp.comp (S.neg.mul (qCanL_joint g γ))
  have AG:Continuous (fun y:(ℝ×ℝ)×ℝ=>1+y.1.1*qEnergyA g γ (X y)):=continuous_const.add (S.mul A);have HG:Continuous (fun y:(ℝ×ℝ)×ℝ=>1+y.1.1*qEnergyH g γ (X y)):=continuous_const.add (S.mul H)
  exact ⟨E.mul (((S.mul (continuous_const.sub M)).mul (K.pow 2)).div_const _),E.mul (T.mul (AG.pow 2)),E.mul (continuous_const.mul (HG.pow 4)),E.mul ((continuous_const.mul (AG.pow 2)).mul (HG.pow 2))⟩
lemma qEnergyJ_int {w:ℝ→ℝ}{F:(ℝ×ℝ)→ℝ→ℝ}(I:IntervalIntegrable w volume 0 1)(C:QJoint F)(p:ℝ×ℝ):
    IntervalIntegrable (fun u=>w u*F p u) volume 0 1:=by
  apply I.mul_continuousOn;rw[uIcc_of_le zero_le_one]
  have H:Continuous (fun u:ℝ=>F p (qClamp u)):=C.comp (continuous_const.prodMk continuous_id)
  exact H.continuousOn.congr fun u U=>by change F p u=F p (qClamp u);rw[qClamp_eq U]
lemma qEnergyN_cont (g γ:ℝ):Continuous (qEnergyN g γ):=by
  obtain ⟨K,S,Q,G⟩:=qEn_cont g γ
  have J:=qContParamEnergy (qGreen_integrable (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)) K
  exact ((J.add (qContParamEnergy qShape_integrable S)).add (qContParamEnergy (qQuartic_cont.intervalIntegrable_of_Icc zero_le_one) Q)).add (qContParamEnergy (qGravityMass_cont.intervalIntegrable_of_Icc zero_le_one) G)
theorem canonical_mass_fourth_factor (g γ a c:ℝ):
    qRenMass g γ (a^2*c) (qCanRatio g γ a) (qCanScaledD g γ a)=γ*a^4*qEnergyN g γ (a^2,c):=by
  let p:ℝ×ℝ:=(a^2,c)
  have E(u:ℝ)(U:u∈Icc (0:ℝ) 1):qRemWeight g γ (a^2*c) (qCanRatio g γ a) (qCanScaledD g γ a) u=
      a^4*((qGreenSlope qUnit u*qEnK g γ p u+qShapeDensity u*qEnS g γ p u)+qQuarticDensity u*qEnQ g γ p u+qGravityMassDensity u*qEnG g γ p u):=by
    obtain ⟨H,P,A⟩:=qRatio_scale g γ a u
    rw[qRemWeight,qRemLocal,←qCanonical_as_ratio,qCanonical_lapse g γ a U,H,P,A]
    unfold qEnK qEnS qEnQ qEnG qEnX qGravityMassDensity p;dsimp only;rw[neg_mul];ring
  obtain ⟨K,S,Q,G⟩:=qEn_cont g γ
  have I:=qEnergyJ_int (qGreen_integrable (show ContinuousOn qUnit (Icc 0 1) from continuousOn_const)) K p
  have J:=qEnergyJ_int qShape_integrable S p;have L:=qEnergyJ_int (qQuartic_cont.intervalIntegrable_of_Icc zero_le_one) Q p;have B:=qEnergyJ_int (qGravityMass_cont.intervalIntegrable_of_Icc zero_le_one) G p
  unfold qRenMass qEnergyN qEnergyJ;rw[mul_assoc];congr 1
  calc _=∫u in (0:ℝ)..1,a^4*(qGreenSlope qUnit u*qEnK g γ p u+qShapeDensity u*qEnS g γ p u+qQuarticDensity u*qEnQ g γ p u+qGravityMassDensity u*qEnG g γ p u):=by
         apply intervalIntegral.integral_congr;intro u U;exact E u (by rwa[uIcc_of_le zero_le_one] at U)
       _=_:=by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((I.add J).add L) B,intervalIntegral.integral_add (I.add J) L,intervalIntegral.integral_add I J]
lemma qEnergyN_zero (g γ c:ℝ):qEnergyN g γ (0,c)=c*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap:=by
  unfold qEnergyN qEnergyJ qEnK qEnS qEnQ qEnG qEnX
  simp only[zero_mul,neg_zero,exp_zero,one_mul,add_zero,one_pow,mul_one,zero_div,mul_zero,intervalIntegral.integral_zero,zero_add,intervalIntegral.integral_mul_const]
  rw[gravity_mass_quartic];change _*c+_*(g/4)+_=_
  rw[show (∫u in (0:ℝ)..1,qQuarticDensity u)=qQuarticOverlap by rw[intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];rfl];unfold qShapeOverlap;ring
#print axioms canonical_mass_fourth_factor
#print axioms qEnergyN_zero
end
end AdS4CFT3.Scalar.Thermal
