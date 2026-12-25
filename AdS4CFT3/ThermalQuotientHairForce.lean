import AdS4CFT3.ThermalQuotientHairMass
import AdS4CFT3.ThermalQuotientHairDrift

/-! Identification of the regular fixed-point source with the unabridged
Einstein–KG forcing at finite amplitude; the square-root Jacobian and the
quartic-potential contribution to the metric drift are both retained. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qMS (γ:ℝ)(w:QSD)(e:QInterval):ℝ:=w.1*w.2.2 e-γ*qRed e^2*qLogSlope e*qHSection w e^2
lemma qMX_eval (γ:ℝ)(w:QSD)(e:QInterval)(U:0<(e:ℝ)):qMassX γ w e=qPosX e*qMS γ w e:=by
  change w.1*(qPosX e*w.2.2 e)-2*γ*(qQuarticDensity e*qSlopeExt e*qHSection w e^2)=_
  rw[qSlopeExt,if_neg U.ne',qQuartic_density_factor U];unfold qPosX qMS;ring
lemma qK_eval (g γ:ℝ)(w:QSD)(e:QInterval)(U:0<(e:ℝ)):
    qKSection g γ w e=qCSection g γ w*qShapeB e-2*(e:ℝ)*sqrt e*qMS γ w e:=by
  change qCSection g γ w*qShapeB e-2*(w.1*((e:ℝ)*sqrt e*w.2.2 e)-γ • (qStatic e^2*qSlopeExt e*qHSection w e^2))=_
  rw[qSlopeExt,if_neg U.ne',(qRadialFactors U).2.2];unfold qMS;change _-2*(_-γ*_)=_;ring
lemma qHair_Kmetric (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let t:=a^2*qCSection g γ w
    qAreaP t u-2*u*qAreaMass g γ t (qHairField a y.1) u=(1+a^2*qKSection g γ w e)*qP u:=by
  dsimp only;let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  rw[qAreaP,qHairMass_value g γ a Y ⟨U.1,U.2.le⟩,qK_eval g γ w e U.1,←qShapeB_flux U.1,(qRadialFactors U.1).1]
  unfold qMS;field_simp[(Real.sqrt_pos.mpr U.1).ne'] <;> ring

def qForceN (g γ s c u m H A:ℝ):ℝ:=
  (((3-u)*m-c*qP u*qShapeBD u)-γ*qRed u^2*(-(9/8)*H^2+g/4*s*qStatic u^2*H^4))*(qPosX u*qLogSlope u)*A+
  (c*qShapeB u-2*u*sqrt u*m)*(9/16)*(qRed u^2/u)*H+g/2*qQuarticDensity u*H^3
lemma qHair_forceN (g γ a:ℝ){y:QSY}(Y:y=qCombinedStep g γ (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let t:=a^2*qCSection g γ w;let v:=qHairField a y.1
    qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) (1+a^2*qKSection g γ w e) u=
    a^3*qForceN g γ (a^2) (qCSection g γ w) u (qMS γ w e) (qHSection w e) (qASection w e):=by
  let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let c:=qCSection g γ w;let F:=qStatic u;let b:=sqrt u
  let m:=qMS γ w e;let H:=qHSection w e;let A:=qASection w e;let t:=a^2*c;let v:=qHairField a y.1
  let θ:=u^(-(5/2):ℝ);let k:=1+a^2*qKSection g γ w e
  have K:k-1=a^2*(c*qShapeB u-2*u*b*m):=by dsimp only[k];rw[qK_eval g γ w e U.1];ring
  have M:qAreaMass g γ t v u=(1-u)*a^2*m:=qHairMass_value g γ a Y ⟨U.1,U.2.le⟩
  have D:(k-1)*deriv qP u-t*deriv qShapeWeight u+2*qAreaMass g γ t v u=a^2*((3-u)*m-c*qP u*qShapeBD u):=by
    rw[K,M];unfold t b;linear_combination (a^2*c)*(qHairBdrift U.1)-(2*a^2*m)*(qHairPscale U.1)
  have Fv:v u=a*F*H:=by change qStatic u*(a*qHExt (a^2) y.1 e)=_;rw[qHExt_evaluate _ y e];ring
  have Fd:F*deriv v u=a*(qPosX u*qLogSlope u)*A:=by
    change qStatic u*deriv (qFromRatio (qHairH a y.1)) u=_
    rw[(qFromRatio_jet (qHairH_reg a y.1) ⟨U.1,U.2.le⟩).deriv]
    change qStatic u*(deriv qStatic u*qDerivativeRatio _ _ e)=_;rw[qHairA_evaluate a y e];linear_combination a*A*(qHairFF U.1)
  have B:θ*F*v u=a*(qRed u^2/u)*H:=by rw[Fv];linear_combination a*H*(qHairSU U.1)
  have Q:θ*F*(v u)^3=2*a^3*qQuarticDensity u*H^3:=by rw[Fv];linear_combination (a^3*H^3)*(qHairQ U.1)
  have V:u*θ*qPotential g (v u)=a^2*qRed u^2*(-(9/8)*H^2+g/4*a^2*F^2*H^4):=by
    rw[Fv,qPotential,show -(9/8:ℝ)*(a*F*H)^2+g/4*(a*F*H)^4=a^2*F^2*(-(9/8)*H^2+g/4*a^2*F^2*H^4) by ring]
    have T:u*(θ*F^2)=qRed u^2:=by rw[show θ*F^2=_ from qHairSU U.1];field_simp[U.1.ne']
    linear_combination a^2*(-(9/8)*H^2+g/4*a^2*F^2*H^4)*T
  dsimp only;unfold qHairForce;change ((k-1)*deriv qP u-t*deriv qShapeWeight u+2*qAreaMass g γ t v u-γ*u*θ*qPotential g (v u))*F*deriv v u+(k-1)*(9/16)*θ*F*v u+g/4*θ*F*(v u)^3=_
  rw[D];change _=a^3*qForceN g γ (a^2) c u m H A
  calc _=(a^2*((3-u)*m-c*qP u*qShapeBD u)-γ*(u*θ*qPotential g (v u)))*(F*deriv v u)+(k-1)*(9/16)*(θ*F*v u)+g/4*(θ*F*(v u)^3):=by ring
       _=_:=by rw[V,Fd,K,B,Q];unfold qForceN;ring

lemma qZ_forceN (g γ:ℝ)(w:QSD)(e:QInterval)(U:0<(e:ℝ)):
    qZStep g γ w e+w.1*qKSection g γ w e*w.2.1 e=
    sqrt e*qForceN g γ w.1 (qCSection g γ w) e (qMS γ w e) (qHSection w e) (qASection w e):=by
  let u:ℝ:=e;let H:=qHSection w e;let A:=qASection w e;let c:=qCSection g γ w;let m:=qMS γ w e
  change sqrt u*(g/2*(qQuarticDensity u*H^3)-9/8*(qMassX γ w e*H)+
    ((3-u)*qMassX γ w e*qSlopeExt u+9*γ/4*(qQuarticDensity u*qSlopeExt u*H^2)-γ*g/2*w.1*(qQuarticDensity u*qStatic u^2*qSlopeExt u*H^4))*A)+
    c*(qPosX u*(9/(16*(1+sqrt u))*H-(1-u)*qShapeBD u*qSlopeExt u*A))-w.1*(qKSection g γ w e*w.2.1 e)+w.1*qKSection g γ w e*w.2.1 e=_
  rw[qMX_eval γ w e U];change _=sqrt u*qForceN g γ w.1 c u m H A
  unfold qForceN;change _=sqrt u*_
  rw[qSlopeExt,if_neg U.ne',qQuartic_density_factor U,(qRadialFactors U).1,qShapeB];unfold qPosX;dsimp only[u,m] at *;field_simp[U.ne',(Real.sqrt_pos.mpr U).ne',show 1+sqrt (e:ℝ)≠0 by positivity] <;> ring
#print axioms qHair_forceN
#print axioms qZ_forceN
end
end AdS4CFT3.Scalar.Thermal
