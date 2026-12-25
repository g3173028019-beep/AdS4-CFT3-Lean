import AdS4CFT3.ThermalQuotientFreeMass
/-! Free-horizon Einstein-constrained KG equation. The explicit shape
derivative of the Wronskian forcing accounts for the dependence of
both the metric drift and the scalar principal coefficient on radius. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
def qFreeK (g γ c:ℝ)(w:QSD):QProfile:=qKSection g γ w+(c-qCSection g γ w) • qBP
lemma qFreeK_eval (g γ c:ℝ)(w:QSD)(e:QInterval)(U:0<(e:ℝ)):
    qFreeK g γ c w e=c*qShapeB e-2*(e:ℝ)*sqrt e*qMS γ w e:=by
  change qKSection g γ w e+(c-qCSection g γ w)*qShapeB e=_;rw[qK_eval g γ w e U];ring
lemma qFree_Kmetric (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let t:=a^2*c
    qAreaP t u-2*u*qAreaMass g γ t (qHairField a y.1) u=(1+a^2*qFreeK g γ c w e)*qP u:=by
  dsimp only;let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
  rw[qAreaP,qFree_mass_value g γ a c Y ⟨U.1,U.2.le⟩,qFreeK_eval g γ c w e U.1,←qShapeB_flux U.1,(qRadialFactors U.1).1]
  unfold qMS;field_simp[(Real.sqrt_pos.mpr U.1).ne'] <;> ring

lemma qFree_forceN (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let t:=a^2*c;let v:=qHairField a y.1
    qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) (1+a^2*qFreeK g γ c w e) u=
    a^3*qForceN g γ (a^2) c u (qMS γ w e) (qHSection w e) (qASection w e):=by
  let w:QSD:=(a^2,y);let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let F:=qStatic u;let b:=sqrt u
  let m:=qMS γ w e;let H:=qHSection w e;let A:=qASection w e;let t:=a^2*c;let v:=qHairField a y.1
  let θ:=u^(-(5/2):ℝ);let k:=1+a^2*qFreeK g γ c w e
  have K:k-1=a^2*(c*qShapeB u-2*u*b*m):=by dsimp only[k];rw[qFreeK_eval g γ c w e U.1];ring
  have M:qAreaMass g γ t v u=(1-u)*a^2*m:=qFree_mass_value g γ a c Y ⟨U.1,U.2.le⟩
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

lemma qForce_shape (g γ s c b m H A:ℝ){u:ℝ}(U:0<u):
    sqrt u*(qForceN g γ s c u m H A-qForceN g γ s b u m H A)=
    (c-b)*qPosX u*(9/(16*(1+sqrt u))*H-(1-u)*qShapeBD u*qLogSlope u*A):=by
  unfold qForceN qPosX qShapeB;rw[(qRadialFactors U).1];field_simp[U.ne',(Real.sqrt_pos.mpr U).ne',show 1+sqrt u≠0 by positivity] <;> ring
lemma qFreeZ_forceN (g γ c:ℝ)(w:QSD)(e:QInterval)(U:0<(e:ℝ)):
    (qFreeStep g γ c w).1 e+w.1*qFreeK g γ c w e*w.2.1 e=
    sqrt e*qForceN g γ w.1 c e (qMS γ w e) (qHSection w e) (qASection w e):=by
  let b:=qCSection g γ w;let H:=qHSection w e;let A:=qASection w e;let m:=qMS γ w e
  have L:=qZ_forceN g γ w e U;have D:=qForce_shape g γ w.1 c b m H A U
  change qZStep g γ w e+w.1*qKSection g γ w e*w.2.1 e=sqrt e*qForceN g γ w.1 b e m H A at L
  change qZStep g γ w e+(c-b)*(qPosX e*(9/(16*(1+sqrt e))*H-(1-(e:ℝ))*qShapeBD e*qSlopeExt e*A)-w.1*(qShapeB e*w.2.1 e))+
    w.1*(qKSection g γ w e+(c-b)*qShapeB e)*w.2.1 e=sqrt e*qForceN g γ w.1 c e m H A
  rw[qSlopeExt,if_neg U.ne'];linear_combination L-D
theorem free_radius_KG (g γ a c:ℝ){y:QSY}(Y:y=qFreeStep g γ c (a^2,y)){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    let t:=a^2*c;let v:=qHairField a y.1
    qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=0:=by
  let w:QSD:=(a^2,y);let t:=a^2*c;let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩;let v:=qHairField a y.1;let k:=1+a^2*qFreeK g γ c w e
  let n:=qForceN g γ (a^2) c u (qMS γ w e) (qHSection w e) (qASection w e)
  have D:=exact_kg_drift g γ t k (qFromRatio_seed (qHairH_reg a y.1)) U (qHairField_diff2 a y.1 U) (qFree_Kmetric g γ a c Y U)
  have G:=qFree_forceN g γ a c Y U
  change qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) k u=a^3*n at G
  change qStatic u*qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=k*(qStatic u*qLinear v u)-qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) k u at D
  rw[show qStatic u*qLinear v u=_ from qHairLinear a y.1 U,G,qEvalP_at _ e.2] at D
  have Z:y.1=(qFreeStep g γ c w).1:=congrArg Prod.fst Y
  have B:=qFreeZ_forceN g γ c w e U.1
  change (qFreeStep g γ c w).1 e+(a^2)*qFreeK g γ c w e*y.1 e=sqrt u*n at B
  rw[←Z] at B;have T:k*y.1 e=sqrt u*n:=by unfold k;linear_combination B
  have S:qZW u=1/sqrt u:=by rw[qZW,Real.rpow_neg U.1.le,←Real.sqrt_eq_rpow,one_div]
  apply (mul_eq_zero.mp (show qStatic u*qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=0 from ?_)).resolve_left (qStatic_pos U.1).ne'
  rw[D,S];field_simp[(Real.sqrt_pos.mpr U.1).ne'];linear_combination (a^3)*T

#print axioms free_radius_KG
end
end AdS4CFT3.Scalar.Thermal
