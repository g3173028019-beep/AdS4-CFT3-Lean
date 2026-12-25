import AdS4CFT3.ThermalQuotientExactWeights
import AdS4CFT3.ThermalQuotientThermalElimination

/-! Exact, not order-truncated, isothermal fixed-point equations in the
BF source ratio and UV-subtracted mass. s=a², z is the continuous
sqrt(u)-weighted KG source divided by a³, n the regular mass/(1-u)
after the zero-mode counterterm divided by a⁴. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

abbrev QSY:=QProfile×QProfile
abbrev QSD:=ℝ×QSY
def qHSection (w:QSD):QProfile:=1+w.1 • qIGOp (qPSolve w.2.1)
def qASection (w:QSD):QProfile:=qHSection w+w.1 • (qAP*qPSolve w.2.1)
def qHorizonP:QInterval:=⟨1,right_mem_Icc.mpr zero_le_one⟩
def qEvH:QProfile→L[ℝ]ℝ:=ContinuousMap.evalCLM ℝ qHorizonP
def qLSection (γ:ℝ)(w:QSD):ℝ:=2*γ*qEvH (qINOp (qASection w^2))
def qVSection (g γ:ℝ)(w:QSD):ℝ:=let f:=qStatic 1*qEvH (qHSection w);γ*(-(9/8)*f^2+g/4*w.1*f^4)
def qCSection (g γ:ℝ)(w:QSD):ℝ:=qShapeC w.1 (qLSection γ w) (qVSection g γ w)
def qMassX (γ:ℝ)(w:QSD):QProfile:=w.1 • (qXP*w.2.2)-(2*γ) • (qDP*qSP*(qHSection w)^2)
def qKSection (g γ:ℝ)(w:QSD):QProfile:=qCSection g γ w • qBP-(2:ℝ) • (w.1 • (qUP*qSqrtP*w.2.2)-γ • (qFP^2*qSP*(qHSection w)^2))
def qZStep (g γ:ℝ)(w:QSD):QProfile:=
  qSqrtP*((g/2) • (qDP*qHSection w^3)-(9/8:ℝ) • (qMassX γ w*qHSection w)+
    ((3-qUP)*qMassX γ w*qSP+(9*γ/4) • (qDP*qSP*qHSection w^2)-(γ*g/2*w.1) • (qDP*qFP^2*qSP*qHSection w^4))*qASection w)+
  qCSection g γ w • (qXP*(qB0P*qHSection w-(1-qUP)*qBDP*qSP*qASection w))-
  w.1 • (qKSection g γ w*w.2.1)
def qNStep (g γ:ℝ)(w:QSD):QProfile:=
  (γ*w.1/2) • qTGOp ((1-qUP)*qPSolve w.2.1^2)+(γ*qCSection g γ w) • qTSOp (qASection w^2)+
  (γ*g/4) • qTUOp (qDP*qHSection w^4)+(4*γ^2) • qTUOp ((1-qUP)*qDP*qSP^3*qASection w^2*qHSection w^2)-
  (2*γ*w.1) • qTNOp ((1-qUP)*qASection w^2*w.2.2)
def qCombinedStep (g γ:ℝ)(w:QSD):QSY:=(qZStep g γ w,qNStep g γ w)
def qImplicitData (g γ:ℝ)(w:QSD):QSY:=w.2-qCombinedStep g γ w
lemma qCombined_zero (g γ:ℝ)(y:QSY):qCombinedStep g γ (0,y)=qCombinedStep g γ (0,0):=by
  simp only[qCombinedStep,qZStep,qNStep,qKSection,qMassX,qCSection,qVSection,qLSection,qASection,qHSection,zero_smul,add_zero,mul_zero,zero_div,zero_mul]
lemma qCombined_smooth (g γ:ℝ)(y:QSY):ContDiffAt ℝ 1 (qCombinedStep g γ) (0,y):=by
  have S:ContDiffAt ℝ 1 (fun w:QSD=>w.1) (0,y):=contDiffAt_fst
  have Z:ContDiffAt ℝ 1 (fun w:QSD=>w.2.1) (0,y):=by fun_prop
  have N:ContDiffAt ℝ 1 (fun w:QSD=>w.2.2) (0,y):=by fun_prop
  have P:ContDiffAt ℝ 1 (fun w:QSD=>qPSolve w.2.1) (0,y):=by unfold qPSolve;fun_prop
  have H:ContDiffAt ℝ 1 qHSection (0,y):=contDiffAt_const.add (S.smul (qIGOp.contDiff.contDiffAt.comp _ P))
  have A:ContDiffAt ℝ 1 qASection (0,y):=H.add (S.smul (contDiffAt_const.mul P))
  have L:ContDiffAt ℝ 1 (qLSection γ) (0,y):=contDiffAt_const.mul (qEvH.contDiff.contDiffAt.comp _ (qINOp.contDiff.contDiffAt.comp _ (A.pow 2)))
  have E:ContDiffAt ℝ 1 (fun w=>qStatic 1*qEvH (qHSection w)) (0,y):=contDiffAt_const.mul (qEvH.contDiff.contDiffAt.comp _ H)
  have V:ContDiffAt ℝ 1 (qVSection g γ) (0,y):=contDiffAt_const.mul ((contDiffAt_const.mul (E.pow 2)).add ((contDiffAt_const.mul S).mul (E.pow 4)))
  have C:ContDiffAt ℝ 1 (qCSection g γ) (0,y):=qShapeC_smooth S L V rfl
  have M:ContDiffAt ℝ 1 (qMassX γ) (0,y):=by unfold qMassX;fun_prop (disch:=first|assumption)
  have K:ContDiffAt ℝ 1 (qKSection g γ) (0,y):=by unfold qKSection;fun_prop (disch:=first|assumption)
  have ZZ:ContDiffAt ℝ 1 (qZStep g γ) (0,y):=by unfold qZStep;fun_prop (disch:=first|assumption)
  have NN:ContDiffAt ℝ 1 (qNStep g γ) (0,y):=by unfold qNStep;fun_prop (disch:=first|assumption)
  exact ZZ.prodMk NN
#print axioms qCombined_smooth
end
end AdS4CFT3.Scalar.Thermal
