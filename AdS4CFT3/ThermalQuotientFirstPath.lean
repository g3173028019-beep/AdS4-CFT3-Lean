import AdS4CFT3.ThermalQuotientFirstWarp
/-! The exact mass and scalar profiles satisfy the local mixed-calculus
hypotheses on every compact subinterval of the physical exterior. Their
parameter derivatives come from the Banach functions already constructed,
not a regularity axiom about the holographic branch. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
structure QHairPath (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY)(b:ℝ):Prop where
  radius:0<R b
  rd:DifferentiableAt ℝ R b
  ad:DifferentiableAt ℝ a b
  cd:DifferentiableAt ℝ c b
  yd:DifferentiableAt ℝ y b
  eqn:∀ᶠ s:ℝ in 𝓝 b,y s=qFreeStep g γ (c s) ((a s)^2,y s) ∧ qShapeShift (R s)=(a s)^2*c s
def qPVC (a:ℝ→ℝ)(y:ℝ→QSY)(s:ℝ):ℝ→ℝ:=qHairField (a s) (y s).1
def qPM0 (g γ:ℝ)(a c:ℝ→ℝ)(y:ℝ→QSY)(s:ℝ):ℝ→ℝ:=qAreaMass g γ ((a s)^2*c s) (qPVC a y s)
def qPMC (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY)(s u:ℝ):ℝ:=qVacMass (R s)+(R s)^3*qPM0 g γ a c y s u
def qVUC (a:ℝ→ℝ)(y:ℝ→QSY)(s u:ℝ):ℝ:=deriv (qPVC a y s) u
def qMUC (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY)(s u:ℝ):ℝ:=(R s)^3*(2*γ*u*(qVUC a y s u)^2*qPM0 g γ a c y s u-γ*((qP u+(a s)^2*c s*qShapeWeight u)*(qVUC a y s u)^2+(1/2)*u^(-(5/2):ℝ)*qPotential g (qPVC a y s u)))
lemma qPVC_jet (a:ℝ→ℝ)(y:ℝ→QSY)(s:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):HasDerivAt (qPVC a y s) (qVUC a y s u) u:=(qFromRatio_jet (qHairH_reg (a s) (y s).1) U).differentiableAt.hasDerivAt
lemma qPMC_jet (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY)(s:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):HasDerivAt (qPMC g γ R a c y s) (qMUC g γ R a c y s u) u:=by
  have D:=qAreaMass_jet g γ ((a s)^2*c s) (qFromRatio_seed (qHairH_reg (a s) (y s).1)) U
  apply ((D.const_mul ((R s)^3)).const_add (qVacMass (R s))).congr_deriv
  unfold qMUC qVUC qPM0 qPVC qAreaLoad qAreaP qSeedNorm qHairField;ring
lemma qWpos (W:QWindow){u:ℝ}(U:u∈Icc W.l W.h):0<u:=W.left.trans_le U.1
lemma qRep_ind (W:QWindow)(b:ℝ):QParamRep W b (fun _ u=>u):=QParamRep.radial id continuousOn_id
lemma qRep_static (W:QWindow)(b:ℝ):QParamRep W b (fun _ u=>qStatic u):=QParamRep.radial _ fun _ U=>(qStatic_diff (qWpos W U)).continuousAt.continuousWithinAt
lemma qRep_HA {g γ b:ℝ}{R a c:ℝ→ℝ}{y:ℝ→QSY}(P:QHairPath g γ R a c y b):
    DifferentiableAt ℝ (fun s=>qHSection ((a s)^2,y s)) b ∧ DifferentiableAt ℝ (fun s=>qASection ((a s)^2,y s)) b:=by
  have A:=P.ad;have Y:=P.yd;simp only[qASection,qHSection,qPSolve];constructor <;> fun_prop
lemma qRep_scalar {g γ b:ℝ}{R a c:ℝ→ℝ}{y:ℝ→QSY}(P:QHairPath g γ R a c y b)(W:QWindow):
    QParamRep W b (qPVC a y) ∧ QParamRep W b (qVUC a y):=by
  have K:=qRatioP_diff P.ad P.yd;have A:=qRep_HA P
  constructor
  · apply ((qRep_static W b).mul (QParamRep.ofProfile K)).congr;filter_upwards with s u U
    rw[qRatioP_eval _ _ (Ioo_subset_Icc_self (W.inside U))];rfl
  · have F:QParamRep W b (fun _ u=>deriv qStatic u):=QParamRep.radial _ fun _ U=>(qStatic_diff2 (qWpos W U)).continuousAt.continuousWithinAt
    apply (F.mul ((QParamRep.param P.ad).mul (QParamRep.ofProfile A.2))).congr
    filter_upwards with s u U;have X:=W.inside U;let e:QInterval:=⟨u,Ioo_subset_Icc_self X⟩
    change deriv (qFromRatio (qHairH (a s) (y s).1)) u=_
    rw[(qFromRatio_jet (qHairH_reg _ _) ⟨X.1,X.2.le⟩).deriv,show qDerivativeRatio _ _ u=_ from qHairA_evaluate (a s) (y s) e,qEvalP_at _ e.2]
lemma qRep_mass0 {g γ b:ℝ}{R a c:ℝ→ℝ}{y:ℝ→QSY}(P:QHairPath g γ R a c y b)(W:QWindow):QParamRep W b (qPM0 g γ a c y):=by
  have U:=qRep_ind W b;have A:QParamRep W b (fun s _=>(a s)^2):=QParamRep.param (P.ad.pow 2)
  have N:QParamRep W b (fun s u=>qEvaluate (y s).2 u):=QParamRep.ofProfile (differentiableAt_snd.comp b P.yd)
  have H:QParamRep W b (fun s u=>qEvaluate (qHSection ((a s)^2,y s)) u):=QParamRep.ofProfile (qRep_HA P).1
  have Red:QParamRep W b (fun _ u=>qRed u):=QParamRep.radial _ fun _ V=>(qRed_diff (qWpos W V)).continuousAt.continuousWithinAt
  have S:QParamRep W b (fun _ u=>qSlopeExt u):=QParamRep.radial _ (qSlopeExt_cont.mono (Icc_subset_Icc W.left.le W.right))
  apply ((((QParamRep.const 1).sub U).mul A).mul ((A.mul N).sub ((((QParamRep.const γ).mul (Red.pow 2)).mul S).mul (H.pow 2)))).congr
  filter_upwards[P.eqn] with s D u J
  have X:=W.inside J;let e:QInterval:=⟨u,Ioo_subset_Icc_self X⟩
  unfold qPM0 qPVC;rw[qFree_mass_value g γ (a s) (c s) D.1 ⟨X.1,X.2.le⟩,qEvalP_at _ e.2,qEvalP_at _ e.2,qSlopeExt,if_neg X.1.ne']
lemma qRep_mass {g γ b:ℝ}{R a c:ℝ→ℝ}{y:ℝ→QSY}(P:QHairPath g γ R a c y b)(W:QWindow):
    QParamRep W b (qPMC g γ R a c y) ∧ QParamRep W b (qMUC g γ R a c y):=by
  have A:QParamRep W b (fun s _=>(a s)^2*c s):=QParamRep.param ((P.ad.pow 2).mul P.cd)
  have R3:QParamRep W b (fun s _=>(R s)^3):=QParamRep.param (P.rd.pow 3)
  have M:=qRep_mass0 P W;obtain ⟨V,Z⟩:=qRep_scalar P W
  have R1:QParamRep W b (fun s _=>qVacMass (R s)):=QParamRep.param ((qVacMass_jet _).differentiableAt.comp b P.rd)
  have F:QParamRep W b (fun _ u=>qP u):=QParamRep.radial _ fun _ X=>(qP_jet (qWpos W X)).differentiableAt.continuousAt.continuousWithinAt
  have T:QParamRep W b (fun _ u=>qShapeWeight u):=QParamRep.radial _ ((Real.continuous_sqrt.sub continuous_id).continuousOn)
  have L:QParamRep W b (fun _ u=>u^(-(5/2):ℝ)):=QParamRep.radial _ fun _ X=>(Real.continuousAt_rpow_const _ _ (Or.inl (qWpos W X).ne')).continuousWithinAt
  have H:QParamRep W b (fun s u=>qPotential g (qPVC a y s u)):=((QParamRep.const (-(9/8):ℝ)).mul (V.pow 2)).add ((QParamRep.const (g/4)).mul (V.pow 4))
  exact ⟨R1.add (R3.mul M),R3.mul (((((QParamRep.const (2*γ)).mul (qRep_ind W b)).mul (Z.pow 2)).mul M).sub ((QParamRep.const γ).mul ((((F.add (A.mul T)).mul (Z.pow 2)).add (((QParamRep.const (1/2:ℝ)).mul L).mul H)))))⟩
#print axioms qRep_mass
end
end AdS4CFT3.Scalar.Thermal
