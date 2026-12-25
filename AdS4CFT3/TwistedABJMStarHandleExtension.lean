import AdS4CFT3.TwistedABJMStarTrueSingularBranch
import AdS4CFT3.TwistedABJMStarMatterScale
/-! # Finite genus-three handle extension along a singular Bethe branch
The desingularized Bethe coordinates determine the scaled determinant
and the rescaled two collision quartets independently. The resulting
function extends the *actual microscopic on-shell handle*, not the
reciprocal value at its singular endpoint. It uses the original Weyl
factors of both nodes; the phase of the rank-two formula is +1. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

def rescaledDet (p:CollisionSpace):ℂ:=
  (k:ℂ)^2*((k:ℂ)^2*p.1^2-
    (normalScoreA D.a D.b p.1 (D.nA p.2)+p.1*actualScore D.a D.b p.1 (D.sB p))*
    (p.1*actualScore D.a D.b p.1 (D.sA p)+normalScoreB D.a D.b p.1 (D.nB p.2)))
def rescaledChirals (p:CollisionSpace):ℂ:=
  firstChiralScale D.a D.b p.1 (D.nA p.2)*relativeChiral D.a D.b p.1 (D.sA p)*
  secondChiralScale D.a D.b p.1 (D.nB p.2)*relativeChiral D.a D.b p.1 (D.sB p)
def extendedHandle (p:CollisionSpace):ℂ:=
  (D.rescaledDet p)^2*D.rescaledChirals p/(vectorWeyl (D.physicalLow p)*vectorWeyl (D.physicalHigh p))^2

theorem exact_original_handle_on_resolved_puncture (p:CollisionSpace)(T:p.1≠0)
    (NA:D.nA p.2≠0)(NB:D.nB p.2≠0)(RA:D.rA p≠0)(RB:D.rB p≠0)
    (S:solutions k D.τ (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p))
    (R:configurationRegular (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p)):
    handleElement k D.τ (pairedMass D.a D.b p.1) (D.physicalLow p) (D.physicalHigh p)=D.extendedHandle p:=by
  let x:=D.physicalLow p;let y:=D.physicalHigh p
  let F:=pairedMass D.a D.b p.1
  have a:y 0/x 0=D.rA p:=by
    change D.cy p.2/(D.cy p.2/D.rA p)=D.rA p;field_simp [D.cy_ne,RA]
  have b:y 0/x 1=D.rB p:=by
    change D.cy p.2/(D.cy p.2/D.rB p)=D.rB p;field_simp [D.cy_ne,RB]
  have c:y 1/x 0=D.sA p:=by
    change D.cz p.2/(D.cy p.2/D.rA p)=D.cz p.2*D.rA p/D.cy p.2;field_simp [D.cy_ne,RA]
  have e:y 1/x 1=D.sB p:=by
    change D.cz p.2/(D.cy p.2/D.rB p)=D.cz p.2*D.rB p/D.cy p.2;field_simp [D.cy_ne,RB]
  have A:regular F (D.rA p):=a ▸ R.2.2 0 0
  have B:regular F (D.rB p):=b ▸ R.2.2 1 0
  have C:regular F (D.sA p):=c ▸ R.2.2 0 1
  have E:regular F (D.sB p):=e ▸ R.2.2 1 1
  have dA:p.1*tangentEdge F (D.rA p)=normalScoreA D.a D.b p.1 (D.nA p.2):=
    true_scaled_first_edge D.na D.nb T NA A
  have dB:p.1*tangentEdge F (D.rB p)=normalScoreB D.a D.b p.1 (D.nB p.2):=
    true_scaled_second_edge D.na D.nb T NB B
  have dC:tangentEdge F (D.sA p)=actualScore D.a D.b p.1 (D.sA p):=original_score_on_regular_pair D.na D.nb C
  have dE:tangentEdge F (D.sB p)=actualScore D.a D.b p.1 (D.sB p):=original_score_on_regular_pair D.na D.nb E
  have det:p.1^2*(originalLogJacobian (k:ℂ) F x y).det=D.rescaledDet p:=by
    rw [originalLogJacobian,rescaled_rank_two_edge_determinant,a,b,c,e,dA,dB,dC,dE];rfl
  have ca:relativeChiral D.a D.b p.1 (D.rA p)=p.1^2*firstChiralScale D.a D.b p.1 (D.nA p.2):=
    first_chiral_zero_order_two D.na NA
  have cb:relativeChiral D.a D.b p.1 (D.rB p)=p.1^2*secondChiralScale D.a D.b p.1 (D.nB p.2):=
    second_chiral_zero_order_two D.nb NB
  have chiral:(∏i:Fin 2,∏j:Fin 2,relativeChiral D.a D.b p.1 (y j/x i))=
      p.1^4*D.rescaledChirals p:=by
    rw [Fin.prod_univ_two,Fin.prod_univ_two,Fin.prod_univ_two,a,b,c,e,ca,cb]
    unfold rescaledChirals;ring
  rw [rank_two_original_handle_factorization x y R.1 R.2.1 S,chiral,extendedHandle,←det]
  ring

end CollisionData

theorem first_score_boundary {a b u:ℂ}(na:a≠0)(N:1+u≠0):
    normalScoreA a b 0 u= -u^2/(1+u):=by
  simp [normalScoreA,resolvedA,na];field_simp [N] <;>ring
theorem second_score_boundary {a b v:ℂ}(nb:b≠0)(N:1-v≠0):
    normalScoreB a b 0 v=v^2/(1-v):=by
  simp [normalScoreB,resolvedB,nb];field_simp [N] <;>ring

private theorem expSlope_fst_cont (u:ℂ):ContinuousAt (fun (p:ℂ × ℂ)=>expSlope p.1) (0,u):=
  (expSlope_analytic (0:ℂ)).continuousAt.comp_of_eq continuousAt_fst rfl
private theorem expSlope_neg_fst_cont (u:ℂ):ContinuousAt (fun (p:ℂ × ℂ)=>expSlope (-p.1)) (0,u):=
  (expSlope_analytic (-(0:ℂ))).continuousAt.comp_of_eq (continuousAt_fst.neg) rfl

set_option maxHeartbeats 500000 in
theorem first_score_continuous {a b u:ℂ}(na:a≠0)(D:a≠b)(U:u≠0)(N:1+u≠0):
    ContinuousAt (fun (p:ℂ × ℂ)=>normalScoreA a b p.1 p.2) (0,u):=by
  have T:ContinuousAt (fun (p:ℂ × ℂ)=>p.1) (0,u):=continuousAt_fst
  have V:ContinuousAt (fun (p:ℂ × ℂ)=>p.2) (0,u):=continuousAt_snd
  have X:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp p.1) (0,u):=by fun_prop
  have Y:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp (-p.1)) (0,u):=by fun_prop
  have S:=expSlope_fst_cont u
  have R:ContinuousAt (fun (p:ℂ × ℂ)=>resolvedA a p.1 p.2) (0,u):=by unfold resolvedA;fun_prop (disch:=exact U)
  have H:ContinuousAt (fun (p:ℂ × ℂ)=>1-Complex.exp p.1/(Complex.exp p.1+p.2*expSlope p.1)) (0,u):=
    continuousAt_const.sub (X.div (X.add (V.mul S)) (by simpa using N))
  have I:ContinuousAt (fun (p:ℂ × ℂ)=>1/(b-resolvedA a p.1 p.2)) (0,u):=
    continuousAt_const.div (continuousAt_const.sub R) (by simp [resolvedA,sub_ne_zero.mpr D.symm])
  have J:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp (-p.1)/(b-Complex.exp (-p.1)*resolvedA a p.1 p.2)) (0,u):=
    Y.div (continuousAt_const.sub (Y.mul R)) (by simp [resolvedA,sub_ne_zero.mpr D.symm])
  unfold normalScoreA
  exact ((((R.div_const a).neg.mul V).mul H).add ((T.mul R).mul (I.sub J)))

set_option maxHeartbeats 500000 in
theorem second_score_continuous {a b v:ℂ}(nb:b≠0)(D:a≠b)(V:v≠0)(N:1-v≠0):
    ContinuousAt (fun (p:ℂ × ℂ)=>normalScoreB a b p.1 p.2) (0,v):=by
  have T:ContinuousAt (fun (p:ℂ × ℂ)=>p.1) (0,v):=continuousAt_fst
  have U:ContinuousAt (fun (p:ℂ × ℂ)=>p.2) (0,v):=continuousAt_snd
  have X:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp p.1) (0,v):=by fun_prop
  have Y:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp (-p.1)) (0,v):=by fun_prop
  have S:=expSlope_neg_fst_cont v
  have R:ContinuousAt (fun (p:ℂ × ℂ)=>resolvedB b p.1 p.2) (0,v):=by unfold resolvedB;fun_prop (disch:=exact V)
  have H:ContinuousAt (fun (p:ℂ × ℂ)=>1-Complex.exp (-p.1)/(Complex.exp (-p.1)-p.2*expSlope (-p.1))) (0,v):=
    continuousAt_const.sub (Y.div (Y.sub (U.mul S)) (by simpa using N))
  have I:ContinuousAt (fun (p:ℂ × ℂ)=>1/(a-resolvedB b p.1 p.2)) (0,v):=
    continuousAt_const.div (continuousAt_const.sub R) (by simp [resolvedB,sub_ne_zero.mpr D])
  have J:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp p.1/(a-Complex.exp p.1*resolvedB b p.1 p.2)) (0,v):=
    X.div (continuousAt_const.sub (X.mul R)) (by simp [resolvedB,sub_ne_zero.mpr D])
  unfold normalScoreB
  exact ((((R.div_const b).neg.mul U).mul H).add ((T.mul R).mul (I.sub J)))

theorem regular_score_continuous {a b r:ℂ}(A:r≠a)(B:r≠b):
    ContinuousAt (fun (p:ℂ × ℂ)=>actualScore a b p.1 p.2) (0,r):=by
  unfold actualScore
  fun_prop (disch:=simp [sub_ne_zero.mpr A.symm,sub_ne_zero.mpr B.symm])

theorem first_chiral_continuous {a b u:ℂ}(na:a≠0)(U:u≠0):
    ContinuousAt (fun (p:ℂ × ℂ)=>firstChiralScale a b p.1 p.2) (0,u):=by
  have V:ContinuousAt (fun (p:ℂ × ℂ)=>p.2) (0,u):=continuousAt_snd
  have X:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp p.1) (0,u):=by fun_prop
  have Y:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp (-p.1)) (0,u):=by fun_prop
  have S:=expSlope_fst_cont u
  have R:ContinuousAt (fun (p:ℂ × ℂ)=>resolvedA a p.1 p.2) (0,u):=by unfold resolvedA;fun_prop (disch:=exact U)
  have C:ContinuousAt (fun (p:ℂ × ℂ)=> -(a/p.2^2)) (0,u):=
    (continuousAt_const.div (V.pow 2) (pow_ne_zero _ U)).neg
  have W:ContinuousAt (fun (p:ℂ × ℂ)=>1-b⁻¹*Complex.exp (-p.1)*resolvedA a p.1 p.2) (0,u):=
    continuousAt_const.sub ((continuousAt_const.mul Y).mul R)
  exact (((C.mul (R.sub continuousAt_const)).mul (X.add (V.mul S))).mul W).div
    (R.pow 2) (by simp [resolvedA,na])

theorem second_chiral_continuous {a b v:ℂ}(nb:b≠0)(V:v≠0):
    ContinuousAt (fun (p:ℂ × ℂ)=>secondChiralScale a b p.1 p.2) (0,v):=by
  have U:ContinuousAt (fun (p:ℂ × ℂ)=>p.2) (0,v):=continuousAt_snd
  have X:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp p.1) (0,v):=by fun_prop
  have Y:ContinuousAt (fun (p:ℂ × ℂ)=>Complex.exp (-p.1)) (0,v):=by fun_prop
  have S:=expSlope_neg_fst_cont v
  have R:ContinuousAt (fun (p:ℂ × ℂ)=>resolvedB b p.1 p.2) (0,v):=by unfold resolvedB;fun_prop (disch:=exact V)
  have C:ContinuousAt (fun (p:ℂ × ℂ)=> -(b/p.2^2)) (0,v):=
    (continuousAt_const.div (U.pow 2) (pow_ne_zero _ V)).neg
  have W:ContinuousAt (fun (p:ℂ × ℂ)=>1-a⁻¹*Complex.exp p.1*resolvedB b p.1 p.2) (0,v):=
    continuousAt_const.sub ((continuousAt_const.mul X).mul R)
  exact (((C.mul (R.sub continuousAt_const)).mul (Y.sub (U.mul S))).mul W).div
    (R.pow 2) (by simp [resolvedB,nb])

theorem regular_chiral_continuous {a b r:ℂ}(nr:r≠0):
    ContinuousAt (fun (p:ℂ × ℂ)=>relativeChiral a b p.1 p.2) (0,r):=by
  unfold relativeChiral;fun_prop (disch:=exact pow_ne_zero 2 nr)

#print axioms CollisionData.exact_original_handle_on_resolved_puncture
#print axioms first_score_continuous
#print axioms first_chiral_continuous
end AdS4CFT3.Twisted.CyclicSector.Star

