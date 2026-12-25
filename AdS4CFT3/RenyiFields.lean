import AdS4CFT3.RenyiCurvature
/-! # Genuine metric derivatives on the exterior black-hole coordinate chart
The two independent coordinates are z=r−r_H>0 and the horocyclic u.  The
jet curvature theorem is connected here to the actual Christoffel derivatives. -/
noncomputable section
namespace AdS4CFT3.Renyi
open Real Filter Set Graviton
open scoped Topology
def single (v p b:ℝ→ℝ)(dv:∀z,0<z→HasDerivAt v (p z) z)(dp:∀z,0<z→HasDerivAt p (b z) z):Field where
  jet z _:=⟨v z,p z,0,b z,0,0,0⟩
  firstZ z _ hz:=dv z hz
  firstR _ u _:=hasDerivAt_const u _
  zz z _ hz:=dp z hz
  zr z _ _:=hasDerivAt_const z _
  rz _ u _:=hasDerivAt_const u _
  rr _ u _:=hasDerivAt_const u _
def horo:Field where
 jet _ u:=⟨exp (2*u),0,2*exp (2*u),0,0,0,4*exp (2*u)⟩
 firstZ z _ _:=hasDerivAt_const z _
 firstR _ u _:=by convert (Real.hasDerivAt_exp (2*u)).comp u ((hasDerivAt_id' u).const_mul 2) using 1 <;> first | rfl | ring
 zz z _ _:=hasDerivAt_const z _
 zr z _ _:=hasDerivAt_const z _
 rz _ u _:=hasDerivAt_const u _
 rr _ u _:=by convert (((Real.hasDerivAt_exp (2*u)).comp u ((hasDerivAt_id' u).const_mul 2)).const_mul 2) using 1 <;> first | rfl | ring
def sqRad (H:ℝ):Field:=single (fun z=>(H+z)^2) (fun z=>2*(H+z)) (fun _=>2)
  (fun z _=>by convert (((hasDerivAt_id' z).const_add H).fun_pow 2) using 1 <;> first | rfl | ring)
  (fun z _=>by convert (((hasDerivAt_id' z).const_add H).const_mul 2) using 1 <;> first | rfl | ring)
def FV(H:ℝ)(z:ℝ):=f (charge H) (charge H) (H+z)
def FP(H:ℝ)(z:ℝ):=fp (charge H) (charge H) (H+z)
def FB(H:ℝ)(z:ℝ):=fpp (charge H) (charge H) (H+z)
lemma FV_pos {H z:ℝ}(hH:1/2<H)(hz:0<z):0<FV H z:=exterior hH (by linarith)
lemma FV_deriv {H z:ℝ}(hH:1/2<H)(hz:0<z):HasDerivAt (FV H) (FP H z) z:=by
  have hs:HasDerivAt (fun y:ℝ=>H+y) 1 z:=(hasDerivAt_id' z).const_add H
  apply (((f_deriv (charge H) (charge H) (by linarith:H+z≠0)).comp z hs)).congr_deriv;unfold FP;ring
lemma FP_deriv {H z:ℝ}(hH:1/2<H)(hz:0<z):HasDerivAt (FP H) (FB H z) z:=by
  have hs:HasDerivAt (fun y:ℝ=>H+y) 1 z:=(hasDerivAt_id' z).const_add H
  apply (((fp_deriv (charge H) (charge H) (by linarith:H+z≠0)).comp z hs)).congr_deriv;unfold FB;ring
def timeField(H:ℝ)(hH:1/2<H):Field:=single (FV H) (FP H) (FB H) (fun _ hz=>FV_deriv hH hz) (fun _ hz=>FP_deriv hH hz)
def invP(H z:ℝ):= -FP H z/FV H z^2
def invB(H z:ℝ):=2*(FP H z)^2/FV H z^3-FB H z/FV H z^2
def radialField(H:ℝ)(hH:1/2<H):Field:=single (fun z=>1/FV H z) (invP H) (invB H)
  (fun z hz=>by apply ((hasDerivAt_const z (1:ℝ)).fun_div (FV_deriv hH hz) (FV_pos hH hz).ne').congr_deriv;simp [invP])
  (fun z hz=>by
    apply ((FP_deriv hH hz).neg.fun_div ((FV_deriv hH hz).fun_pow 2) (pow_ne_zero _ (FV_pos hH hz).ne')).congr_deriv
    unfold invB;simp only [Pi.neg_apply];push_cast;field_simp [(FV_pos hH hz).ne'];ring)
def fields(H:ℝ)(hH:1/2<H)(i:I):Field:=if i=0 then radialField H hH else if i=1 then timeField H hH else if i=2 then (sqRad H).prod horo else sqRad H
lemma field_jet(H z u:ℝ)(hH:1/2<H):
    eval (fields H hH) z u=grid (H+z) (FV H z) (FP H z) (FB H z) (exp (2*u)):=by
  funext i;fin_cases i <;> simp [eval,fields,radialField,timeField,sqRad,horo,single,Field.prod,Grid.prod,grid,invP,invB] <;> ring_nf <;> simp
theorem actual_equation (H z u:ℝ)(hH:1/2<H)(hz:0<z)(i j:I):
    let g:=fields H hH
    let e:=eval g z u
    ((∑l:I,(coordD l (fun t s=>gamma (eval g t s) l i j) z u-coordD j (fun t s=>gamma (eval g t s) l i l) z u))+
      ∑l:I,∑p:I,(gamma e l l p*gamma e p i j-gamma e l j p*gamma e p i l))=
        -3*(if i=j then (e i).v else 0)+stress e (charge H) (H+z) i j:=by
  have hp:0<H+z:=by linarith
  have hf:=FV_pos hH hz
  have hu:=exp_pos (2*u)
  let g:=fields H hH
  have h0(l:I):((g l).jet z u).v≠0:=by
    change (eval (fields H hH) z u l).v≠0;rw [field_jet];fin_cases l <;> norm_num [grid,hp.ne',hf.ne',hu.ne']
  dsimp only;refine (ricci_from_actual_derivatives (fields H hH) hz h0 i j).symm.trans ?_
  rw [field_jet]
  exact einstein_maxwell (charge H) (charge H) _ hp.ne' hf.ne' hu.ne' i j
end AdS4CFT3.Renyi
