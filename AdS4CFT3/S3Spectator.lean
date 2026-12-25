import AdS4CFT3.S3Complexification
import Mathlib.LinearAlgebra.Dimension.Finite
/-! # Independence of both angular indices on each S³ shell
A homogeneous relation on the sphere scales to all real quaternions and then
extends to complex 2×2 matrices. On rank-one matrices the functions reduce
to independent monomials with nonzero binomial factors. -/
noncomputable section
namespace AdS4CFT3.OneLoop.MatrixModes
open Polynomial AdS4CFT3.OneLoop.Frame
abbrev Ind (l:ℕ) := Fin (l+1) × Fin (l+1)
def Y (l:ℕ) (j:Ind l) : CC := (p qa qb qc qd j.1.val (l-j.1.val)).coeff j.2.val
def cp (r s m:ℕ) : MP := (p (MvPolynomial.X 0) (MvPolynomial.X 1)
  (MvPolynomial.X 2) (MvPolynomial.X 3) r s).coeff m
theorem cp_eval (z:Fin 4→ℂ) (r s m:ℕ) : MvPolynomial.eval z (cp r s m)=
    (p (z 0) (z 1) (z 2) (z 3) r s).coeff m := by
  let ev:= MvPolynomial.eval z
  have he : (p (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) r s).map ev=p (z 0) (z 1) (z 2) (z 3) r s := by
    simp [p,ev]
  simpa only [coeff_map,cp,ev] using congrArg (fun f:ℂ[X]=>f.coeff m) he
private theorem cp_scale (t:ℂ) (z:Fin 4→ℂ) (r s m:ℕ) :
    MvPolynomial.eval (fun i=>t*z i) (cp r s m)=t^(r+s)*MvPolynomial.eval z (cp r s m) := by
  have he : p (t*z 0) (t*z 1) (t*z 2) (t*z 3) r s=C (t^(r+s))*p (z 0) (z 1) (z 2) (z 3) r s := by
    unfold p;simp only [map_mul,map_pow,pow_add]
    rw [show C t*C (z 0)+X*(C t*C (z 2))=C t*(C (z 0)+X*C (z 2)) by ring,
      show C t*C (z 1)+X*(C t*C (z 3))=C t*(C (z 1)+X*C (z 3)) by ring,mul_pow,mul_pow];ring
  rw [cp_eval,cp_eval,he,coeff_C_mul]
private theorem sphere_value {l:ℕ} (j:Ind l) (u:S3) :
    MvPolynomial.eval (fundamental u.val) (cp j.1.val (l-j.1.val) j.2.val)=Y l j u := by
  rw [cp_eval,Y,coeff_at]
  rfl
def rankOne (w t:ℂ) : Fin 4 → ℂ := ![w,1,t*w,t]
theorem rank_one_value (w t : ℂ) (r s m:ℕ) :
    MvPolynomial.eval (rankOne w t) (cp r s m)=w^r*((r+s).choose m:ℂ)*t^m := by
  have he : p w 1 (t*w) t r s= C (w^r)*(((1+X:ℂ[X])^(r+s)).comp (C t*X)) := by
    simp only [p,map_one,map_mul,map_pow,pow_comp,add_comp,one_comp,X_comp]
    rw [show C w+X*(C t*C w)=C w*(1+C t*X) by ring,mul_pow,
        show 1+X*C t=1+C t*X by ring,pow_add];ring
  rw [cp_eval]
  change (p w 1 (t*w) t r s).coeff m=_
  rw [he,coeff_C_mul,comp_C_mul_X_coeff,coeff_one_add_X_pow];ring
private theorem uniq_pow {n:ℕ} (a:Fin n→ℂ) (ha:∀z:ℂ,∑i:Fin n,a i*z^i.val=0) (i:Fin n) :
    a i=0 := by
  let F:ℂ[X]:=∑j:Fin n,C (a j)*X^j.val
  have h : F=0 := Polynomial.funext fun z => by simpa [F,eval_finsetSum] using ha z
  have H:=congrArg (fun P:ℂ[X]=>P.coeff i.val) h
  simpa [F,finsetSum_coeff,coeff_C_mul,coeff_X_pow,←Fin.ext_iff] using H
/-- Fixed angular level has (ℓ+1)² independent genuine continuous modes. -/
theorem shell_independent (l:ℕ) : LinearIndependent ℂ (Y l) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro v hv j
  let P:MP := ∑i:Ind l,MvPolynomial.C (v i)*cp i.1.val (l-i.1.val) i.2.val
  have hp : P=0 := by
    apply extend_from_real_form
    intro q
    obtain ⟨u,hu⟩:=quaternion_radial q
    have hfun : fundamental q=(fun i => (‖q‖:ℂ)*fundamental u.val i) := by
      funext i;conv_lhs => rw [hu]
      exact fundamental_scale _ _ _
    rw [hfun]
    simp only [P,map_sum,map_mul,MvPolynomial.eval_C,cp_scale]
    have hl (i:Ind l) : i.1.val+(l-i.1.val)=l := by have:=i.1.isLt;omega
    simp_rw [hl,sphere_value]
    have hi:=congrArg (fun f:CC => f u) hv
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.zero_apply] at hi
    calc
      _ = (‖q‖:ℂ)^l*(∑i:Ind l,v i*Y l i u) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
      _ = 0 := by rw [hi,mul_zero]
  have hpoly (w t:ℂ) := congrArg (MvPolynomial.eval (rankOne w t)) hp
  have hn (w t:ℂ) :
      (∑ a:Fin (l+1),(∑ b:Fin (l+1),v (a,b)*(l.choose b.val:ℂ)*t^b.val)*w^a.val)=0 := by
    have h:=hpoly w t
    simp only [P,map_sum,map_mul,MvPolynomial.eval_C,rank_one_value,map_zero,Fintype.sum_prod_type] at h
    have hl (a:Fin (l+1)):a.val+(l-a.val)=l:=by have:=a.isLt;omega
    simp_rw [hl] at h
    convert h using 1
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro j _;ring
  have hm (t:ℂ) := uniq_pow (fun a:Fin (l+1) => ∑b:Fin (l+1),v (a,b)*(l.choose b.val:ℂ)*t^b.val)
    (fun w => hn w t) j.1
  have hz:= uniq_pow (fun b:Fin (l+1) => v (j.1,b)*(l.choose b.val:ℂ)) hm j.2
  have hchoose : (l.choose j.2.val:ℂ)≠0 := by exact_mod_cast Nat.choose_ne_zero (show j.2.val≤l by have:=j.2.isLt;omega)
  exact (mul_eq_zero.mp hz).resolve_right hchoose
theorem shell_finrank (l:ℕ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (Y l)))=(l+1)^2 := by
  rw [finrank_span_eq_card (shell_independent l)]
  simp [Ind,pow_two]
#print axioms shell_independent
#print axioms shell_finrank
end AdS4CFT3.OneLoop.MatrixModes
