import AdS4CFT3.MellinAllSpin
/-! # Shift-contiguous moment identities for polynomial quotients
All identities are proved on rational polynomials; pole-free real Barnes
integrals were already proved to implement these linear forms. -/
namespace AdS4CFT3.MellinTwistFourMoments
open Polynomial Finset MellinAllSpin MellinLegendre MellinRisingTransform
noncomputable section
theorem lx (c:ℚ)(p:ℚ[X]):L c (X*p)=L (c+1) p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw [mul_add,map_add,map_add,hp,hq]
  | monomial n a=>
    rw [←C_mul_X_pow_eq_monomial,show X*(C a*X^n)=C a*X^(n+1) by rw [pow_succ];ring,L_cx,L_cx]
    push_cast;ring
theorem adj {c:ℚ}(hc:0<c)(p:ℚ[X]):L c (Z p)=c*(L c p-L (c+1) p):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [Z_add,map_add,hp,hq];ring
  | monomial n a=>
    rw [←C_mul_X_pow_eq_monomial,Z_C_mul,L_C_mul,L_cx,L_cx]
    have ze:Z (X^n)=C ((n:ℚ)+1)*X^(n+1)-C (n:ℚ)*X^n:=by rw [Z_mono,pow_succ];push_cast;simp;ring
    rw [ze,map_sub,L_cx,L_cx];push_cast
    rw [show (n:ℚ)+1+c=n+(c+1) by ring];field_simp <;>ring
theorem norm1 (c:ℚ):L c 1=1/c:=by simpa using L_cx c 1 0
theorem step (h:ℕ){p:ℚ[X]}(hp:(1-X)*p=1+leg h){c:ℚ}(hc:0<c):
   L c (Z p)=1+c*S c h:=by
  have v:=congrArg (fun q=>L c q) hp
  simp only [sub_mul,one_mul,map_sub,lx,map_add,norm1] at v
  rw [adj hc,v];unfold S;field_simp
theorem twice (h:ℕ){p:ℚ[X]}(hp:(1-X)*p=1+leg h){c:ℚ}(hc:0<c):
   L c (Z (Z p))=c*(c*S c h-(c+1)*S (c+1) h):=by
  rw [adj hc,step h hp hc,step h hp (by positivity)];ring
theorem thrice (h:ℕ){p:ℚ[X]}(hp:(1-X)*p=1+leg h){c:ℚ}(hc:0<c):
   L c (Z (Z (Z p)))=c*(c^2*S c h-(2*c+1)*(c+1)*S (c+1) h+(c+1)*(c+2)*S (c+2) h):=by
  rw [adj hc,twice h hp hc,twice h hp (by positivity),show c+1+1=c+2 by ring];ring
theorem zero₃ (j:ℕ):S 3 (j+3)=0:=by
  induction j with
  | zero=>norm_num [S_exp,A,Nat.choose,sum_range_succ]
  | succ j ih=>have r:=recur (by norm_num:0<(3:ℚ)) (j+3);rw [ih,mul_zero] at r;exact (mul_eq_zero.mp r).resolve_left (by positivity)
theorem half₃ (j:ℕ):let h:ℚ:=j+3;S (3/2) (j+3)= -2/((2*h-1)*(2*h+1)*(2*h+3)):=by
  dsimp
  induction j with
  | zero=>norm_num [S_exp,A,Nat.choose,sum_range_succ]
  | succ j ih=>
    have r:=recur (by norm_num:0<(3/2:ℚ)) (j+3)
    have e:S (3/2) (j+1+3)=(((j:ℚ)+3)+1-3/2)*S (3/2) (j+3)/((3/2:ℚ)+((j:ℚ)+3)+1):=by
      apply (eq_div_iff (by positivity)).2
      push_cast at r;linear_combination r
    rw [e,ih];push_cast
    rw [show 2*((j:ℚ)+3)-1=2*j+5 by ring,show 2*((j:ℚ)+1+3)-1=2*j+7 by ring]
    field_simp <;>ring
#print axioms half₃
end
end AdS4CFT3.MellinTwistFourMoments
