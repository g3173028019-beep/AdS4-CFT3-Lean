import AdS4CFT3.MellinLegendre
import AdS4CFT3.MellinRisingTransform
/-! # All even spins of the tree-level Y11 logarithm in closed form
The finite lightcone contour at h=j+2 is a shifted Legendre projector.
Analytic local terms have zero overlap when h≥2. The nonlocal crossed
scalar master gives the complete 8/[(2h+1) binom(2h,h)] for every even j. -/
namespace AdS4CFT3.MellinAllSpin
open Polynomial Finset MellinQuadrature MellinProjection MellinLegendre MellinRisingTransform
noncomputable section
abbrev Lin:= ℚ[X] →ₗ[ℚ] ℚ
theorem moments (k:ℕ)(p:List ℚ):
   L 1 (φ k p)=moment 1 k p ∧ L (1/2) (φ k p)=2*moment 2 k p:=by
  induction p generalizing k with
  | nil=>simp [φ,moment]
  | cons a p ih=>
    have r:=ih (k+1)
    simp only [φ,map_add,L_cx,r.1,r.2,moment,Nat.cast_one,Nat.cast_ofNat]
    constructor <;>field_simp <;>ring
theorem local_Z (p:ℚ[X]):L 1 (Z p)=L 1 p-L 2 p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [Z_add,map_add,hp,hq];ring
  | monomial n a=>
    rw [←C_mul_X_pow_eq_monomial,Z_C_mul,L_C_mul,L_cx,L_cx]
    have ze:Z (X^n)=C ((n:ℚ)+1)*X^(n+1)-C (n:ℚ)*X^n:=by
      rw [Z_mono,pow_succ];push_cast;simp;ring
    rw [ze,map_sub,L_cx,L_cx];push_cast;field_simp <;>ring
def G:Lin:=(-10/9:ℚ) • L 1 + (2/9:ℚ) • L 2 + (2:ℚ) • L (1/2)
def H:Lin:=(-6:ℚ) • L 1+G
theorem row (n:ℕ):coeffR n=H ((X-1)^n)+G ((-X)^n):=by
  have m:moment 2 0 (px n)=(L (1/2) (φ 0 (px n)))/2:=by rw [(moments _ _).2];ring
  rw [coeffR,←(moments 0 (pk n)).1,m]
  simp only [pk,px,both,φ_scale,φ_add,φ_z,(towers n).1,(towers n).2,
    L_C_mul,map_add,local_Z,G,H,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul];ring
def N (h:ℕ):ℚ:=(2*h).choose h
theorem N_ne (h:ℕ):N h≠0:=by unfold N;exact_mod_cast (Nat.choose_pos (by omega : h≤2*h)).ne'
theorem weights (h n:ℕ)(hn:n≤h):N h*anti h (h-n)=(h.choose n:ℚ)*((h+n).choose h:ℚ):=by
  have e:=Nat.choose_mul (n:=2*h) (k:=h) (s:=h-n) (by omega)
  rw [show 2*h-(h-n)=h+n by omega,show h-(h-n)=n by omega] at e
  have hsym:h.choose (h-n)=h.choose n:=Nat.choose_symm hn
  rw [hsym] at e
  have dd:((2*h).choose (h-n):ℚ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega:h-n≤2*h)).ne'
  have e':(N h)*(h.choose n:ℚ)=((2*h).choose (h-n):ℚ)*((h+n).choose n:ℚ):=by unfold N;exact_mod_cast e
  rw [N,anti,hsym,Nat.choose_symm_add (a:=h) (b:=n)];field_simp [dd]
  unfold N at e';linear_combination (h.choose n:ℚ)*e'
theorem poly_proj (h:ℕ)(x:ℚ[X]):
    (∑ k∈range (h+1),C (N h*anti h k)*(-x)^(h-k))=(leg h).comp x:=by
  rw [leg_exp,Polynomial.sum_comp]
  rw [←sum_range_reflect (fun k=>C (N h*anti h k)*(-x)^(h-k)) (h+1)]
  apply sum_congr rfl;intro n hn
  have hn':n≤h:=by simpa using hn
  simp only [Nat.add_one_sub_one,show h-(h-n)=n by omega,weights _ _ hn',A,mul_comp,C_comp,pow_comp,X_comp,
    map_mul,map_pow,map_neg,map_one]
  rw [neg_pow x];simp only [neg_comp,one_comp,pow_comp];ring
def project (h:ℕ)(f:ℕ→ℚ):ℚ:=∑ k∈range (h+1),anti h k*f (h-k)
theorem apply_proj (h:ℕ)(x:ℚ[X])(M:Lin):
    N h*project h (fun n=>M ((-x)^n))=M ((leg h).comp x):=by
  rw [←poly_proj,map_sum,project,mul_sum]
  apply sum_congr rfl;intro k _
  rw [←smul_eq_C_mul,map_smul];simp only [smul_eq_mul];ring
theorem closed (j:ℕ)(hj:Even j):
    coeffBlock j=8/((2*((j:ℚ)+2)+1)*N (j+2)):=by
  let h:=j+2
  have eh:Even h:=hj.add (by decide)
  have es:(leg h).comp (1-X)=leg h:=by simpa [eh.neg_one_pow] using (leg_sym h).symm
  have e1:=apply_proj h (1-X) H
  have e2:=apply_proj h X G
  rw [es,show -(1-X:ℚ[X])=X-1 by ring] at e1
  rw [comp_X] at e2
  have part:coeffBlock j=project h (fun n=>H ((X-1)^n))+project h (fun n=>G ((-X)^n)):=by
    simp only [coeffBlock,project,row,mul_add,sum_add_distrib,h]
  have val:N h*coeffBlock j=8/(2*(h:ℚ)+1):=by
    rw [part,mul_add,e1,e2];simp only [H,G,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    have a:S 1 h=0:=(ones (j+1)).1;have b:S 2 h=0:=(ones j).2
    have c:=half h;unfold S at a b c;rw [a,b,c];ring
  have hn:=N_ne h
  rw [←show (h:ℚ)=(j:ℚ)+2 by dsimp [h];push_cast;rfl];change coeffBlock j=8/((2*(h:ℚ)+1)*N h)
  field_simp [hn,show 2*(h:ℚ)+1≠0 by positivity] at val ⊢
  linear_combination val
theorem integrated (j:ℕ)(hj:Even j):integralBlock j=(Real.pi:ℂ)*(8/((2*((j:ℂ)+2)+1)*(N (j+2):ℂ))):=by
  rw [block,closed j hj];push_cast;ring
#print axioms integrated
end
end AdS4CFT3.MellinAllSpin
