import AdS4CFT3.MellinTwistFour
import AdS4CFT3.MellinAllSpin
/-! # The twist-four projector is a divided shifted Legendre polynomial
Multiplication by 1−X gives exactly 1+P_h (h=j+3 odd). We stay in
the polynomial ring, so there is no manufactured pole at X=1. -/
namespace AdS4CFT3.MellinTwistFourTransform
open Finset Polynomial MellinProjection MellinQuadrature MellinRisingTransform MellinLegendre MellinAllSpin
noncomputable section
def geom (n:ℕ):ℚ[X]:=∑ k∈range (n+1),X^k
theorem geom_succ (n:ℕ):geom (n+1)=geom n+X^(n+1):=sum_range_succ ..
theorem geom_tel (n:ℕ):(1-X)*geom n=1-X^(n+1):=by
  induction n with
  | zero=>simp [geom]
  | succ n ih=>rw [geom_succ,mul_add,ih,pow_succ _ (n+1)];ring
theorem Z_geom (n:ℕ):Z (geom n)=((n:ℚ[X])+1)*X^(n+1):=by
  induction n with
  | zero=>simp [geom,Z]
  | succ n ih=>rw [geom_succ,Z_add,ih,Z_mono,pow_succ _ (n+1)];push_cast;ring
theorem φ_right (n:ℕ):φ 0 (MellinTwistFour.right n)=(-1)^n*geom n:=by
  induction n with
  | zero=>simp [MellinTwistFour.right,MellinQuadrature.taylor,φ,geom]
  | succ n ih=>
    have hc:C (1/((n:ℚ)+1))*((n:ℚ[X])+1)=1:=by
      rw [←show C ((n:ℚ)+1)=(n:ℚ[X])+1 by simp,←map_mul];field_simp <;>simp
    have zs:Z ((-1)^n*geom n)=(-1)^n*Z (geom n):=by simpa using Z_C_mul ((-1:ℚ)^n) (geom n)
    simp only [MellinTwistFour.right] at *
    rw [MellinQuadrature.taylor,φ_scale,φ_add,φ_scale,φ_scale,φ_z,ih,zs,Z_geom,geom_succ,pow_succ (-1:ℚ[X])]
    simp only [map_one,map_neg,map_sub,map_natCast]
    linear_combination (-((-1)^n*(geom n+X^(n+1))))*hc
def slice (h:ℕ)(f:ℕ→ℚ[X]):ℚ[X]:=∑ k∈range h,C (N h*anti h k)*f (h-1-k)
theorem top (h:ℕ):N h*anti h h=1:=by simpa using weights h 0 (by omega)
theorem trunc (h:ℕ)(x:ℚ[X]):(leg h).comp x=
    (∑ k∈range h,C (N h*anti h k)*(-x)^(h-k))+1:=by
  rw [←poly_proj,sum_range_succ,top];simp
def Lp (h:ℕ):=slice h (fun n=>(X-1)^n)
def Rp (h:ℕ):=slice h (fun n=>(-1)^n*geom n)
theorem poly_l (h:ℕ):(1-X)*Lp h=1-(leg h).comp (1-X):=by
  rw [trunc,Lp,slice,mul_sum,show -(1-X:ℚ[X])=X-1 by ring]
  suffices h':(∑ k∈range h,(1-X)*(C (N h*anti h k)*(X-1)^(h-1-k)))=
         -(∑ k∈range h,C (N h*anti h k)*(X-1)^(h-k)) by rw [h'];ring
  rw [←sum_neg_distrib];apply sum_congr rfl;intro k hk
  rw [show h-k=(h-1-k)+1 by simp only [mem_range] at hk;omega,pow_succ];ring
theorem poly_r (h:ℕ):(1-X)*Rp h=leg h-(leg h).comp 1:=by
  have tt:=trunc h X; rw [comp_X] at tt
  rw [trunc h 1,tt,Rp,slice,mul_sum]
  suffices h':(∑ k∈range h,(1-X)*(C (N h*anti h k)*((-1)^(h-1-k)*geom (h-1-k))))=
         (∑ k∈range h,C (N h*anti h k)*(-X)^(h-k))-(∑ k∈range h,C (N h*anti h k)*(-1)^(h-k)) by rw [h'];ring
  rw [←sum_sub_distrib];apply sum_congr rfl;intro k hk
  have e:h-k=(h-1-k)+1:=by simp only [mem_range] at hk;omega
  rw [e,neg_pow (X:ℚ[X]),pow_succ (-1:ℚ[X])];linear_combination C (N h*anti h k)*(-1)^(h-1-k)*(geom_tel (h-1-k))
theorem leg_one (h:ℕ):(leg h).comp 1=(-1)^h:=by
  rw [leg_exp,Polynomial.sum_comp]
  simp only [mul_comp,C_comp,pow_comp,X_comp,one_pow,mul_one,←map_sum,sumA,map_pow,map_neg,map_one]
theorem numerator (h:ℕ)(hh:Odd h):
    (1-X)*Lp h=1+leg h ∧ (1-X)*Rp h=1+leg h:=by
  have ep:(leg h).comp (1-X)= -leg h:=by
    have q:=leg_sym h; rw [hh.neg_one_pow,neg_one_mul] at q;linear_combination q
  rw [poly_l,poly_r,ep,leg_one,hh.neg_one_pow];constructor <;>ring
#print axioms numerator
end
end AdS4CFT3.MellinTwistFourTransform
