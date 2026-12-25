import AdS4CFT3.MellinTwistFourTransform
import AdS4CFT3.MellinTwistFourMoments
/-! # Twist-four gravitational Barnes data at arbitrary even spin
Both crossed projectors obey the same divided-Legendre identity. This gives
an exact finite expression for all spins, before the separate, required
twist-two conformal descendant subtraction. -/
namespace AdS4CFT3.MellinTwistFourAll
open Polynomial Finset MellinAllSpin MellinLegendre MellinRisingTransform MellinQuadrature MellinProjection
open MellinTwistFour MellinTwistFourTransform MellinTwistFourMoments
noncomputable section
def zL:ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun:=Z
  map_add':=Z_add
  map_smul' c p:=by simp only [smul_eq_C_mul,RingHom.id_apply];exact Z_C_mul c p
def Λ (c:ℚ)(n:ℕ):Lin:=(L c).comp (zL^n)
def O:Lin:=(-2/9:ℚ) • Λ 1 3 + (-4/3:ℚ) • Λ 1 2 + (-8/3:ℚ) • Λ 1 1 +
  (2:ℚ) • Λ (1/2) 2 + (8/3:ℚ) • Λ (1/2) 1
def D:Lin:=(-8:ℚ) • Λ 1 2+O
theorem local_rows (n:ℕ):MellinTwistFour.row n=D ((X-1)^n)+O ((-1)^n*geom n):=by
  have m:moment 2 0 (px4 n)=L (1/2) (φ 0 (px4 n))/2:=by rw [(MellinAllSpin.moments _ _).2];ring
  rw [MellinTwistFour.row,←(MellinAllSpin.moments 0 (pk4 n)).1,m]
  have q:φ 0 (MellinTwistFour.left n)=(X-1)^n:=(towers n).1
  simp only [pk4,px4,pair,cc,xx,Zp,φ_scale,φ_add,φ_z,q,φ_right,
    L_C_mul,map_add,Z_add,Λ,O,D,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Module.End.pow_apply,Function.iterate_succ_apply',Function.iterate_zero_apply,smul_eq_mul]
  change _= -8*L 1 (Z (Z ((X-1)^n)))+_+_
  simp only [show ∀p:ℚ[X],zL p=Z p from fun p=>rfl];ring
theorem project (h:ℕ)(f:ℕ→ℚ[X])(M:Lin):
    N h*(∑ k∈range h,anti h k*M (f (h-1-k)))=M (slice h f):=by
  rw [slice,mul_sum,map_sum];apply sum_congr rfl;intro k _
  rw [←smul_eq_C_mul,map_smul];simp only [smul_eq_mul];ring
theorem projected_sum (j:ℕ): N (j+3)*block4 j=D (Lp (j+3))+O (Rp (j+3)):=by
  let h:=j+3
  have E₁:=project h (fun n=>(X-1)^n) D
  have E₂:=project h (fun n=>(-1)^n*geom n) O
  change _=D (slice h (fun n=>(X-1)^n))+O (slice h (fun n=>(-1)^n*geom n))
  rw [←E₁,←E₂,block4];simp only [h,Nat.add_one_sub_one,local_rows,mul_add,sum_add_distrib] <;>ring
theorem evaluate (j:ℕ){p:ℚ[X]}(hp:(1-X)*p=1+leg (j+3)):
    Λ 1 2 p=0 ∧ O p=(11/6)*S (1/2) (j+3)-(3/2)*S (3/2) (j+3):=by
  let h:=j+3
  have a:S 1 h=0:=(ones (j+2)).1
  have b:S 2 h=0:=(ones (j+1)).2
  have c:S 3 h=0:=zero₃ j
  have k:=step h hp (by norm_num:0<(1:ℚ));have k':=twice h hp (by norm_num:0<(1:ℚ))
  have k'':=thrice h hp (by norm_num:0<(1:ℚ))
  have f:=step h hp (by norm_num:0<(1/2:ℚ));have f':=twice h hp (by norm_num:0<(1/2:ℚ))
  norm_num [a,b,c] at k k' k'' f f'
  change L 1 (Z (Z p))=0 ∧
    (-2/9*L 1 (Z (Z (Z p)))+-4/3*L 1 (Z (Z p))+-8/3*L 1 (Z p)+
     2*L (1/2) (Z (Z p))+8/3*L (1/2) (Z p))=11/6*S (1/2) h-3/2*S (3/2) h
  rw [k,k',k'',f,f'];constructor <;>ring
def raw (h:ℚ):ℚ:=22/(3*(2*h+1))+6/((2*h-1)*(2*h+1)*(2*h+3))
theorem all_even (j:ℕ)(hj:Even j):N (j+3)*block4 j=raw ((j:ℚ)+3):=by
  let h:=j+3
  have ho:Odd h:=by obtain ⟨k,hk⟩:=hj;exact ⟨k+1,by dsimp [h];omega⟩
  have r:=numerator h ho
  have u:=evaluate j r.1;have v:=evaluate j r.2
  rw [projected_sum];change -8*Λ 1 2 (Lp h)+O (Lp h)+O (Rp h)=_
  rw [u.1,u.2,v.2,half,half₃];unfold raw;push_cast;simp only [div_mul_eq_div_div];ring
theorem integrated (j:ℕ)(hj:Even j):
    integral4 j=(Real.pi:ℂ)*((raw (j+3)/N (j+3):ℚ):ℂ):=by
  have r:=all_even j hj
  have q:block4 j=raw (j+3)/N (j+3):=(eq_div_iff (N_ne _)).2 (by linear_combination r)
  rw [MellinTwistFour.block,q]
#print axioms integrated
end
end AdS4CFT3.MellinTwistFourAll
