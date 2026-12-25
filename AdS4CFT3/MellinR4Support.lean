import AdS4CFT3.MellinR4Barnes
/-! # A derived scalar-only spin selection rule for R⁴, at twists two and four
The finite-derivative contact couples to the nontrivial spin-two conformal
descendant, but to no higher *superprimary* here. Orthogonality follows
from actual Barnes/Mack integration, not a spin-truncated OPE ansatz. -/
namespace AdS4CFT3.MellinR4Support
open Polynomial Finset MellinLegendre MellinAllSpin MellinRisingTransform
open MellinTwistFourTransform MellinTwistFourMoments MellinTwistFourAll MellinR4Barnes
noncomputable section
def form:Slice→Lin
 | .lead=>(-1536/35:ℚ) • ((3:ℚ) • Λ 1 2+(-3:ℚ) • Λ 1 1+L 1)
 | .elastic=>(-256/105:ℚ) • ((119:ℚ) • Λ 1 4+(19:ℚ) • Λ 1 2)
 | .mixed=>(1280/21:ℚ) • ((5:ℚ) • Λ 1 4+Λ 1 2)
theorem row_eval (i:Slice)(n:ℕ):MellinR4Barnes.row i n=form i ((X-1)^n):=by
  rw [MellinR4Barnes.row,←(moments _ _).1];cases i <;>
    simp only [MellinR4Barnes.weights,MellinTwistFour.Zp,φ_scale,φ_add,φ_z,(towers n).1,
      L_C_mul,map_add,Z_add,Λ,form,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      Module.End.pow_apply,Function.iterate_succ_apply',Function.iterate_zero_apply,smul_eq_mul,
      show ∀p:ℚ[X],zL p=Z p from fun p=>rfl] <;>ring
theorem s_zero (n h:ℕ)(hn:0<n)(hh:n≤h):S (n:ℚ) h=0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hh
  induction k with
  | zero=>
    have r:=recur (c:=(n:ℚ)) (by positivity) (n-1)
    have eq:n-1+1=n:=by omega
    rw [eq,Nat.cast_sub (by omega:1≤n)] at r;simp at r
    have hh:((n:ℚ)+(n-1)+1)≠0:=by push_cast;linarith [show (0:ℚ)<n by exact_mod_cast hn]
    simpa using r.resolve_left hh
  | succ k ih=>
    have r:=recur (c:=(n:ℚ)) (by positivity) (n+k);rw [ih (by omega),mul_zero] at r
    exact (mul_eq_zero.mp r).resolve_left (by positivity)
theorem first (j:ℕ)(hj:Even j):N (j+2)*MellinR4Barnes.raw .lead j=form .lead (leg (j+2)):=by
  have eh:Even (j+2):=hj.add (by decide)
  have es:(leg (j+2)).comp (1-X)=leg (j+2):=by simpa [eh.neg_one_pow] using (leg_sym (j+2)).symm
  have a:=apply_proj (j+2) (1-X) (form .lead);rw [es,show -(1-X:ℚ[X])=X-1 by ring] at a
  simpa only [MellinR4Barnes.raw,h,MellinAllSpin.project,row_eval] using a
theorem higher (i:Slice)(hi:i≠.lead)(j:ℕ):
    N (j+3)*MellinR4Barnes.raw i j=form i (Lp (j+3)):=by
  have a:=MellinTwistFourAll.project (j+3) (fun n=>(X-1)^n) (form i)
  cases i <;>first | contradiction | simpa only [MellinR4Barnes.raw,h,Nat.add_one_sub_one,Lp,row_eval] using a
theorem truncate (i:Slice)(j:ℕ)(hj:Even j)(hn:j≠0):MellinR4Barnes.raw i j=0:=by
  have hj2:2≤j:=by obtain ⟨k,hk⟩:=hj;omega
  have zero (n h:ℕ)(hn:0<n)(_hn:n≤h):S (n:ℚ) h=0:=s_zero n h hn _hn
  cases i with
  | lead=>
    let h:=j+2
    have a:S 1 h=0:=by simpa using zero 1 h (by decide) (by dsimp [h];omega)
    have b:S 2 h=0:=by simpa using zero 2 h (by decide) (by dsimp [h];omega)
    have c:S 3 h=0:=by simpa using zero 3 h (by decide) (by dsimp [h];omega)
    have z:L 1 (Z (leg h))=0:=by rw [adj (by norm_num),show (1:ℚ)+1=2 by norm_num];change 1*(S 1 h-S 2 h)=0;rw [a,b];ring
    have z':L 2 (Z (leg h))=0:=by rw [adj (by norm_num),show (2:ℚ)+1=3 by norm_num];change 2*(S 2 h-S 3 h)=0;rw [b,c];ring
    have z2:L 1 (Z (Z (leg h)))=0:=by rw [adj (by norm_num),show (1:ℚ)+1=2 by norm_num,z,z'];ring
    have v:=first j hj
    apply (mul_eq_zero.mp (v.trans ?_)).resolve_left (N_ne _)
    change (-1536/35)*(3*L 1 (Z (Z (leg h)))+-3*L 1 (Z (leg h))+S 1 h)=0
    rw [z2,z,a];ring
  | elastic|mixed=>
    let h:=j+3
    have ho:Odd h:=by obtain ⟨k,hk⟩:=hj;exact ⟨k+1,by dsimp [h];omega⟩
    have hp:=(numerator h ho).1
    have a:S 1 h=0:=by simpa using zero 1 h (by decide) (by dsimp [h];omega)
    have b:S 2 h=0:=by simpa using zero 2 h (by decide) (by dsimp [h];omega)
    have c:S 3 h=0:=by simpa using zero 3 h (by decide) (by dsimp [h];omega)
    have d:S 4 h=0:=by simpa using zero 4 h (by decide) (by dsimp [h];omega)
    have z2:=twice h hp (by norm_num:0<(1:ℚ));have z3:=thrice h hp (by norm_num:0<(1:ℚ));have z3':=thrice h hp (by norm_num:0<(2:ℚ))
    norm_num [a,b,c,d] at z2 z3 z3'
    have z4:L 1 (Z (Z (Z (Z (Lp h)))))=0:=by rw [adj (by norm_num),show (1:ℚ)+1=2 by norm_num,z3,z3'];ring
    first | have v:=higher .elastic (by decide) j;apply (mul_eq_zero.mp (v.trans ?_)).resolve_left (N_ne _)
          | have v:=higher .mixed (by decide) j;apply (mul_eq_zero.mp (v.trans ?_)).resolve_left (N_ne _)
    first | change (-256/105)*(119*L 1 (Z (Z (Z (Z (Lp h)))))+19*L 1 (Z (Z (Lp h))))=0
          | change (1280/21)*(5*L 1 (Z (Z (Z (Z (Lp h)))))+L 1 (Z (Z (Lp h))))=0
    rw [z4,z2];ring
theorem spin_support (i:Slice)(j:ℕ)(hj:Even j):integral i j=if j=0 then (MellinR4Barnes.raw i 0:ℂ) else 0:=by
  rw [measured];split_ifs with e
  · rw [e]
  · rw [truncate i j hj e];simp
#print axioms spin_support
end
end AdS4CFT3.MellinR4Support
