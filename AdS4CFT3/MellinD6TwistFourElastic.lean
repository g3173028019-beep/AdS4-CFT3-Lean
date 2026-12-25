import AdS4CFT3.MellinD6TwistFourTree
/-! # Twist-four elastic D⁶R⁴ measurement with the twist-two descendants removed -/
namespace AdS4CFT3.MellinD6TwistFourElastic
open Polynomial Finset MellinQuadrature MellinProjection MellinLegendre MellinAllSpin
open MellinRisingTransform MellinTwistFourTransform MellinTwistFourMoments MellinTwistFourAll
open MellinD6TwistFourTree MellinTwistFourOPE
noncomputable section
def form:Lin:=(792002560/27:ℚ) • Λ 1 2+(7502888960/27:ℚ) • Λ 1 4+(183500800:ℚ) • Λ 1 6
theorem row_eq (n:ℕ):MellinD6TwistFourTree.row n=form ((X-1)^n):=by
  rw [MellinD6TwistFourTree.row,←(moments _ _).1]
  simp only [ws,M,MellinTwistFour.Zp,φ_scale,φ_add,φ_z,(towers n).1,
    L_C_mul,map_add,Z_add,Λ,form,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Module.End.pow_apply,Function.iterate_succ_apply',Function.iterate_zero_apply,smul_eq_mul,
    show ∀p:ℚ[X],zL p=Z p from fun p=>rfl];ring
theorem projected (j:ℕ):N (j+3)*MellinD6TwistFourTree.raw j=form (Lp (j+3)):=by
  have a:=MellinTwistFourAll.project (j+3) (fun n=>(X-1)^n) form
  simpa only [MellinD6TwistFourTree.raw,Lp,row_eq,Nat.add_one_sub_one] using a
theorem vanish (n h m:ℕ)(ho:Odd h)(hm:0<m)(bound:m+n+1≤h):
    Λ (m:ℚ) (n+2) (Lp h)=0:=by
  induction n generalizing m with
  | zero=>
    change L (m:ℚ) (Z (Z (Lp h)))=0
    rw [twice h (numerator h ho).1 (by exact_mod_cast hm),
      MellinR4Support.s_zero m h hm (by omega),
      ←Nat.cast_add_one, MellinR4Support.s_zero (m+1) h (by omega) (by omega)];ring
  | succ n ih=>
    change L (m:ℚ) ((zL^((n+2)+1)) (Lp h))=0
    rw [pow_succ'];change L (m:ℚ) (Z ((zL^(n+2)) (Lp h)))=0
    rw [adj (by exact_mod_cast hm)]
    have a:=ih m hm (by omega);have b:=ih (m+1) (by omega) (by omega)
    change L (m:ℚ) ((zL^(n+2)) (Lp h))=0 at a
    change L ((m+1:ℕ):ℚ) ((zL^(n+2)) (Lp h))=0 at b
    push_cast at b;rw [a,b];ring
theorem truncate {j:ℕ}(hj:Even j)(h:4≤j):MellinD6TwistFourTree.raw j=0:=by
  have o:Odd (j+3):=by obtain ⟨n,hn⟩:=hj;exact ⟨n+1,by omega⟩
  have z (n:ℕ)(hn:n≤4):Λ 1 (n+2) (Lp (j+3))=0:=by convert! vanish n (j+3) 1 o (by decide) (by omega) using 1
  apply (mul_eq_zero.mp ((projected j).trans ?_)).resolve_left (N_ne _)
  simp only [form,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,z 0 (by decide),z 2 (by decide),z 4 (by decide)];ring
def diag (j:ℕ):ℚ:=if j=0 then -2181038080/11 else if j=2 then 142807662592/15 else 0
theorem matched (j:ℕ)(hj:Even j):
    MellinD6TwistFourTree.raw j=w j*diag j+d j*MellinD6Spectrum.shift j-e j*MellinD6Spectrum.shift (j+2):=by
  by_cases a:j=0
  · subst j;rw [low.1];norm_num [w,d,e,diag,MellinD6Spectrum.shift,a2,hf,Nat.doubleFactorial,Nat.factorial]
  by_cases b:j=2
  · subst j;rw [low.2];norm_num [w,d,e,diag,MellinD6Spectrum.shift,a2,hf,Nat.doubleFactorial,Nat.factorial]
  have h:4≤j:=by obtain ⟨k,hk⟩:=hj;omega
  have n:j+2≠0:=by omega
  have n':j+2≠2:=by omega
  simp [truncate hj h,diag,MellinD6Spectrum.shift,a,b,n,n']
theorem averages:diag 0/a4 0= -536739840 ∧ diag 2/a4 2=6543753216:=by
  norm_num [diag,a4,hf,Nat.doubleFactorial,Nat.factorial]
#print axioms matched
#print axioms averages
end
end AdS4CFT3.MellinD6TwistFourElastic
