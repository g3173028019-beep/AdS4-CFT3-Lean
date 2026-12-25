import AdS4CFT3.MellinD6Tree
/-! # All leading-twist spins of the finite-radius D⁶R⁴ tree
The projected degree-four Mack polynomial contributes only to spin zero
and spin two superprimaries. Compactly, the shifted Legendre transform
kills L_m Z^n for m+n below the spin of the corresponding descendant. -/
namespace AdS4CFT3.MellinD6Spectrum
open Polynomial Finset MellinQuadrature MellinProjection MellinLegendre MellinAllSpin
open MellinRisingTransform MellinTwistFourTransform MellinTwistFourMoments MellinTwistFourAll
open MellinD6Tree
noncomputable section
def form:Lin:=(68157440/3:ℚ) • L 1 +(-94535680:ℚ) • Λ 1 1+
  (160481280:ℚ) • Λ 1 2+(-131891200:ℚ) • Λ 1 3+(65945600:ℚ) • Λ 1 4
theorem row_eq (n:ℕ):MellinD6Tree.row n=form ((X-1)^n):=by
  rw [MellinD6Tree.row,←(moments _ _).1]
  simp only [ws,MellinTwistFour.Zp,φ_scale,φ_add,φ_z,(towers n).1,
    L_C_mul,map_add,Z_add,Λ,form,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Module.End.pow_apply,Function.iterate_succ_apply',Function.iterate_zero_apply,smul_eq_mul,
    show ∀p:ℚ[X],zL p=Z p from fun p=>rfl];ring
theorem moment (j:ℕ)(hj:Even j):N (j+2)*MellinD6Tree.raw j=form (leg (j+2)):=by
  have eh:Even (j+2):=hj.add (by decide)
  have es:(leg (j+2)).comp (1-X)=leg (j+2):=by simpa [eh.neg_one_pow] using (leg_sym (j+2)).symm
  have a:=apply_proj (j+2) (1-X) form;rw [es,show -(1-X:ℚ[X])=X-1 by ring] at a
  simpa only [MellinD6Tree.raw,MellinAllSpin.project,row_eq] using a
theorem vanish (degree h m:ℕ)(hm:0<m)(hbd:m+degree≤h):
    Λ (m:ℚ) degree (leg h)=0:=by
  induction degree generalizing m with
  | zero=>simpa [Λ,S] using MellinR4Support.s_zero m h hm (by omega)
  | succ n ih=>
    change L (m:ℚ) ((zL^(n+1)) (leg h))=0
    rw [pow_succ'];change L (m:ℚ) (Z ((zL^n) (leg h)))=0
    rw [adj (by exact_mod_cast hm)]
    have a:=ih m hm (by omega);have b:=ih (m+1) (by omega) (by omega)
    change L (m:ℚ) ((zL^n) (leg h))=0 at a
    change L ((m+1:ℕ):ℚ) ((zL^n) (leg h))=0 at b
    push_cast at b;rw [a,b];ring
theorem truncate {j:ℕ}(hj:Even j)(h:4≤j):MellinD6Tree.raw j=0:=by
  have a:=moment j hj
  have z (n:ℕ)(hn:n≤4):Λ 1 n (leg (j+2))=0:=by convert! vanish n (j+2) 1 (by decide) (by omega) using 1
  have u:L 1 (leg (j+2))=0:=by simpa [Λ] using z 0 (by decide)
  apply (mul_eq_zero.mp (a.trans ?_)).resolve_left (N_ne _)
  simp only [form,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,u,z 1 (by decide),z 2 (by decide),z 3 (by decide),z 4 (by decide)];ring
def shift (j:ℕ):ℚ:=if j=0 then 1433600/3 else if j=2 then 43524096 else 0
theorem all_spins (j:ℕ)(hj:Even j):MellinLongSpectrum.conversion j*(shift j:ℝ)=(MellinD6Tree.raw j:ℝ):=by
  by_cases a:j=0
  · subst j;rw [MellinLongSpectrum.norm,low.1];norm_num [shift,N,Nat.choose]
  by_cases b:j=2
  · subst j;rw [MellinLongSpectrum.norm,low.2];norm_num [shift,N,Nat.choose]
  have h:4≤j:=by obtain ⟨k,hk⟩:=hj;omega
  simp [shift,a,b,truncate hj h]
theorem measured_unique (j:ℕ)(hj:Even j)(γ:ℝ)(h:MellinLongSpectrum.conversion j*γ=(MellinD6Tree.raw j:ℝ)):γ=shift j:=by
  have c:0<MellinLongSpectrum.conversion j:=by
    rw [MellinLongSpectrum.norm];have q:0<N (j+2):=by unfold N;exact_mod_cast Nat.choose_pos (show j+2≤2*(j+2) by omega)
    have u:0<(N (j+2):ℝ):=by exact_mod_cast q
    positivity
  exact mul_left_cancel₀ c.ne' (h.trans (all_spins j hj).symm)
#print axioms measured_unique
end
end AdS4CFT3.MellinD6Spectrum
