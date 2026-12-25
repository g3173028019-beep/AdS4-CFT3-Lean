import AdS4CFT3.MellinD6MixedReference
/-! # Sharp mixed-DD ambiguity even at the normalized nonzero 11D symbol

The Gamma ratio in the Penedones dictionary (ACR 2107.10274, eq. 2.27)
fixes the p=4 highest Mellin coefficient to 15 times the p=2 value in
the same polarization and Mandelstam orientation. Neither finite-radius
twist-four observable is fixed by this nonzero normalization. -/
namespace AdS4CFT3.MellinD6MixedNormalized
open Real MellinWard MellinR4Vertex MellinD6MixedWard MellinD6MixedSupport
open MellinD6MixedAmbiguity MellinD6MixedReference
noncomputable section
/-- Common p-independent pi factors are suppressed. -/
def pref (d p:ℕ):ℝ:=Gamma ((p:ℝ)-1)/(2^(d+p+3)*Gamma ((2*(d:ℝ)+p-1)/2))
theorem relative:pref 7 2=15*pref 7 4:=by
  have g:Gamma (17/2)=(15/2)*Gamma (15/2):=by
    rw [show (17:ℝ)/2=15/2+1 by norm_num,Gamma_add_one (by norm_num:15/2≠(0:ℝ))]
  have n:Gamma (15/2)≠0:=(Gamma_pos_of_pos (by norm_num:0<(15:ℝ)/2)).ne'
  have t:Gamma 3=2:=by convert! Gamma_nat_eq_factorial 2 using 1 <;>norm_num [Nat.factorial]
  norm_num [pref,t,g];field_simp [n] <;>ring
theorem wilson (C₂ C₄:ℝ)(same:pref 7 2*C₂=pref 7 4*C₄):C₄=15*C₂:=by
  have n:0<pref 7 4:=by
    unfold pref
    apply div_pos (Gamma_pos_of_pos (by norm_num));apply mul_pos (by positivity) (Gamma_pos_of_pos (by norm_num))
  apply mul_left_cancel₀ (a:=pref 7 4) n.ne';rw [relative] at same;linear_combination -same
theorem value (K C₄:ℝ)(same:pref 7 2*(16016*K)=pref 7 4*C₄):C₄=240240*K:=by
  rw [wilson _ _ same];ring
def full (g a b e s t:ℂ):Quad ℂ:=blend g 1 (seven e s t) (family a b e s t)
theorem flat (g a b s t x y z:ℂ):eval (full g a b 0 s t) x y z=
    g*(s*t*(-s-t))*(t*(-s-t)*x+s*t*y+s*(-s-t)*z)^2:=by
  rw [full,ev,MellinD6MixedReference.flat,invisible];ring
theorem homogeneous (g a b w e s t x y z:ℂ):
    eval (full g a b (w*e) (w*s) (w*t)) x y z=w^7*eval (full g a b e s t) x y z:=by
  simp only [full,ev,MellinD6MixedReference.homogeneous,MellinD6MixedAmbiguity.homogeneous];ring
theorem crossing (g a b e s t:ℂ):full g a b e s (6*e-s-t)=swap (full g a b e s t):=by
  simp only [full,MellinD6MixedReference.crossing,MellinD6MixedAmbiguity.crossing];rfl
theorem global (g a b s t v:ℂ)(h:4-s-t≠0)(h':4-s-t+2≠0):
    ward₀ (lift (full g a b 1)) s t v=0 ∧ ward₁ (lift (full g a b 1)) s t v=0:=by
  have eq:lift (full g a b 1)=lin g 1 (lift (seven 1)) (lift (family a b 1)):=by
    funext s t;simp only [lift,full,lin,homogeneous_blend]
  have f:=MellinD6MixedReference.global s t v h h'
  have k:=MellinD6MixedAmbiguity.global a b s t v h h'
  have l:=ward_lin g 1 s t v (lift (seven 1)) (lift (family a b 1))
  rw [eq,l.1,l.2,f.1,f.2,k.1,k.2];simp
theorem unchanged (g a b v:ℂ):on (full g a b 1) v=on (family a b 1) v:=by
  change blend g 1 (on (seven 1) v) (on (family a b 1) v)=_
  rw [blind];cases on (family a b 1) v;simp [blend]
theorem measure_eq (g a b:ℂ)(j:ℕ):measure (full g a b 1) j=measure (family a b 1) j:=by
  have h (n:ℕ):MellinD6MixedSupport.point (full g a b 1) n=MellinD6MixedSupport.point (family a b 1) n:=by
    funext r;rw [MellinD6MixedSupport.point,MellinD6MixedSupport.point,unchanged]
  simp only [MellinD6MixedSupport.measure,h]
theorem exist_normalized (K m₀ m₂:ℝ):∃a b:ℝ,
    (∀s t x y z:ℂ,eval (full (240240*(K:ℂ)) a b 0 s t) x y z=
      240240*(K:ℂ)*(s*t*(-s-t))*(t*(-s-t)*x+s*t*y+s*(-s-t)*z)^2) ∧
    (∀s t u:ℂ,4-s-t≠0→4-s-t+2≠0→ward₀ (lift (full (240240*(K:ℂ)) a b 1)) s t u=0 ∧
                                      ward₁ (lift (full (240240*(K:ℂ)) a b 1)) s t u=0) ∧
    measure (full (240240*(K:ℂ)) a b 1) 0=m₀ ∧ measure (full (240240*(K:ℂ)) a b 1) 2=m₂:=by
  obtain ⟨a,b,_,_,h,k⟩:=independent m₀ m₂
  exact ⟨a,b,flat _ _ _,global _ _ _,(measure_eq _ _ _ _).trans h,(measure_eq _ _ _ _).trans k⟩
#print axioms wilson
#print axioms exist_normalized
end
end AdS4CFT3.MellinD6MixedNormalized
