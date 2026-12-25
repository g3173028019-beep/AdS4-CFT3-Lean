import AdS4CFT3.ABJM

/-! # The polarized one-brane lowest doublet as actual KK wavefunctions

For a fixed signed monopole charge m the binary occupations are not
abstract degeneracies: their representatives are concrete harmonic
polynomials z₀^(p−u) z₁^u or conjugate z₂^(p−u) z₃^u on C⁴,
p=k|m|. They descend to nonzero functions on S⁷/Zₖ, carry Hopf
momentum km, and have the eight-dimensional scalar angular
eigenvalue p(p+6). The lens restrictions are linearly independent.
This is the polarized slice of a scalar harmonic, not a claim that
the two-letter slice exhausts an SO(8) supergravity multiplet. -/
noncomputable section
namespace AdS4CFT3.D4FluxExtremalKKDoublet
open ABJM MvPolynomial
def left (b:Bool):MixedIndex:=if b then .inr 2 else .inl 0
def right (b:Bool):MixedIndex:=if b then .inr 3 else .inl 1
theorem distinct (b:Bool):left b≠right b:=by cases b <;>decide
def ex (b:Bool) (p:ℕ) (u:Fin (p+1)):MixedIndex→₀ℕ:=Finsupp.single (left b) (p-u.val)+Finsupp.single (right b) u.val
def poly (b:Bool) (p:ℕ) (u:Fin (p+1)):MixedPolynomial:=X (left b)^(p-u.val)*X (right b)^u.val
theorem normal (b:Bool) (p:ℕ) (u:Fin (p+1)):poly b p u=monomial (ex b p u) 1 := by
  simp only [poly,ex,X_pow_eq_monomial,monomial_mul,one_mul]
theorem distinguish (b:Bool) (p:ℕ):Function.Injective (ex b p) := by
  intro u v e;apply Fin.ext
  simpa [ex,Finsupp.single_apply,distinct b] using DFunLike.congr_fun e (right b)
theorem coord (b:Bool) (p:ℕ) (g:Fin (p+1)→ℂ) (i:Fin (p+1)):
    (∑u,g u • poly b p u).coeff (ex b p i)=g i := by
  classical
  simp [normal,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,coeff_monomial,(distinguish b p).eq_iff,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem independent (b:Bool) (p:ℕ):LinearIndependent ℂ (poly b p) := by
  apply Fintype.linearIndependent_iff.mpr;intro g H i
  have e:=coord b p g i;rw [H] at e;simpa using e.symm
def hd (b:Bool) (p:ℕ):ℕ:=if b then 0 else p
def ad (b:Bool) (p:ℕ):ℕ:=if b then p else 0
theorem degree (b:Bool) (p:ℕ) (u:Fin (p+1)):poly b p u∈biSpace (hd b p) (ad b p) := by
  have e:=((isWeightedHomogeneous_X ℂ biWeight (left b)).pow (p-u.val)).mul
    ((isWeightedHomogeneous_X ℂ biWeight (right b)).pow u.val)
  change (poly b p u).IsWeightedHomogeneous biWeight _
  have d:p-u.val+u.val=p:=by omega
  cases b <;>simpa [poly,left,right,hd,ad,biWeight,Prod.mk_add_mk,d] using e
theorem traceless (b:Bool) (p:ℕ) (u:Fin (p+1)):mixedTrace (poly b p u)=0 := by
  rw [mixedTrace_apply];apply Finset.sum_eq_zero;intro j _
  cases b with
  | false=>simp [poly,left,right,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
  | true=>rw [pderiv_comm];simp [poly,left,right,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
theorem angular (b:Bool) (p:ℕ) (u:Fin (p+1)):
    flatLaplacian (mixedLift (poly b p u))=0 ∧
      sphereCasimir (mixedLift (poly b p u))=((p*(p+6):ℕ):AmbientPolynomial)*mixedLift (poly b p u) := by
  have h:=mixed_sphere_harmonic (degree b p u) (traceless b p u)
  cases b <;>simpa [hd,ad] using h
def reverse (m:ℤ):Bool:=decide (m<0)
def level (k:ℕ) (m:ℤ):ℕ:=k*m.natAbs
theorem momentum (k:ℕ) (m:ℤ):
    (hd (reverse m) (level k m):ℤ)-(ad (reverse m) (level k m):ℤ)=(k:ℤ)*m := by
  by_cases h:m<0
  · simp [reverse,h,hd,ad,level,Int.natCast_natAbs,abs_of_neg h]
  · simp [reverse,h,hd,ad,level,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
abbrev Mode (k:ℕ) (m:ℤ):=Fin (level k m+1)
abbrev H (k:ℕ) (m:ℤ):=invariantBiforms k (hd (reverse m) (level k m)) (ad (reverse m) (level k m))
def harmonic (k:ℕ) (m:ℤ) (u:Mode k m):harmonicBiforms (hd (reverse m) (level k m)) (ad (reverse m) (level k m)):=
  ⟨⟨poly _ _ u,degree _ _ u⟩,traceless _ _ u⟩
def descended (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m):H k m:=
  ⟨harmonic k m u,by
    change harmonic k m u ∈ invariantBiforms _ _ _
    rw [mixed_orbifold_sector,if_pos (by rw [momentum];exact dvd_mul_right _ _)];trivial⟩
def wave (k:ℕ) [NeZero k] (m:ℤ) (u:Mode k m):Gravity.Lens k→ℂ:=mixedLensRestriction k _ _ (descended k m u)
def forget (k:ℕ) (m:ℤ):H k m→ₗ[ℂ]MixedPolynomial:=
  (biSpace _ _).subtype.comp ((harmonicBiforms _ _).subtype.comp (invariantBiforms _ _ _).subtype)
theorem lens_independent (k:ℕ) [NeZero k] (m:ℤ):LinearIndependent ℂ (wave k m) := by
  apply Fintype.linearIndependent_iff.mpr;intro g Z i
  let a:=hd (reverse m) (level k m)
  let b:=ad (reverse m) (level k m)
  have H0:(∑u:Mode k m,g u • descended k m u)=0:=by
    apply mixedLensRestriction_injective k a b
    simp only [map_sum,map_smul,map_zero]
    exact Z
  have H1: (forget k m) (∑u:Mode k m,g u • descended k m u)=(forget k m) 0:=congrArg (forget k m) H0
  simp only [map_sum,map_smul,map_zero] at H1
  have v (u:Mode k m):forget k m (descended k m u)=poly (reverse m) (level k m) u:=rfl
  simp only [v] at H1
  exact Fintype.linearIndependent_iff.mp (independent (reverse m) (level k m)) g H1 i
theorem hopf (k:ℕ) (m:ℤ) (u:Mode k m) (c:Circle) (x:C4):
    mixedEval (c • x) (poly (reverse m) (level k m) u)=(c:ℂ)^((k:ℤ)*m)*mixedEval x (poly (reverse m) (level k m) u) := by
  rw [←momentum k m];exact mixed_hopf_transform (degree _ _ _) c x
end AdS4CFT3.D4FluxExtremalKKDoublet
#print axioms AdS4CFT3.D4FluxExtremalKKDoublet.lens_independent
#print axioms AdS4CFT3.D4FluxExtremalKKDoublet.angular
