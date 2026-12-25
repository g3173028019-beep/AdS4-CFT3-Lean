import AdS4CFT3.D4FluxProtectedLensEnergy

/-! # The full four-letter polarized scalar sector and its angular multiplication

Rank-one ABJM has two holomorphic A letters and two opposite
orientation B letters, realized by z₀,z₁,conj(z₂),conj(z₃).
No mixed contraction can hit any of their products. Thus multiplying
opposite Hopf momenta remains harmonic as well, but lands in a
higher bidegree at the resulting net flux; it need not be that
flux sector's lowest mode. This is the scalar chiral polynomial
subsector, not the signed superconformal index or its fermions. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolarizedLensRing
open ABJM MvPolynomial Gravity
open scoped ComplexConjugate
structure Word where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
  deriving DecidableEq
def pos (w:Word):ℕ:=w.a+w.b
def neg (w:Word):ℕ:=w.c+w.d
def degree (w:Word):ℕ:=pos w+neg w
def charge (w:Word):ℤ:=(pos w:ℤ)-(neg w:ℤ)
def fuse (u v:Word):Word:=⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def identity:Word:=⟨0,0,0,0⟩
def P (w:Word):MixedPolynomial:=
  X (.inl 0)^w.a*X (.inl 1)^w.b*X (.inr 2)^w.c*X (.inr 3)^w.d
theorem bidegree (w:Word):P w∈biSpace (pos w) (neg w) := by
  have X0:=((isWeightedHomogeneous_X ℂ biWeight (.inl 0)).pow w.a)
  have X1:=((isWeightedHomogeneous_X ℂ biWeight (.inl 1)).pow w.b)
  have X2:=((isWeightedHomogeneous_X ℂ biWeight (.inr 2)).pow w.c)
  have X3:=((isWeightedHomogeneous_X ℂ biWeight (.inr 3)).pow w.d)
  change (P w).IsWeightedHomogeneous biWeight (pos w,neg w)
  simpa [P,biWeight,Prod.mk_add_mk,pos,neg] using ((X0.mul X1).mul X2).mul X3
theorem harmonic (w:Word):mixedTrace (P w)=0 := by
  rw [mixedTrace_apply];apply Finset.sum_eq_zero;intro j _
  by_cases h:j=2 ∨ j=3
  · rcases h with rfl|rfl <;>rw [pderiv_comm] <;>simp [P,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
  · have a:j≠2:=by tauto
    have b:j≠3:=by tauto
    simp [P,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,a,b,Ne.symm a,Ne.symm b]
theorem laplacian (w:Word):flatLaplacian (mixedLift (P w))=0 ∧
    sphereCasimir (mixedLift (P w))=((degree w*(degree w+6):ℕ):AmbientPolynomial)*mixedLift (P w):=
  mixed_sphere_harmonic (bidegree w) (harmonic w)
def flux (k:ℕ) (m:ℤ) (w:Word):Prop:=charge w=(k:ℤ)*m
def allowed (k:ℕ) (w:Word):Prop:=(k:ℤ)∣charge w
theorem flux_add {k:ℕ} {m l:ℤ} {u v:Word} (U:flux k m u) (V:flux k l v):flux k (m+l) (fuse u v) := by
  unfold flux charge pos neg fuse at *;push_cast at *;linear_combination U+V
theorem ambient_product (u v:Word):P (fuse u v)=P u*P v := by simp [P,fuse,pow_add];ring
theorem additive_degree (u v:Word):degree (fuse u v)=degree u+degree v := by simp [degree,pos,neg,fuse];omega
def representative (w:Word):harmonicBiforms (pos w) (neg w):=⟨⟨P w,bidegree w⟩,harmonic w⟩
def descend (k:ℕ) [NeZero k] (w:Word) (h:allowed k w):invariantBiforms k (pos w) (neg w):=
  ⟨representative w,by unfold allowed charge at h;rw [mixed_orbifold_sector,if_pos h];trivial⟩
def angular (k:ℕ) [NeZero k] (w:Word) (h:allowed k w):Lens k→ℂ:=mixedLensRestriction k _ _ (descend k w h)
theorem eval_P (w:Word) (x:C4):mixedEval x (P w)=x 0^w.a*x 1^w.b*conj (x 2)^w.c*conj (x 3)^w.d := by
  simp [P,mixedEval,Complex.star_def]
theorem nonzero (w:Word):P w≠0:=by
  unfold P;exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))) (pow_ne_zero _ (X_ne_zero _))) (pow_ne_zero _ (X_ne_zero _))
theorem lens_nonzero (k:ℕ) [NeZero k] (w:Word) (h:allowed k w):angular k w h≠0 := by
  intro E
  have H:=mixedLensRestriction_injective k (pos w) (neg w) (E.trans (map_zero _).symm)
  exact nonzero w (congrArg (fun t:invariantBiforms k (pos w) (neg w)=>t.val.val.val) H)
theorem phase (w:Word) (q:Circle) (x:C4):mixedEval (q • x) (P w)=(q:ℂ)^charge w*mixedEval x (P w):=
  mixed_hopf_transform (bidegree w) q x
theorem fused_allowed {k:ℕ} {u v:Word} (U:allowed k u) (V:allowed k v):allowed k (fuse u v) := by
  obtain ⟨m,h⟩:=U;obtain ⟨l,g⟩:=V
  exact ⟨m+l,flux_add h g⟩
theorem multiplication {k:ℕ} [NeZero k] {u v:Word} (U:allowed k u) (V:allowed k v) (x:Lens k):
    angular k (fuse u v) (fused_allowed U V) x=angular k u U x*angular k v V x := by
  induction x using Quotient.inductionOn with | _ s=>
    change mixedEval (fun i=>s.val i) (P (fuse u v))=mixedEval _ (P u)*mixedEval _ (P v)
    rw [ambient_product];simp [mixedEval]
theorem as_gauss {k:ℕ} [NeZero k] (w:Word):allowed k w ↔ ∃!m,flux k m w := by
  constructor
  · rintro ⟨m,h⟩;refine ⟨m,h,?_⟩
    intro j g;exact mul_left_cancel₀ (show (k:ℤ)≠0 by exact_mod_cast NeZero.ne k) (g.symm.trans h)
  · rintro ⟨m,h,_⟩;exact ⟨m,h⟩
end AdS4CFT3.D4FluxPolarizedLensRing
#print axioms AdS4CFT3.D4FluxPolarizedLensRing.multiplication
#print axioms AdS4CFT3.D4FluxPolarizedLensRing.laplacian
