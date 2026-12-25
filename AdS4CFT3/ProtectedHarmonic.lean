import AdS4CFT3.ABJM
/-! A concrete nonzero highest weight in every allowed single-particle
traceless sector. The R-charge comes from the flavor torus on the actual
coordinates, not by declaring the conformal dimension to equal it. -/
noncomputable section
namespace AdS4CFT3.ProtectedHarmonic
open ABJM MvPolynomial
open scoped ComplexConjugate
def primary (p q : ℕ) : MixedPolynomial := X (.inl 0)^p * X (.inr 3)^q

theorem bidegree (p q : ℕ) : primary p q∈biSpace p q := by
  have h:=((isWeightedHomogeneous_X ℂ biWeight (.inl 0)).pow p).mul
    ((isWeightedHomogeneous_X ℂ biWeight (.inr 3)).pow q)
  change (primary p q).IsWeightedHomogeneous biWeight (p,q)
  simpa [primary,biWeight,Prod.mk_add_mk] using h

theorem nonzero (p q : ℕ) : primary p q≠0 :=
  mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))

private theorem hol_diff (p q : ℕ) (j : Fin 4) (hj : j≠0) :
    pderiv (.inl j) (primary p q)=0 := by
  simp [primary,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,hj,Ne.symm hj]

private theorem anti_diff (p q : ℕ) (j : Fin 4) (hj : j≠3) :
    pderiv (.inr j) (primary p q)=0 := by
  simp [primary,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,hj,Ne.symm hj]

theorem traceless (p q : ℕ) : mixedTrace (primary p q)=0 := by
  rw [mixedTrace_apply];apply Finset.sum_eq_zero;intro j _
  by_cases h:j=3
  · subst j;rw [pderiv_comm,hol_diff _ _ _ (by decide),map_zero]
  · rw [anti_diff _ _ _ h,map_zero]

/-- Infinitesimal complexified special-unitary raising generators in the
fundamental plus dual realization. -/
def raiseOp (i j : Fin 4) (P : MixedPolynomial) : MixedPolynomial :=
  X (.inl i)*pderiv (.inl j) P-X (.inr j)*pderiv (.inr i) P

theorem highest (p q : ℕ) (i j : Fin 4) (hij : i<j) : raiseOp i j (primary p q)=0 := by
  have hj : j≠0:=by omega
  have hi : i≠3:=by omega
  simp [raiseOp,hol_diff p q j hj,anti_diff p q i hi]

def harmonic (p q : ℕ) : harmonicBiforms p q :=
  ⟨⟨primary p q,bidegree p q⟩,traceless p q⟩

theorem invariant_iff (k p q : ℕ) [NeZero k] :
    harmonic p q∈invariantBiforms k p q ↔ (k:ℤ)∣((p:ℤ)-q) := by
  rw [mixed_orbifold_sector];split_ifs with h
  · simp [h]
  · have hz : harmonic p q≠0:=fun he=>nonzero p q (congrArg (fun z : harmonicBiforms p q=>z.val.val) he)
    simp [h,hz]

def descended (k p q : ℕ) [NeZero k] (hk : (k:ℤ)∣((p:ℤ)-q)) : invariantBiforms k p q :=
  ⟨harmonic p q,(invariant_iff k p q).mpr hk⟩

/-- This is nonzero even after restricting to the sphere and descending
to the actual geometric lens quotient. -/
theorem nonzero_on_lens (k p q : ℕ) [NeZero k] (hk : (k:ℤ)∣((p:ℤ)-q)) :
    mixedLensRestriction k p q (descended k p q hk)≠0 := by
  intro hz
  have he:=mixedLensRestriction_injective k p q (hz.trans (map_zero _).symm)
  exact nonzero p q (congrArg (fun z : invariantBiforms k p q=>z.val.val.val) he)

theorem eigen (p q : ℕ) : flatLaplacian (mixedLift (primary p q))=0 ∧
    sphereCasimir (mixedLift (primary p q))=(((p+q)*(p+q+6):ℕ):AmbientPolynomial)*mixedLift (primary p q) :=
  mixed_sphere_harmonic (bidegree p q) (traceless p q)

theorem eval_primary (p q : ℕ) (x : C4) :
    mixedEval x (primary p q)=x 0^p*conj (x 3)^q := by simp [mixedEval,primary,Complex.star_def]

/-- Real unitary flavor torus, in the active argument convention. -/
def flow (a : Fin 4→ℝ) (t : ℝ) (x : C4) (i : Fin 4) : ℂ := (Circle.exp (a i*t):ℂ)*x i
def weight (a : Fin 4→ℝ) (p q : ℕ) : ℝ := (p:ℝ)*a 0-(q:ℝ)*a 3

theorem character (a : Fin 4→ℝ) (p q : ℕ) (t : ℝ) (x : C4) :
    mixedEval (flow a t x) (primary p q)=(Circle.exp (weight a p q*t):ℂ)*mixedEval x (primary p q) := by
  have hE:Circle.exp (weight a p q*t)=Circle.exp (a 0*t)^p*((Circle.exp (a 3*t))⁻¹)^q := by
    rw [←Circle.exp_neg,←Circle.exp_natCast_mul,←Circle.exp_natCast_mul,←Circle.exp_add]
    congr 1;unfold weight;ring
  rw [eval_primary,eval_primary,hE];simp only [flow,map_mul,←Circle.coe_inv_eq_conj,mul_pow]
  push_cast;ring

/-- The three simple coroot labels in an SU(4) Dynkin basis. -/
def simple (i : Fin 3) (j : Fin 4) : ℝ := (if j=i.castSucc then 1 else 0)-(if j=i.succ then 1 else 0)

theorem dynkin (p q : ℕ) :
    weight (simple 0) p q=p ∧ weight (simple 1) p q=0 ∧ weight (simple 2) p q=q := by
  norm_num [weight,simple,Fin.ext_iff]

end AdS4CFT3.ProtectedHarmonic
#print axioms AdS4CFT3.ProtectedHarmonic.nonzero_on_lens
#print axioms AdS4CFT3.ProtectedHarmonic.character
