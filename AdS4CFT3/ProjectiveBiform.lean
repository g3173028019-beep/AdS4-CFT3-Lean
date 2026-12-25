import AdS4CFT3.ABJM
/-! Dimension-generic biform Fischer decomposition. Taking n=3 recovers
the four-complex-variable construction; n=2 is the D4 normal bundle's
three-complex-coordinate fiber. Rank is established from surjectivity
of the trace map, not subtraction of labels alone. -/
noncomputable section
namespace AdS4CFT3.ProjectiveBiform
open MvPolynomial Module
open scoped BigOperators
variable (n:ℕ)
abbrev MixedIndex := Sum (Fin (n+1)) (Fin (n+1))
abbrev MixedPolynomial := MvPolynomial (MixedIndex n) ℂ
def biWeight : (MixedIndex n) → ℕ × ℕ := Sum.elim (fun _ => (1,0)) (fun _ => (0,1))
def biSpace (a b : ℕ) := MvPolynomial.weightedHomogeneousSubmodule ℂ (biWeight n) (a,b)
abbrev splitExponent := (Finsupp.sumFinsuppAddEquivProdFinsupp :
  ((MixedIndex n) →₀ ℕ) ≃+ ((Fin (n+1) →₀ ℕ) × (Fin (n+1) →₀ ℕ)))

theorem biWeight_eq (u : (MixedIndex n) →₀ ℕ) :
    Finsupp.weight (biWeight n) u = (((splitExponent n) u).1.degree,((splitExponent n) u).2.degree) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  apply Prod.ext <;> simp [biWeight, Finsupp.degree_eq_sum, splitExponent, Prod.fst_sum, Prod.snd_sum,
    Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.snd_sumFinsuppAddEquivProdFinsupp]

theorem biform_homogeneous {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b) :
    p.IsHomogeneous (a+b) := by
  intro u hu
  have he := h hu
  rw [(biWeight_eq n)] at he
  change (((splitExponent n) u).1.degree,((splitExponent n) u).2.degree) = (a,b) at he
  change Finsupp.weight (fun _ : (MixedIndex n) => (1 : ℕ)) u = _
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simpa [Finsupp.degree_eq_sum, splitExponent] using congrArg₂ (·+·) h₁ h₂

def biExponentEquiv (a b : ℕ) :
    {u : (MixedIndex n) →₀ ℕ // Finsupp.weight (biWeight n) u = (a,b)} ≃ Sym (Fin (n+1)) a × Sym (Fin (n+1)) b := by
  let A := Sym.equivNatSum (Fin (n+1)) a
  let B := Sym.equivNatSum (Fin (n+1)) b
  refine { toFun := fun u => (A.symm ⟨((splitExponent n) u.val).1,?_⟩, B.symm ⟨((splitExponent n) u.val).2,?_⟩)
           invFun := fun s => ⟨(splitExponent n).symm ((A s.1).val,(B s.2).val),?_⟩
           left_inv := ?_, right_inv := ?_ }
  · exact congrArg Prod.fst (((biWeight_eq n) u.val).symm.trans u.property)
  · exact congrArg Prod.snd (((biWeight_eq n) u.val).symm.trans u.property)
  · rw [(biWeight_eq n), AddEquiv.apply_symm_apply]
    exact Prod.ext (A s.1).property (B s.2).property
  · intro u
    apply Subtype.ext
    simp
  · rintro ⟨x,y⟩
    apply Prod.ext <;> simp

noncomputable instance biSpace_finite (a b : ℕ) : Module.Finite ℂ ((biSpace n) a b) := by
  classical
  let S := {u : (MixedIndex n) →₀ ℕ | Finsupp.weight (biWeight n) u = (a,b)}
  letI : Fintype S := Fintype.ofEquiv _ ((biExponentEquiv n) a b).symm
  unfold biSpace
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ S)

theorem biform_dimension (a b : ℕ) :
    Module.finrank ℂ ((biSpace n) a b) = (a+n).choose n * (b+n).choose n := by
  classical
  let S := {u : (MixedIndex n) →₀ ℕ | Finsupp.weight (biWeight n) u = (a,b)}
  letI : Fintype S := Fintype.ofEquiv _ ((biExponentEquiv n) a b).symm
  unfold biSpace
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) = _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ S),
    Fintype.card_congr (show S ≃ Sym (Fin (n+1)) a × Sym (Fin (n+1)) b from (biExponentEquiv n) a b), Fintype.card_prod]
  have h (d : ℕ) : Fintype.card (Sym (Fin (n+1)) d) = (d+n).choose n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, show (n+1)+d-1=d+n by omega]
    simpa using (Nat.choose_symm (n := d+n) (k := d) (by omega)).symm
  rw [h,h]

/-- Complex radial trace factor Σ zᵢwᵢ, with wᵢ representing z̄ᵢ. -/
def mixedRadius : (MixedPolynomial n) :=
  ∑ i : Fin (n+1), MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)

/-- The actual holomorphic-antiholomorphic trace operator Σ ∂zᵢ∂wᵢ. The
    eight-real-variable Laplacian uses four times this normalization. -/
def mixedTrace : (MixedPolynomial n) →ₗ[ℂ] (MixedPolynomial n) :=
  ∑ i : Fin (n+1), (MvPolynomial.pderiv (.inl i)).toLinearMap.comp (MvPolynomial.pderiv (.inr i)).toLinearMap

theorem mixedTrace_apply (p : (MixedPolynomial n)) :
    (mixedTrace n) p = ∑ i : Fin (n+1), MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) p) := by
  simp [mixedTrace, LinearMap.sum_apply]

theorem pderiv_mixedRadius (i : Fin (n+1)) :
    MvPolynomial.pderiv (.inl i) (mixedRadius n) = MvPolynomial.X (.inr i) ∧
    MvPolynomial.pderiv (.inr i) (mixedRadius n) = MvPolynomial.X (.inl i) := by
  constructor <;> simp [mixedRadius, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq]

/-- Fischer's commutator in n+1 complex coordinates. The trace of r²p is
    r² times the trace plus (a+b+(n+1))p; the numerical curvature/trace shift is
    proved from the differential operators and Euler's identity. -/
theorem biform_fischer_commutator {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b) :
    (mixedTrace n) ((mixedRadius n)*p) = (mixedRadius n)*(mixedTrace n) p + ((a+b+(n+1) : ℕ) : (MixedPolynomial n))*p := by
  have hi (i : Fin (n+1)) : MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) ((mixedRadius n)*p)) =
      p + MvPolynomial.X (.inl i) * MvPolynomial.pderiv (.inl i) p +
      MvPolynomial.X (.inr i) * MvPolynomial.pderiv (.inr i) p +
      (mixedRadius n) * MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) p) := by
    simp only [MvPolynomial.pderiv_mul, ((pderiv_mixedRadius n) i).1, ((pderiv_mixedRadius n) i).2,
      map_add, MvPolynomial.pderiv_X_self, one_mul, add_assoc]
  have euler := ((biform_homogeneous n) h).sum_X_mul_pderiv
  rw [Fintype.sum_sum_type] at euler
  rw [(mixedTrace_apply n), (mixedTrace_apply n)]
  simp_rw [hi, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [show (∑ _ : Fin (n+1), p) = (n+1) • p by simp]
  rw [nsmul_eq_mul] at euler
  push_cast at euler
  push_cast
  rw [nsmul_eq_mul]
  push_cast
  linear_combination euler

theorem mixedRadius_mem : (mixedRadius n) ∈ (biSpace n) 1 1 := by
  apply ((biSpace n) 1 1).sum_mem
  intro i _
  exact (MvPolynomial.isWeightedHomogeneous_X ℂ (biWeight n) (.inl i)).mul
    (MvPolynomial.isWeightedHomogeneous_X ℂ (biWeight n) (.inr i))

theorem mixed_raise_mem {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b) :
    (mixedRadius n)*p ∈ (biSpace n) (a+1) (b+1) := by
  have hR : (mixedRadius n).IsWeightedHomogeneous (biWeight n) (1,1) := (mixedRadius_mem n)
  have hP : p.IsWeightedHomogeneous (biWeight n) (a,b) := h
  simpa [biSpace, MvPolynomial.mem_weightedHomogeneousSubmodule, add_comm] using hR.mul hP

theorem mixed_lower_mem {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) (a+1) (b+1)) :
    (mixedTrace n) p ∈ (biSpace n) a b := by
  rw [(mixedTrace_apply n)]
  apply ((biSpace n) a b).sum_mem
  intro i _
  have hP : p.IsWeightedHomogeneous (biWeight n) (a+1,b+1) := h
  have hw : (MvPolynomial.pderiv (.inr i) p).IsWeightedHomogeneous (biWeight n) (a+1,b) :=
    hP.pderiv (by simp [biWeight])
  exact hw.pderiv (by simp [biWeight])

/-- Pure holomorphic or pure antiholomorphic degree has no traces. -/
theorem mixed_axis_trace_zero {a b : ℕ} {p : (MixedPolynomial n)} (h : p ∈ (biSpace n) a b)
    (zeroDegree : a = 0 ∨ b = 0) : (mixedTrace n) p = 0 := by
  classical
  rw [(mixedTrace_apply n)]
  apply Finset.sum_eq_zero
  intro i _
  apply MvPolynomial.ext
  intro u
  simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
  have hz : p.coeff ((u+Finsupp.single (.inl i) 1)+Finsupp.single (.inr i) 1) = 0 := by
    by_contra hn
    have he := h hn
    simp only [map_add, Finsupp.weight_single, one_smul] at he
    rcases zeroDegree with rfl | rfl
    · have hf := congrArg Prod.fst he
      change ((Finsupp.weight (biWeight n) u).1 + 1) + 0 = 0 at hf
      omega
    · have hf := congrArg Prod.snd he
      change ((Finsupp.weight (biWeight n) u).2 + 0) + 1 = 0 at hf
      omega
  simp [hz]

/-- Positivity without appealing to any analytic realization of the Fischer
    pairing. Commuting the lowering operator through the radial raising
    operator increases the shift; induction ends at the traceless axes. -/
theorem biform_fischer_injective (a b j : ℕ) (p : (MixedPolynomial n)) (h : p ∈ (biSpace n) a b)
    (hz : (mixedTrace n) ((mixedRadius n)*p) + j • p = 0) : p = 0 := by
  induction a generalizing b j p with
  | zero =>
    rw [(biform_fischer_commutator n) h, (mixed_axis_trace_zero n) h (Or.inl rfl), mul_zero, zero_add,
      nsmul_eq_mul, ← add_mul] at hz
    apply (mul_eq_zero.mp hz).resolve_left
    norm_cast
    omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [(biform_fischer_commutator n) h, (mixed_axis_trace_zero n) h (Or.inr rfl), mul_zero, zero_add,
        nsmul_eq_mul, ← add_mul] at hz
      apply (mul_eq_zero.mp hz).resolve_left
      norm_cast
      omega
    | succ b =>
      let q := (mixedTrace n) p
      let m := (a+1)+(b+1)+(n+1)
      have hm : (mixedRadius n)*q + (m+j) • p = 0 := by
        rw [(biform_fischer_commutator n) h, ← nsmul_eq_mul] at hz
        simpa only [m, q, add_nsmul, add_assoc] using hz
      have hn : (mixedTrace n) ((mixedRadius n)*q) + (m+j) • q = 0 := by
        simpa only [map_add, map_nsmul, map_zero, q] using congrArg (mixedTrace n) hm
      have hq : q = 0 := ih b (m+j) q ((mixed_lower_mem n) h) hn
      rw [hq,mul_zero,zero_add,nsmul_eq_mul] at hm
      apply (mul_eq_zero.mp hm).resolve_left
      dsimp [m]
      positivity

def mixedRaise (a b : ℕ) : (biSpace n) a b →ₗ[ℂ] (biSpace n) (a+1) (b+1) :=
  ((LinearMap.mulLeft ℂ (mixedRadius n)).comp ((biSpace n) a b).subtype).codRestrict _
    (fun p => (mixed_raise_mem n) p.property)

def mixedLower (a b : ℕ) : (biSpace n) (a+1) (b+1) →ₗ[ℂ] (biSpace n) a b :=
  ((mixedTrace n).comp ((biSpace n) (a+1) (b+1)).subtype).codRestrict _ (fun p => (mixed_lower_mem n) p.property)

/-- The trace contraction onto the preceding bidegree is surjective; a count
    obtained by formal subtraction alone would not justify this. -/
theorem mixedTrace_surjective (a b : ℕ) : Function.Surjective ((mixedLower n) a b) := by
  let F := ((mixedLower n) a b).comp ((mixedRaise n) a b)
  have hi : Function.Injective F := by
    intro x y h
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hh : F (x-y) = 0 := by rw [map_sub,h,sub_self]
    apply (biform_fischer_injective n) a b 0 (x-y).val (x-y).property
    rw [zero_nsmul,add_zero]
    have hs := congrArg Subtype.val hh
    change (mixedTrace n) ((mixedRadius n) * (x-y).val) = 0 at hs
    exact hs
  have hs : Function.Surjective F := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi
  exact fun y => by obtain ⟨x,hx⟩ := hs y; exact ⟨(mixedRaise n) a b x,hx⟩


theorem fischer_split {a b : ℕ} {p : (MixedPolynomial n)} (hp : p ∈ (biSpace n) (a+1) (b+1)) :
    ∃ q ∈ (biSpace n) a b, (mixedTrace n) (p-(mixedRadius n)*q)=0 := by
  let F := ((mixedLower n) a b).comp ((mixedRaise n) a b)
  have hi : Function.Injective F := by
    intro x y h; apply sub_eq_zero.mp;apply Subtype.ext
    apply (biform_fischer_injective n) a b 0 (x-y).val (x-y).property
    rw [zero_nsmul,add_zero]
    have hz : F (x-y)=0 := by rw [map_sub,h,sub_self]
    exact congrArg Subtype.val hz
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi
  obtain ⟨q,hq⟩ := hs (((mixedLower n) a b) ⟨p,hp⟩)
  exact ⟨q.val,q.property,by rw [map_sub,←show (mixedTrace n) ((mixedRadius n)*q.val)=(mixedTrace n) p from congrArg Subtype.val hq,sub_self]⟩

def harmonicBiforms (a b : ℕ) : Submodule ℂ ((biSpace n) a b) :=
  LinearMap.ker ((mixedTrace n).comp ((biSpace n) a b).subtype)
theorem dim_succ (a b:ℕ):Module.finrank ℂ ((harmonicBiforms n) (a+1) (b+1))=
  (a+1+n).choose n*(b+1+n).choose n-(a+n).choose n*(b+n).choose n:=by
  have e:(harmonicBiforms n) (a+1) (b+1)=LinearMap.ker ((mixedLower n) a b):=by
    ext p;change (mixedTrace n) p.val = 0 ↔ ((mixedLower n) a b) p = 0;exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  rw [e];have h:=((mixedLower n) a b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((mixedTrace_surjective n) a b),finrank_top,(biform_dimension n),(biform_dimension n)] at h
  omega
theorem dim_zero (a:ℕ):Module.finrank ℂ ((harmonicBiforms n) a 0)=(a+n).choose n:=by
  have e:(harmonicBiforms n) a 0=⊤:=top_unique (fun v _=>(mixed_axis_trace_zero n) v.property (Or.inr rfl))
  rw [e,finrank_top,(biform_dimension n)];simp

end AdS4CFT3.ProjectiveBiform
#print axioms AdS4CFT3.ProjectiveBiform.fischer_split
#print axioms AdS4CFT3.ProjectiveBiform.dim_succ
#print axioms AdS4CFT3.ProjectiveBiform.dim_zero
