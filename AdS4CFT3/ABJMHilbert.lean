import AdS4CFT3.ABJM

/-! # Finite-rank ABJM holomorphic vacuum Hilbert functions
We count honest invariant homogeneous polynomials on the classical diagonal
vacuum. The quantum chiral ring, including monopole multiplication in an
interacting SCFT, is not defined by this count. -/

namespace AdS4CFT3.ABJM.Hilbert
noncomputable section

abbrev Slot (n : ℕ) := Fin n × Fin 4
abbrev Polys (n : ℕ) := MvPolynomial (Slot n) ℂ
abbrev Exp (n : ℕ) := Slot n →₀ ℕ
abbrev Row := Fin 4 → ℕ
def row {n : ℕ} (e : Exp n) (i : Fin n) : Row := fun a => e (i,a)
def rowWeight (x : Row) := ∑ a, x a
def labels {n : ℕ} (e : Exp n) : Sym Row n := forgetOrdering (row e)
def phaseFactor {n : ℕ} (z : Fin n → ℂ) (e : Exp n) : ℂ := ∏ i, (z i) ^ (rowWeight (row e i))

/-- Diagonal pullback on monomial coefficients by independent phase
    rotations on the n ordered branes. -/
def phaseScale {n : ℕ} (z : Fin n → ℂ) (p : Polys n) : Polys n :=
  ∑ e ∈ p.support, MvPolynomial.monomial e (phaseFactor z e * p.coeff e)

theorem phaseScale_coeff {n : ℕ} (z : Fin n → ℂ) (p : Polys n) (e : Exp n) :
    (phaseScale z p).coeff e = phaseFactor z e * p.coeff e := by
  classical
  by_cases h : e ∈ p.support
  · simp [phaseScale,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h]
  · have hz := MvPolynomial.notMem_support_iff.mp h
    simp [phaseScale,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h,hz]

theorem phaseScale_eval {n : ℕ} (z : Fin n → ℂ) (x : Slot n → ℂ) (p : Polys n) :
    MvPolynomial.eval x (phaseScale z p) = MvPolynomial.eval (fun u => z u.1 * x u) p := by
  classical
  rw [phaseScale,map_sum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro e _
  simp only [MvPolynomial.eval_monomial,Finsupp.prod_fintype e (fun u m => x u ^ m) (fun _ => pow_zero _),mul_pow,
    Finset.prod_mul_distrib]
  have hf : (∏ u : Slot n, z u.1 ^ e u) = phaseFactor z e := by
    simp [phaseFactor,rowWeight,row,Fintype.prod_prod_type,Finset.prod_pow_eq_pow_sum]
  rw [hf]; ring

/-- The gauge test is per brane, not on the total degree alone. -/
theorem independent_phase_selection (n k : ℕ) [NeZero k] (p : Polys n) :
    (∀ (g : Fin n → residual k) (x : Slot n → ℂ),
      MvPolynomial.eval (fun u => ((g u.1 : Circle):ℂ)*x u) p = MvPolynomial.eval x p) ↔
    ∀ e, p.coeff e ≠ 0 → ∀ i, k ∣ rowWeight (row e i) := by
  classical
  constructor
  · intro h e he i
    apply (residual_character_trivial_iff k _).mp
    intro t
    let g : Fin n → residual k := fun j => if j=i then t else 1
    have hp : phaseScale (fun j => ((g j:Circle):ℂ)) p = p :=
      MvPolynomial.funext fun x => (phaseScale_eval _ x p).trans (h g x)
    have hh := congrArg (fun q : Polys n => q.coeff e) hp
    change (phaseScale (fun j => ((g j:Circle):ℂ)) p).coeff e = p.coeff e at hh
    rw [phaseScale_coeff] at hh
    have hf : phaseFactor (fun j => ((g j:Circle):ℂ)) e = ((t:Circle):ℂ)^(rowWeight (row e i)) := by
      unfold phaseFactor
      rw [Finset.prod_eq_single i]
      · simp [g]
      · intro j _ hj; simp [g,hj]
      · simp
    rw [hf] at hh
    exact mul_right_cancel₀ he (hh.trans (one_mul _).symm)
  · intro h g x
    have hp : phaseScale (fun j => ((g j:Circle):ℂ)) p = p := by
      apply MvPolynomial.ext
      intro e
      rw [phaseScale_coeff]
      by_cases he : p.coeff e = 0
      · simp [he]
      · have hf : phaseFactor (fun j => ((g j:Circle):ℂ)) e = 1 :=
          Finset.prod_eq_one fun i _ => (residual_character_trivial_iff k _).mpr (h e he i) (g i)
        rw [hf,one_mul]
    exact (phaseScale_eval (fun j => ((g j:Circle):ℂ)) x p).symm.trans (congrArg (MvPolynomial.eval x) hp)

def slotPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Slot n) :=
  π.prodCongr (Equiv.refl (Fin 4))

theorem perm_rows {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Exp n) (i : Fin n) :
    row (e.mapDomain (slotPerm π)) i = row e (π.symm i) := by
  funext a
  exact Finsupp.mapDomain_equiv_apply e (i,a)

theorem labels_eq_iff {n : ℕ} (e f : Exp n) :
    labels e = labels f ↔ ∃ π : Equiv.Perm (Fin n), e.mapDomain (slotPerm π) = f := by
  change forgetOrdering (row e) = forgetOrdering (row f) ↔ _
  rw [forgetOrdering_eq_iff]
  constructor
  · rintro ⟨π,h⟩; refine ⟨π,?_⟩
    ext u
    rcases u with ⟨i,a⟩
    have eq := congrFun ((perm_rows π e i).trans (h (π.symm i))) a
    simpa [row] using eq
  · rintro ⟨π,rfl⟩; exact ⟨π,fun i => by rw [perm_rows,π.symm_apply_apply]⟩

/-- Ordinary S_N symmetry of the evaluation function is exactly constancy
    of its coefficients on unordered multisets of row exponents. -/
theorem permutation_selection (n : ℕ) (p : Polys n) :
    (∀ (π : Equiv.Perm (Fin n)) (x : Slot n → ℂ),
      MvPolynomial.eval (x ∘ slotPerm π) p = MvPolynomial.eval x p) ↔
    ∀ e f, labels e = labels f → p.coeff e = p.coeff f := by
  constructor
  · intro h e f he
    obtain ⟨π,rfl⟩ := (labels_eq_iff e f).mp he
    have hp : MvPolynomial.rename (slotPerm π) p = p := MvPolynomial.funext fun x =>
      (MvPolynomial.eval_rename ..).trans (h π x)
    exact (MvPolynomial.coeff_rename_mapDomain _ (slotPerm π).injective p e).symm.trans
      (congrArg (fun q : Polys n => q.coeff (e.mapDomain (slotPerm π))) hp)
  · intro h π x
    have hp : MvPolynomial.rename (slotPerm π) p = p := by
      apply MvPolynomial.ext; intro e
      let f := e.mapDomain (slotPerm π).symm
      have hf : f.mapDomain (slotPerm π) = e := by
        ext u
        simp [f,Finsupp.mapDomain_equiv_apply]
      rw [← hf, MvPolynomial.coeff_rename_mapDomain _ (slotPerm π).injective]
      exact h _ _ ((labels_eq_iff _ _).mpr ⟨π,rfl⟩)
    exact (MvPolynomial.eval_rename ..).symm.trans (congrArg (MvPolynomial.eval x) hp)


def Allowed {n : ℕ} (k d : ℕ) (e : Exp n) : Prop :=
  e.degree = d ∧ ∀ i, k ∣ rowWeight (row e i)

abbrev Good (n k d : ℕ) := { e : Exp n // Allowed k d e }
abbrev Patterns (n k d : ℕ) := Set.range (fun e : Good n k d => labels e.val)

noncomputable instance goodFintype (n k d : ℕ) : Fintype (Good n k d) := by
  letI : Fintype {e : Exp n // e.degree = d} := Fintype.ofEquiv _ (Sym.equivNatSum (Slot n) d)
  exact Fintype.ofInjective (fun e : Good n k d => (⟨e.val,e.property.1⟩ : {e : Exp n // e.degree=d}))
    (fun a b h => Subtype.ext (congrArg (fun t : {e : Exp n // e.degree=d} => t.val) h))

def pattern {n k d : ℕ} (e : Good n k d) : Patterns n k d := ⟨labels e.val,⟨e,rfl⟩⟩

theorem pattern_surjective (n k d : ℕ) : Function.Surjective (pattern (n:=n) (k:=k) (d:=d)) := by
  rintro ⟨L,e,he⟩; exact ⟨e,Subtype.ext he⟩

noncomputable instance patternFintype (n k d : ℕ) : Fintype (Patterns n k d) :=
  Fintype.ofSurjective _ (pattern_surjective n k d)

theorem sum_row_weights {n : ℕ} (e : Exp n) : ∑ i, rowWeight (row e i) = e.degree := by
  simp [Finsupp.degree_eq_sum,Fintype.sum_prod_type,rowWeight,row]

theorem allowed_labels {n k d : ℕ} {e f : Exp n} (h : labels e = labels f) :
    Allowed k d e ↔ Allowed k d f := by
  change forgetOrdering (row e) = forgetOrdering (row f) at h
  obtain ⟨π,hπ⟩ := (forgetOrdering_eq_iff _ _).mp h
  have hd : e.degree = f.degree := by
    rw [← sum_row_weights,← sum_row_weights]
    simp_rw [hπ]
    exact Equiv.sum_comp π (fun i => rowWeight (row f i))
  constructor
  · rintro ⟨he,hm⟩
    refine ⟨hd.symm.trans he,fun i => ?_⟩
    simpa [hπ] using hm (π.symm i)
  · rintro ⟨he,hm⟩
    exact ⟨hd.trans he,fun i => by rw [hπ]; exact hm _⟩

/-- An orbit table synthesizes a genuine finite polynomial, with each
    admissible *ordered* monomial included once, even at a nontrivial
    permutation stabilizer. -/
def orbitSynthesis (n k d : ℕ) : (Patterns n k d → ℂ) →ₗ[ℂ] Polys n where
  toFun F := ∑ e : Good n k d, MvPolynomial.monomial e.val (F (pattern e))
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by
    intro r F
    simp only [Pi.smul_apply,Finset.smul_sum,map_smul,RingHom.id_apply]

theorem coeff_synthesis_good {n k d : ℕ} (F : Patterns n k d → ℂ) (e : Good n k d) :
    (orbitSynthesis n k d F).coeff e.val = F (pattern e) := by
  classical
  change (∑ f : Good n k d, MvPolynomial.monomial f.val (F (pattern f))).coeff e.val = _
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single e,MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro f _ hf; rw [MvPolynomial.coeff_monomial,ite_eq_right]; exact fun h => hf (Subtype.ext h.symm)
  · simp

theorem coeff_synthesis_bad {n k d : ℕ} (F : Patterns n k d → ℂ) (e : Exp n) (he : ¬Allowed k d e) :
    (orbitSynthesis n k d F).coeff e = 0 := by
  classical
  change (∑ f : Good n k d, MvPolynomial.monomial f.val (F (pattern f))).coeff e = _
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun f _ => by
    rw [MvPolynomial.coeff_monomial,ite_eq_right]; exact fun h => he (h ▸ f.property)

theorem orbitSynthesis_injective (n k d : ℕ) : Function.Injective (orbitSynthesis n k d) := by
  intro F G h; funext L
  obtain ⟨e,rfl⟩ := pattern_surjective n k d L
  have he := congrArg (fun q : Polys n => q.coeff e.val) h
  exact (coeff_synthesis_good F e).symm.trans (he.trans (coeff_synthesis_good G e))

def vacuumGradedPiece (n k d : ℕ) : Submodule ℂ (Polys n) := LinearMap.range (orbitSynthesis n k d)

/-- No combinatorial model is presumed to equal the gauge quotient: the
    synthesized polynomials are exactly those homogeneous degree-d
    polynomials whose evaluation function is invariant under all independent
    residual rotations and all Weyl permutations of the branes. -/
theorem finite_vacuum_invariants_iff (n k d : ℕ) [NeZero k] (p : Polys n) :
    p ∈ vacuumGradedPiece n k d ↔ p.IsHomogeneous d ∧
      (∀ (g : Fin n → residual k) (x : Slot n → ℂ),
        MvPolynomial.eval (fun u => ((g u.1 : Circle):ℂ)*x u) p = MvPolynomial.eval x p) ∧
      ∀ (π : Equiv.Perm (Fin n)) (x : Slot n → ℂ),
        MvPolynomial.eval (x ∘ slotPerm π) p = MvPolynomial.eval x p := by
  rw [independent_phase_selection,permutation_selection]
  constructor
  · rintro ⟨F,rfl⟩
    have ha (e : Exp n) (he : (orbitSynthesis n k d F).coeff e ≠ 0) : Allowed k d e :=
      Classical.byContradiction fun h => he (coeff_synthesis_bad F e h)
    refine ⟨fun e he => ?_,fun e he => (ha e he).2,?_⟩
    · change Finsupp.weight (fun _ : Slot n => (1:ℕ)) e = d
      rw [← Finsupp.degree_eq_weight_one]; exact (ha e he).1
    · intro e f hs
      by_cases h : Allowed k d e
      · let E : Good n k d := ⟨e,h⟩
        let F' : Good n k d := ⟨f,(allowed_labels hs).mp h⟩
        exact (coeff_synthesis_good F E).trans ((congrArg F (show pattern E = pattern F' from Subtype.ext hs)).trans
          (coeff_synthesis_good F F').symm)
      · rw [coeff_synthesis_bad _ _ h,coeff_synthesis_bad _ _ (mt (allowed_labels hs).mpr h)]
  · rintro ⟨hd,hg,hp⟩
    let F : Patterns n k d → ℂ := fun L => p.coeff L.property.choose.val
    refine ⟨F,?_⟩
    apply MvPolynomial.ext; intro e
    by_cases he : Allowed k d e
    · let E : Good n k d := ⟨e,he⟩
      exact (coeff_synthesis_good F E).trans (hp _ _ (pattern E).property.choose_spec)
    · rw [coeff_synthesis_bad F e he]
      by_contra hn
      apply he
      have hn' : p.coeff e ≠ 0 := Ne.symm hn
      exact ⟨by rw [Finsupp.degree_eq_weight_one]; exact hd hn',hg e hn'⟩

/-- Exact rank-N Hilbert coefficient as unordered, admissible four-index
    exponent patterns, including multiplicities and zero rows. -/
theorem finite_vacuum_hilbert (n k d : ℕ) :
    Module.finrank ℂ (vacuumGradedPiece n k d) = Fintype.card (Patterns n k d) := by
  rw [vacuumGradedPiece,LinearMap.finrank_range_of_inj (orbitSynthesis_injective n k d)]
  simp

/-- Invariance on the actual, previously constructed symmetric-product vacuum,
    not only on a formal exponent quotient. -/
theorem vacuum_eval_respects_orbits {n k d : ℕ} [NeZero k] (p : vacuumGradedPiece n k d)
    (X Y : Fin n → C4) (h : diagonalSpectrum k X = diagonalSpectrum k Y) :
    MvPolynomial.eval (Function.uncurry X) p.val = MvPolynomial.eval (Function.uncurry Y) p.val := by
  obtain ⟨π,g,hg⟩ := (diagonalSpectrum_eq_iff X Y).mp h
  let x : Slot n → ℂ := (Function.uncurry Y) ∘ slotPerm π
  have he : Function.uncurry X = fun u : Slot n => ((g u.1 : Circle):ℂ) * x u := by
    funext u; exact (congrFun (hg u.1) u.2).symm
  rw [he]
  obtain ⟨_,h₁,h₂⟩ := (finite_vacuum_invariants_iff _ _ _ _).mp p.property
  exact (h₁ g x).trans (h₂ π (Function.uncurry Y))

def vacuumFunctions (n k d : ℕ) [NeZero k] :
    vacuumGradedPiece n k d →ₗ[ℂ] (Sym (Orbifold k) n → ℂ) where
  toFun p s := MvPolynomial.aeval (Function.uncurry ((diagonalSpectrum_surjective n k s).choose)) p.val
  map_add' := by intro p q; funext s; exact map_add _ _ _
  map_smul' := by intro r p; funext s; exact map_smul _ _ _

theorem vacuumFunctions_diagonal {n k d : ℕ} [NeZero k] (p : vacuumGradedPiece n k d) (X : Fin n → C4) :
    vacuumFunctions n k d p (diagonalSpectrum k X) = MvPolynomial.eval (Function.uncurry X) p.val :=
  vacuum_eval_respects_orbits p _ X (diagonalSpectrum_surjective n k (diagonalSpectrum k X)).choose_spec

theorem vacuumFunctions_injective (n k d : ℕ) [NeZero k] : Function.Injective (vacuumFunctions n k d) := by
  intro p q h; apply Subtype.ext; apply MvPolynomial.funext
  intro x
  exact (vacuumFunctions_diagonal p (Function.curry x)).symm.trans
    ((congrFun h _).trans (vacuumFunctions_diagonal q (Function.curry x)))

theorem finiteN_vacuum_function_count (n k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k d)) = Fintype.card (Patterns n k d) := by
  rw [LinearMap.finrank_range_of_inj (vacuumFunctions_injective ..),finite_vacuum_hilbert]

def totalWeight (s : Multiset Row) := (s.map rowWeight).sum
def admits (k d : ℕ) (s : Multiset Row) : Prop := totalWeight s = d ∧ ∀ r ∈ s, k ∣ rowWeight r

theorem totalWeight_labels {n : ℕ} (e : Exp n) : totalWeight (labels e).val = e.degree := by
  change ((Finset.univ.val.map (row e)).map rowWeight).sum = _
  rw [Multiset.map_map]
  exact sum_row_weights e

theorem mem_labels_iff {n : ℕ} (e : Exp n) (r : Row) :
    r ∈ (labels e).val ↔ ∃ i, row e i = r := by
  change r ∈ (Finset.univ : Finset (Fin n)).val.map (row e) ↔ _
  simp

/-- Characterization of occupation patterns without mentioning the
    ordered polynomial or choosing an ordering. -/
theorem pattern_iff (n k d : ℕ) (L : Sym Row n) :
    L ∈ Patterns n k d ↔ admits k d L.val := by
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨(totalWeight_labels e.val).trans e.property.1,?_⟩
    intro r hr
    obtain ⟨i,rfl⟩ := (mem_labels_iff e.val r).mp hr
    exact e.property.2 i
  · rintro ⟨hd,hk⟩
    obtain ⟨v,hv⟩ := forgetOrdering_surjective Row n L
    let e : Exp n := Finsupp.equivFunOnFinite.symm (Function.uncurry v)
    have hl : labels e = L := hv
    refine ⟨⟨e,⟨(totalWeight_labels e).symm.trans (hl ▸ hd),fun i => ?_⟩⟩,hl⟩
    apply hk
    rw [← hl]
    exact (mem_labels_iff e _).mpr ⟨i,rfl⟩

theorem rowWeight_zero : rowWeight (0 : Row) = 0 := by simp [rowWeight]

theorem rowWeight_eq_zero {r : Row} : rowWeight r = 0 ↔ r = 0 := by
  constructor
  · intro h; funext a
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => Nat.zero_le (r i))).mp h
      a (Finset.mem_univ a)
  · rintro rfl; exact rowWeight_zero

theorem totalWeight_cons (r : Row) (s : Multiset Row) : totalWeight (r ::ₘ s) = rowWeight r + totalWeight s := by
  simp [totalWeight]

/-- Add an unexcited brane, represented by the zero exponent row. -/
def pad (n k d : ℕ) (L : Patterns n k d) : Patterns (n+1) k d := by
  let L' : Sym Row (n+1) := ⟨0 ::ₘ L.val.val,by simp⟩
  refine ⟨L',(pattern_iff _ _ _ _).mpr ⟨?_,?_⟩⟩
  · exact (totalWeight_cons 0 _).trans (by rw [rowWeight_zero,zero_add]; exact ((pattern_iff _ _ _ _).mp L.property).1)
  · intro r hr
    rcases Multiset.mem_cons.mp hr with rfl|h
    · simp [rowWeight_zero]
    · exact ((pattern_iff _ _ _ _).mp L.property).2 r h

theorem pad_injective (n k d : ℕ) : Function.Injective (pad n k d) := by
  intro L M h; apply Subtype.ext; apply Subtype.ext
  exact (Multiset.cons_inj_right (0:Row)).mp (congrArg (fun t : Patterns (n+1) k d => t.val.val) h)

theorem min_total_weight (k : ℕ) (s : Multiset Row)
    (hn : (0:Row) ∉ s) (hk : ∀ r ∈ s,k ∣ rowWeight r) : k*s.card ≤ totalWeight s := by
  induction s using Multiset.induction with
  | empty => simp [totalWeight]
  | cons r s ih =>
    have hr : r ≠ 0 := fun h => hn (h ▸ Multiset.mem_cons_self r s)
    have hs : (0:Row) ∉ s := fun h => hn (Multiset.mem_cons_of_mem h)
    have hp : 0 < rowWeight r := Nat.pos_of_ne_zero (mt rowWeight_eq_zero.mp hr)
    have hb := Nat.le_of_dvd hp (hk r (Multiset.mem_cons_self r s))
    have hI := ih hs (fun t ht => hk t (Multiset.mem_cons_of_mem ht))
    rw [Multiset.card_cons,Nat.mul_succ,totalWeight_cons]
    omega

/-- At total degree d every excited row costs at least k. Once (N+1)k>d
    every configuration at rank N+1 has an unexcited row, so adding that row
    gives a bijection, not just a numerical guess at stability. -/
theorem pad_bijective {n k d : ℕ} (h : d < k*(n+1)) : Function.Bijective (pad n k d) := by
  refine ⟨pad_injective ..,?_⟩
  intro L
  obtain ⟨hw,hk⟩ := (pattern_iff _ _ _ _).mp L.property
  have hz : (0:Row) ∈ L.val.val := by
    by_contra hn
    have hb := min_total_weight k L.val.val hn hk
    rw [L.val.property,hw] at hb
    omega
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hz
  let M : Sym Row n := ⟨s,by have eq := L.val.property; rw [hs,Multiset.card_cons] at eq; omega⟩
  have hm : M ∈ Patterns n k d := by
    apply (pattern_iff _ _ _ _).mpr
    rw [hs,totalWeight_cons,rowWeight_zero,zero_add] at hw
    exact ⟨hw,fun r hr => hk r (hs ▸ Multiset.mem_cons_of_mem hr)⟩
  exact ⟨⟨M,hm⟩,Subtype.ext (Subtype.ext hs.symm)⟩

theorem finiteN_hilbert_stable {n k d : ℕ} [NeZero k] (h : d < k*(n+1)) :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k d)) =
      Module.finrank ℂ (LinearMap.range (vacuumFunctions (n+1) k d)) := by
  rw [finiteN_vacuum_function_count,finiteN_vacuum_function_count]
  exact Fintype.card_congr (Equiv.ofBijective _ (pad_bijective h))


/-- One possible monomial "color" (one-brane exponent row) visible through
    degree d, including the unique vacuum row. -/
abbrev Color (k d : ℕ) := {r : Row // rowWeight r ≤ d ∧ k ∣ rowWeight r}

noncomputable instance colorFintype (k d : ℕ) : Fintype (Color k d) := by
  classical
  let code (r : Color k d) : Fin 4 → Fin (d+1) := fun a => ⟨r.val a,by
    have h := Finset.single_le_sum (f:=r.val) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => Nat.zero_le (r.val i)) (Finset.mem_univ a)
    exact Nat.lt_succ_of_le (h.trans r.property.1)⟩
  exact Fintype.ofInjective code (fun r s h => Subtype.ext (funext fun a =>
    congrArg Fin.val (congrFun h a)))

def particles {n k d : ℕ} (f : Color k d → Fin (n+1)) := ∑ c, (f c).val
def weightSum {n k d : ℕ} (f : Color k d → Fin (n+1)) := ∑ c, (f c).val * rowWeight c.val
abbrev Tables (n k d : ℕ) := {f : Color k d → Fin (n+1) // particles f = n ∧ weightSum f = d}

/-- Reconstruct the brane exponent multiset from its bounded occupation numbers. -/
def pack {n k d : ℕ} (f : Color k d → Fin (n+1)) : Multiset Row :=
  ∑ c, (f c).val • ({c.val} : Multiset Row)

theorem pack_card {n k d : ℕ} (f : Color k d → Fin (n+1)) : (pack f).card = particles f := by
  simp [pack,particles]

def weightHom : Multiset Row →+ ℕ where
  toFun := totalWeight
  map_zero' := by simp [totalWeight]
  map_add' := by simp [totalWeight]

theorem pack_weight {n k d : ℕ} (f : Color k d → Fin (n+1)) : totalWeight (pack f) = weightSum f := by
  change weightHom (∑ c, (f c).val • ({c.val} : Multiset Row)) = _
  have hs (c : Color k d) : weightHom {c.val} = rowWeight c.val := by
    change (({c.val} : Multiset Row).map rowWeight).sum = _
    simp
  simp [map_sum,map_nsmul,hs,weightSum]

theorem count_pack {n k d : ℕ} (f : Color k d → Fin (n+1)) (r : Row) :
    (pack f).count r = ∑ c, if c.val = r then (f c).val else 0 := by
  classical
  change Multiset.countAddMonoidHom r (∑ c, (f c).val • ({c.val} : Multiset Row)) = _
  simp [map_sum,map_nsmul,Multiset.count_singleton,eq_comm,mul_ite]

theorem count_pack_color {n k d : ℕ} (f : Color k d → Fin (n+1)) (c : Color k d) :
    (pack f).count c.val = (f c).val := by
  classical
  rw [count_pack,Finset.sum_eq_single c,ite_eq_left rfl]
  · intro i _ hi; exact ite_eq_right (fun h => hi (Subtype.ext h))
  · simp

theorem count_pack_other {n k d : ℕ} (f : Color k d → Fin (n+1)) (r : Row)
    (h : ¬(rowWeight r ≤ d ∧ k ∣ rowWeight r)) : (pack f).count r = 0 := by
  classical
  rw [count_pack]
  apply Finset.sum_eq_zero; intro c _
  have ne : c.val ≠ r := fun e => h (e ▸ c.property)
  simp [ne]

def unpack {n k d : ℕ} (L : Patterns n k d) (c : Color k d) : Fin (n+1) :=
  ⟨L.val.val.count c.val, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans L.val.property.le)⟩

theorem weight_le_of_mem {s : Multiset Row} {r : Row} (h : r ∈ s) : rowWeight r ≤ totalWeight s := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem h
  rw [totalWeight_cons]
  omega

theorem pack_unpack {n k d : ℕ} (L : Patterns n k d) : pack (unpack L) = L.val.val := by
  classical
  apply Multiset.ext.mpr; intro r
  by_cases h : rowWeight r ≤ d ∧ k ∣ rowWeight r
  · exact count_pack_color (unpack L) ⟨r,h⟩
  · rw [count_pack_other _ _ h]
    apply Eq.symm; apply Multiset.count_eq_zero.mpr
    intro hm
    obtain ⟨h₁,h₂⟩ := (pattern_iff _ _ _ _).mp L.property
    exact h ⟨(weight_le_of_mem hm).trans h₁.le,h₂ r hm⟩

def tableToPattern {n k d : ℕ} (t : Tables n k d) : Patterns n k d := by
  let L : Sym Row n := ⟨pack t.val,(pack_card _).trans t.property.1⟩
  refine ⟨L,(pattern_iff _ _ _ _).mpr ⟨(pack_weight _).trans t.property.2,?_⟩⟩
  intro r hr
  by_contra h
  exact (Multiset.count_ne_zero.mpr hr) (count_pack_other t.val r (fun hr' => h hr'.2))

/-- Exact coefficient interpretation of the independent oscillators, without
    treating the branes as *distinguishable* tensor factors. -/
def patternTableEquiv (n k d : ℕ) : Patterns n k d ≃ Tables n k d where
  toFun L := ⟨unpack L,⟨(pack_card _).symm.trans ((congrArg Multiset.card (pack_unpack L)).trans L.val.property),
    (pack_weight _).symm.trans ((congrArg totalWeight (pack_unpack L)).trans ((pattern_iff _ _ _ _).mp L.property).1)⟩⟩
  invFun := tableToPattern
  left_inv L := Subtype.ext (Subtype.ext (pack_unpack L))
  right_inv t := Subtype.ext (funext fun c => Fin.ext (count_pack_color t.val c))

/-- The one-body color degeneracy is the precise exponent of each
    degree-m factor after like colors are grouped in the Euler product. -/
theorem oneBody_degeneracy (m : ℕ) : Nat.card {r : Row // rowWeight r = m} = (m+3).choose 3 := by
  change Nat.card {r : Fin 4 → ℕ // ∑ a, r a = m} = _
  rw [Nat.card_congr (Sym.equivNatSumOfFintype (Fin 4) m).symm,Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose,Fintype.card_fin,show 4+m-1=m+3 by omega]
  simpa using (Nat.choose_symm (n:=m+3) (k:=m) (by omega)).symm

abbrev Bivariate := AddMonoidAlgebra ℕ (ℕ × ℕ)
def term (i j : ℕ) : Bivariate := AddMonoidAlgebra.single (i,j) 1

theorem term_add (i j i' j' : ℕ) : term i j * term i' j' = term (i+i') (j+j') := by
  simp [term]

theorem term_prod {C : Type*} [Fintype C] (a b : C → ℕ) :
    ∏ c, term (a c) (b c) = term (∑ c, a c) (∑ c, b c) := by
  classical
  have hp (S : Finset C) : ∏ c ∈ S, term (a c) (b c) = term (∑ c ∈ S,a c) (∑ c ∈ S,b c) := by
    induction S using Finset.induction with
    | empty => simp [term,AddMonoidAlgebra.one_def]; rfl
    | insert x S hx ih => simp only [Finset.prod_insert hx,Finset.sum_insert hx,ih,term_add]
  exact hp Finset.univ

/-- Finite truncation of the two-variable Euler product. At coefficient
    (N,d), all omitted powers and all omitted one-body colors are irrelevant.
    The zero row accounts for the vacuum factor (1−ν)⁻¹. -/
def hilbertEuler (n k d : ℕ) : Bivariate :=
  ∏ c : Color k d, ∑ j : Fin (n+1), term j.val (j.val*rowWeight c.val)

theorem euler_coefficient (n k d : ℕ) :
    (hilbertEuler n k d).coeff (n,d) = Nat.card (Tables n k d) := by
  classical
  rw [hilbertEuler,Fintype.prod_sum]
  simp_rw [term_prod]
  change (∑ f : Color k d → Fin (n+1), term (particles f) (weightSum f)).coeff (n,d) = _
  simp only [term,AddMonoidAlgebra.coeff_sum,sum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,Prod.mk.injEq]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole,eq_comm]

/-- The actual finite-rank graded coordinate-function dimension is exactly
    the coefficient [νᴺtᵈ] of ∏_{α:k divides |α|}(1−νt^{|α|})⁻¹,
    interpreted literally as a finite polynomial at every bidegree. -/
theorem finiteN_hilbert_euler_product (n k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k d)) = (hilbertEuler n k d).coeff (n,d) := by
  rw [finiteN_vacuum_function_count,euler_coefficient,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (patternTableEquiv n k d)


def colorDegree {k d : ℕ} (c : Color k d) : Fin (d+1) :=
  ⟨rowWeight c.val,Nat.lt_succ_of_le c.property.1⟩

theorem colorDegree_card (k d : ℕ) (m : Fin (d+1)) :
    Nat.card {c : Color k d // colorDegree c = m} =
      if k ∣ m.val then (m.val+3).choose 3 else 0 := by
  by_cases hm : k ∣ m.val
  · rw [ite_eq_left hm]
    let e : {c : Color k d // colorDegree c = m} ≃ {r : Row // rowWeight r = m.val} :=
      { toFun := fun c => ⟨c.val.val,congrArg Fin.val c.property⟩
        invFun := fun r => ⟨⟨r.val,by simpa only [r.property] using Nat.le_of_lt_succ m.isLt,by simpa only [r.property] using hm⟩,Fin.ext r.property⟩
        left_inv := by intro c; rfl
        right_inv := by intro r; rfl }
    exact (Nat.card_congr e).trans (oneBody_degeneracy _)
  · rw [ite_eq_right hm]
    letI : IsEmpty {c : Color k d // colorDegree c = m} :=
      ⟨fun c => hm ((congrArg Fin.val c.property) ▸ c.val.property.2)⟩
    simp

def geometricFactor (n m : ℕ) : Bivariate := ∑ j : Fin (n+1), term j.val (j.val*m)

/-- The compressed finite Euler product: there are binom(m+3,3) independent
    colors at each m divisible by k, and no factors at forbidden degrees.
    Holds as a polynomial, not just a coefficient identity. -/
theorem grouped_hilbert_euler (n k d : ℕ) :
    hilbertEuler n k d = ∏ m : Fin (d+1), (geometricFactor n m.val) ^
      (if k ∣ m.val then (m.val+3).choose 3 else 0) := by
  classical
  change (∏ c : Color k d, geometricFactor n (colorDegree c).val) = _
  rw [← Fintype.prod_fiberwise' (colorDegree (k:=k) (d:=d)) (fun m => geometricFactor n m.val)]
  apply Finset.prod_congr rfl; intro m _
  simp only [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,colorDegree_card]

/-- All finite-N, finite-degree coefficients of the classical holomorphic
    vacuum algebra, with no convergence assumption on an infinite product. -/
theorem finiteN_hilbert_grouped (n k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k d)) =
    (∏ m : Fin (d+1), (geometricFactor n m.val) ^
      (if k ∣ m.val then (m.val+3).choose 3 else 0)).coeff (n,d) := by
  rw [finiteN_hilbert_euler_product,grouped_hilbert_euler]


abbrev DegreeRows (m : ℕ) := {r : Row // rowWeight r = m}
noncomputable instance degreeRowsFintype (m : ℕ) : Fintype (DegreeRows m) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin 4) m)

def onePattern {k d : ℕ} (hd : k ∣ d) (r : DegreeRows d) : Patterns 1 k d := by
  let L : Sym Row 1 := ⟨{r.val},by simp⟩
  refine ⟨L,(pattern_iff _ _ _ _).mpr ⟨?_,?_⟩⟩
  · simpa [L,totalWeight] using r.property
  · intro s hs
    change s ∈ ({r.val} : Multiset Row) at hs
    simpa [(Multiset.mem_singleton.mp hs),r.property] using hd

theorem onePattern_bijective {k d : ℕ} (hd : k ∣ d) : Function.Bijective (onePattern hd) := by
  constructor
  · intro r s h
    have eq := congrArg (fun t : Patterns 1 k d => t.val.val) h
    exact Subtype.ext (Multiset.singleton_inj.mp eq)
  · intro L
    obtain ⟨r,hr⟩ := Multiset.card_eq_one.mp L.val.property
    have hw := ((pattern_iff _ _ _ _).mp L.property).1
    rw [hr] at hw
    simp [totalWeight] at hw
    exact ⟨⟨r,hw⟩,Subtype.ext (Subtype.ext hr.symm)⟩

theorem finiteN_hilbert_stable_all {n m k d : ℕ} [NeZero k] (hn : n ≤ m) (h : d < k*(n+1)) :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k d)) =
      Module.finrank ℂ (LinearMap.range (vacuumFunctions m k d)) := by
  induction m,hn using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact ih.trans (finiteN_hilbert_stable (h.trans_le (Nat.mul_le_mul_left k (by omega))))

theorem first_holomorphic_level {n k : ℕ} [NeZero k] (hn : 0 < n) :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k k)) = (k+3).choose 3 := by
  have h := finiteN_hilbert_stable_all (n:=1) (m:=n) (k:=k) (d:=k) hn (by have := NeZero.pos k; omega)
  rw [← h,finiteN_vacuum_function_count,← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective _ (onePattern_bijective (dvd_refl k)))]
  exact oneBody_degeneracy _

/-- At the next allowed degree there are only the one-excited-brane
    channel of degree 2k and the two degree-k branes, the latter unordered. -/
def twoPattern (k : ℕ) : DegreeRows (2*k) ⊕ Sym (DegreeRows k) 2 → Patterns 2 k (2*k)
  | .inl r => by
    let L : Sym Row 2 := ⟨{0,r.val},by simp⟩
    refine ⟨L,(pattern_iff _ _ _ _).mpr ⟨?_,?_⟩⟩
    · simpa [L,totalWeight,rowWeight_zero] using r.property
    · intro t ht
      change t ∈ ({0,r.val} : Multiset Row) at ht
      rcases Multiset.mem_cons.mp ht with rfl|ht
      · simp [rowWeight_zero]
      · rw [Multiset.mem_singleton.mp ht,r.property]; exact dvd_mul_left k 2
  | .inr s => by
    let L : Sym Row 2 := s.map Subtype.val
    refine ⟨L,(pattern_iff _ _ _ _).mpr ⟨?_,?_⟩⟩
    · obtain ⟨a,b,h⟩ := Multiset.card_eq_two.mp s.property
      change ((s.val.map Subtype.val).map rowWeight).sum = _
      rw [h]
      simp [a.property,b.property,two_mul]
    · intro t ht
      obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp ht
      rw [a.property]

theorem not_zero_two_excited (k : ℕ) [NeZero k] (s : Sym (DegreeRows k) 2) :
    (0:Row) ∉ (twoPattern k (.inr s)).val.val := by
  intro h
  obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp h
  have ha' : a.val = 0 := ha
  exact NeZero.ne k (a.property.symm.trans ((congrArg rowWeight ha').trans rowWeight_zero))

theorem twoPattern_bijective (k : ℕ) [NeZero k] : Function.Bijective (twoPattern k) := by
  constructor
  · intro x y h
    cases x with
    | inl r =>
      cases y with
      | inl s =>
        have h' := congrArg (fun t : Patterns 2 k (2*k) => t.val.val) h
        exact congrArg Sum.inl (Subtype.ext (Multiset.singleton_inj.mp ((Multiset.cons_inj_right (0:Row)).mp h')))
      | inr s =>
        exact False.elim (not_zero_two_excited k s (h ▸ (show (0:Row) ∈ ({0,r.val} : Multiset Row) by simp)))
    | inr r =>
      cases y with
      | inl s => exact False.elim (not_zero_two_excited k r (h.symm ▸ (show (0:Row) ∈ ({0,s.val} : Multiset Row) by simp)))
      | inr s =>
        exact congrArg Sum.inr ((Sym.map_injective (f:=Subtype.val) Subtype.val_injective 2)
          (congrArg Subtype.val h))
  · intro L
    obtain ⟨a,b,hab⟩ := Multiset.card_eq_two.mp L.val.property
    obtain ⟨ht,hk⟩ := (pattern_iff _ _ _ _).mp L.property
    have hw : rowWeight a + rowWeight b = 2*k := by rw [hab] at ht; simpa [totalWeight] using ht
    have ha₁ := hk a (by rw [hab]; simp)
    have hb₁ := hk b (by rw [hab]; simp)
    by_cases ha : a=0
    · subst a; rw [rowWeight_zero,zero_add] at hw
      exact ⟨.inl ⟨b,hw⟩,Subtype.ext (Subtype.ext hab.symm)⟩
    by_cases hb : b=0
    · subst b; rw [rowWeight_zero,add_zero] at hw
      exact ⟨.inl ⟨a,hw⟩,Subtype.ext (Subtype.ext ((Multiset.cons_swap 0 a (0:Multiset Row)).trans hab.symm))⟩
    have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt rowWeight_eq_zero.mp ha)) ha₁
    have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt rowWeight_eq_zero.mp hb)) hb₁
    let A : DegreeRows k := ⟨a,by omega⟩
    let B : DegreeRows k := ⟨b,by omega⟩
    let S : Sym (DegreeRows k) 2 := ⟨{A,B},by simp⟩
    refine ⟨.inr S,Subtype.ext (Subtype.ext ?_)⟩
    change ({A,B} : Multiset (DegreeRows k)).map Subtype.val = L.val.val
    rw [hab]; simp [A,B]

theorem second_holomorphic_level {n k : ℕ} [NeZero k] (hn : 2 ≤ n) :
    Module.finrank ℂ (LinearMap.range (vacuumFunctions n k (2*k))) =
      (2*k+3).choose 3 + ((k+3).choose 3 + 1).choose 2 := by
  have hs := finiteN_hilbert_stable_all (n:=2) (m:=n) (k:=k) (d:=2*k) hn (by have := NeZero.pos k; omega)
  rw [← hs,finiteN_vacuum_function_count,← Nat.card_eq_fintype_card,
    ← Nat.card_congr (Equiv.ofBijective _ (twoPattern_bijective k)),Nat.card_sum,oneBody_degeneracy]
  have he : Fintype.card (DegreeRows k) = (k+3).choose 3 := (Nat.card_eq_fintype_card.symm).trans (oneBody_degeneracy _)
  rw [Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,he,Nat.add_succ_sub_one]


/-! ### Conventional N=2 chiral polarization A₁,A₂,B₁,B₂ -/

def plusDegree (r : Row) := ∑ a : Fin 2, r (Fin.castAdd 2 a)
def minusDegree (r : Row) := ∑ a : Fin 2, r (Fin.natAdd 2 a)
def chiralCharge (r : Row) : ℤ := (plusDegree r:ℤ) - minusDegree r

theorem plus_add_minus (r : Row) : plusDegree r + minusDegree r = rowWeight r :=
  (Fin.sum_univ_add (a:=2) (b:=2) r).symm

/-- In the N=2 polarization only the last two components are conjugated
    relative to the SU(4) vector Y=(A₁,A₂,B₁†,B₂†). -/
def chiralCoords (x : C4) : C4 := fun a => if a.val<2 then x a else star (x a)

theorem chiralCoords_involutive (x : C4) : chiralCoords (chiralCoords x) = x := by
  funext i; by_cases h : i.val < 2 <;> simp [chiralCoords,h]

def chiralPhase (g : Circle) (a : Fin 4) : ℂ := if a.val<2 then (g:ℂ) else (g:ℂ)⁻¹

theorem chiralCoords_phase (x : C4) (g : Circle) (a : Fin 4) :
    chiralCoords (g • x) a = chiralPhase g a * chiralCoords x a := by
  by_cases h : a.val < 2
  · simp [chiralCoords,chiralPhase,h]; rfl
  · simp only [chiralCoords,chiralPhase,ite_eq_right h]
    change star ((g:ℂ)*x a) = (g:ℂ)⁻¹ * star (x a)
    rw [star_mul, ← show ((g⁻¹:Circle):ℂ) = star (g:ℂ) from Circle.coe_inv_eq_conj g,
      Circle.coe_inv,mul_comm]

theorem chiral_row_character (g : Circle) (r : Row) :
    ∏ a, (chiralPhase g a)^(r a) = (g:ℂ)^(chiralCharge r) := by
  have hl (a : Fin 2) : chiralPhase g (Fin.castAdd 2 a) = (g:ℂ) := ite_eq_left a.isLt
  have hr (a : Fin 2) : chiralPhase g (Fin.natAdd 2 a) = (g:ℂ)⁻¹ := by
    apply ite_eq_right; change ¬2+a.val<2; omega
  rw [Fin.prod_univ_add (a:=2) (b:=2)]
  simp only [hl,hr,Finset.prod_pow_eq_pow_sum,chiralCharge,zpow_sub₀ (Circle.coe_ne_zero g),
    zpow_natCast,div_eq_mul_inv,inv_pow,Finset.prod_inv_distrib,plusDegree,minusDegree]

def chiralFactor {n : ℕ} (g : Fin n → Circle) (e : Exp n) : ℂ :=
  ∏ i, ((g i):ℂ)^(chiralCharge (row e i))

def chiralScale {n : ℕ} (g : Fin n → Circle) (p : Polys n) : Polys n :=
  ∑ e ∈ p.support, MvPolynomial.monomial e (chiralFactor g e * p.coeff e)

theorem chiralScale_coeff {n : ℕ} (g : Fin n → Circle) (p : Polys n) (e : Exp n) :
    (chiralScale g p).coeff e = chiralFactor g e * p.coeff e := by
  classical
  by_cases h : e ∈ p.support
  · simp [chiralScale,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h]
  · have hz := MvPolynomial.notMem_support_iff.mp h
    simp [chiralScale,MvPolynomial.coeff_monomial,Finset.sum_ite_eq,h,hz]

theorem chiralScale_eval {n : ℕ} (g : Fin n → Circle) (x : Slot n → ℂ) (p : Polys n) :
    MvPolynomial.eval x (chiralScale g p) = MvPolynomial.eval (fun u => chiralPhase (g u.1) u.2 * x u) p := by
  classical
  rw [chiralScale,map_sum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro e _
  simp only [MvPolynomial.eval_monomial,Finsupp.prod_fintype e (fun u m => x u ^ m) (fun _ => pow_zero _),
    mul_pow,Finset.prod_mul_distrib]
  have hf : (∏ u : Slot n, chiralPhase (g u.1) u.2 ^ e u) = chiralFactor g e := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => chiral_row_character (g i) (row e i)
  rw [hf]; ring

theorem chiral_phase_selection (n k : ℕ) [NeZero k] (p : Polys n) :
    (∀ (g : Fin n → residual k) (x : Slot n → ℂ),
      MvPolynomial.eval (fun u => chiralPhase (g u.1) u.2 * x u) p = MvPolynomial.eval x p) ↔
    ∀ e, p.coeff e ≠ 0 → ∀ i, (k:ℤ) ∣ chiralCharge (row e i) := by
  classical
  constructor
  · intro h e he i
    apply (residual_int_character_iff k _).mp; intro t
    let g : Fin n → residual k := fun j => if j=i then t else 1
    have hp : chiralScale (fun j => g j) p = p :=
      MvPolynomial.funext fun x => (chiralScale_eval _ x p).trans (h g x)
    have hh := congrArg (fun q : Polys n => q.coeff e) hp
    change (chiralScale (fun j => g j) p).coeff e = p.coeff e at hh
    rw [chiralScale_coeff] at hh
    have hf : chiralFactor (fun j => g j) e = ((t:Circle):ℂ)^(chiralCharge (row e i)) := by
      unfold chiralFactor
      rw [Finset.prod_eq_single i]
      · simp [g]
      · intro j _ hj; simp [g,hj]
      · simp
    rw [hf] at hh
    exact mul_right_cancel₀ he (hh.trans (one_mul _).symm)
  · intro h g x
    have hp : chiralScale (fun j => g j) p = p := by
      apply MvPolynomial.ext; intro e; rw [chiralScale_coeff]
      by_cases he : p.coeff e = 0
      · simp [he]
      · have hf : chiralFactor (fun j => g j) e = 1 :=
          Finset.prod_eq_one fun i _ => (residual_int_character_iff k _).mpr (h e he i) (g i)
        rw [hf,one_mul]
    exact (chiralScale_eval (fun j => (g j:Circle)) x p).symm.trans (congrArg (MvPolynomial.eval x) hp)

/-- Algebraic Gauss neutrality for the diagonal monopole flux m ∈ ℤ, in
    conventions q−km=0. At positive k there is precisely one dressing flux
    for each surviving row, including negative charges. This does not assert
    the existence or OPE of quantum monopole operators. -/
theorem unique_dressing_flux (k : ℕ) [NeZero k] (r : Row) :
    (∃! m : ℤ, chiralCharge r - (k:ℤ)*m = 0) ↔ (k:ℤ) ∣ chiralCharge r := by
  constructor
  · rintro ⟨m,hm,_⟩; exact ⟨m,sub_eq_zero.mp hm⟩
  · rintro ⟨m,hm⟩
    refine ⟨m,sub_eq_zero.mpr hm,fun j hj => ?_⟩
    exact mul_left_cancel₀ (show (k:ℤ) ≠ 0 by exact_mod_cast (NeZero.ne k)) ((sub_eq_zero.mp hj).symm.trans hm)


def signedAdmits {n d : ℕ} (k : ℕ) (L : Patterns n 1 d) : Prop :=
  ∀ r ∈ L.val.val, (k:ℤ) ∣ chiralCharge r

abbrev ChiralPatterns (n k d : ℕ) := {L : Patterns n 1 d // signedAdmits k L}

noncomputable instance chiralPatternsFintype (n k d : ℕ) : Fintype (ChiralPatterns n k d) :=
  Fintype.ofFinite _

open Classical in
def extendChiral (n k d : ℕ) : (ChiralPatterns n k d → ℂ) →ₗ[ℂ] (Patterns n 1 d → ℂ) := by
  classical
  exact { toFun := fun F L => if h : signedAdmits k L then F ⟨L,h⟩ else 0
          map_add' := by intro F G; funext L; by_cases h : signedAdmits k L <;> simp [h]
          map_smul' := by intro r F; funext L; by_cases h : signedAdmits k L <;> simp [h] }

open Classical in
theorem extendChiral_apply {n k d : ℕ} (F : ChiralPatterns n k d → ℂ) (L : Patterns n 1 d) :
    extendChiral n k d F L = if h : signedAdmits k L then F ⟨L,h⟩ else 0 := by rfl

def chiralSynthesis (n k d : ℕ) := (orbitSynthesis n 1 d).comp (extendChiral n k d)
def chiralGradedPiece (n k d : ℕ) := LinearMap.range (chiralSynthesis n k d)

theorem chiralSynthesis_injective (n k d : ℕ) : Function.Injective (chiralSynthesis n k d) := by
  intro F G h
  have hh := orbitSynthesis_injective n 1 d h
  funext L
  simpa only [extendChiral_apply,dif_pos L.property] using congrFun hh L.val

theorem chiral_vacuum_iff (n k d : ℕ) [NeZero k] (p : Polys n) :
    p ∈ chiralGradedPiece n k d ↔ p.IsHomogeneous d ∧
      (∀ (g : Fin n → residual k) (x : Slot n → ℂ),
        MvPolynomial.eval (fun u => chiralPhase (g u.1) u.2*x u) p = MvPolynomial.eval x p) ∧
      ∀ (π : Equiv.Perm (Fin n)) (x : Slot n → ℂ),
        MvPolynomial.eval (x ∘ slotPerm π) p = MvPolynomial.eval x p := by
  classical
  rw [chiral_phase_selection]
  constructor
  · rintro ⟨F,rfl⟩
    let G := extendChiral n k d F
    have hp := (finite_vacuum_invariants_iff n 1 d (orbitSynthesis n 1 d G)).mp ⟨G,rfl⟩
    refine ⟨hp.1,?_,hp.2.2⟩
    intro e he i
    have allowed : Allowed 1 d e := Classical.byContradiction (fun h => he (coeff_synthesis_bad G e h))
    let E : Good n 1 d := ⟨e,allowed⟩
    have hL : signedAdmits k (pattern E) := by
      by_contra h
      exact he ((coeff_synthesis_good G E).trans (dif_neg h))
    exact hL (row e i) ((mem_labels_iff _ _).mpr ⟨i,rfl⟩)
  · rintro ⟨hd,hc,hπ⟩
    obtain ⟨G,hG⟩ := (finite_vacuum_invariants_iff n 1 d p).mpr
      ⟨hd,(independent_phase_selection n 1 p).mpr (fun _ _ _ => one_dvd _),hπ⟩
    subst p
    refine ⟨fun L => G L.val,congrArg (orbitSynthesis n 1 d) ?_⟩
    funext L
    rw [extendChiral_apply]
    by_cases h : signedAdmits k L
    · rw [dif_pos h]
    · rw [dif_neg h]
      by_contra hG
      obtain ⟨E,rfl⟩ := pattern_surjective n 1 d L
      apply h
      intro r hr; obtain ⟨i,rfl⟩ := (mem_labels_iff E.val _).mp hr
      exact hc E.val (fun eq => hG (eq.symm.trans (coeff_synthesis_good G E))) i

def physicalChiralCoords {n : ℕ} (X : Fin n → C4) : Slot n → ℂ := fun u => chiralCoords (X u.1) u.2

theorem chiral_eval_respects_orbits {n k d : ℕ} [NeZero k] (p : chiralGradedPiece n k d)
    (X Y : Fin n → C4) (h : diagonalSpectrum k X = diagonalSpectrum k Y) :
    MvPolynomial.eval (physicalChiralCoords X) p.val = MvPolynomial.eval (physicalChiralCoords Y) p.val := by
  obtain ⟨π,g,hg⟩ := (diagonalSpectrum_eq_iff X Y).mp h
  let x := physicalChiralCoords Y ∘ slotPerm π
  have he : physicalChiralCoords X = fun u : Slot n => chiralPhase (g u.1) u.2*x u := by
    funext u
    change chiralCoords (X u.1) u.2 = _
    rw [← hg u.1]
    exact chiralCoords_phase _ _ _
  obtain ⟨_,h₁,h₂⟩ := (chiral_vacuum_iff n k d _).mp p.property
  exact (congrArg (fun z => MvPolynomial.eval z p.val) he).trans
    ((h₁ g x).trans (h₂ π (physicalChiralCoords Y)))

def chiralVacuumFunctions (n k d : ℕ) [NeZero k] :
    chiralGradedPiece n k d →ₗ[ℂ] (Sym (Orbifold k) n → ℂ) where
  toFun p s := MvPolynomial.aeval (physicalChiralCoords ((diagonalSpectrum_surjective n k s).choose)) p.val
  map_add' := by intro p q; funext s; exact map_add _ _ _
  map_smul' := by intro r p; funext s; exact map_smul _ _ _

theorem chiralVacuum_diagonal {n k d : ℕ} [NeZero k] (p : chiralGradedPiece n k d) (X : Fin n → C4) :
    chiralVacuumFunctions n k d p (diagonalSpectrum k X) = MvPolynomial.eval (physicalChiralCoords X) p.val :=
  chiral_eval_respects_orbits p _ X (diagonalSpectrum_surjective n k (diagonalSpectrum k X)).choose_spec

theorem chiralVacuum_injective (n k d : ℕ) [NeZero k] : Function.Injective (chiralVacuumFunctions n k d) := by
  intro p q h; apply Subtype.ext; apply MvPolynomial.funext; intro x
  let X := fun i => chiralCoords (Function.curry x i)
  have hx : physicalChiralCoords X = x := by
    funext u
    exact congrFun (chiralCoords_involutive (Function.curry x u.1)) u.2
  rw [← hx]
  exact (chiralVacuum_diagonal p X).symm.trans ((congrFun h _).trans (chiralVacuum_diagonal q X))

theorem signed_finiteN_hilbert (n k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (chiralVacuumFunctions n k d)) = Fintype.card (ChiralPatterns n k d) := by
  rw [LinearMap.finrank_range_of_inj (chiralVacuum_injective n k d),chiralGradedPiece,
    LinearMap.finrank_range_of_inj (chiralSynthesis_injective n k d)]
  simp


def occupationLegal {n d : ℕ} (k : ℕ) (f : Color 1 d → Fin (n+1)) : Prop :=
  ∀ c, (f c).val ≠ 0 → (k:ℤ) ∣ chiralCharge c.val

abbrev SignedTables (n k d : ℕ) :=
  {f : Color 1 d → Fin (n+1) // particles f = n ∧ weightSum f = d ∧ occupationLegal k f}

theorem unpack_signed {n k d : ℕ} (L : Patterns n 1 d) :
    signedAdmits k L ↔ occupationLegal k (unpack L) := by
  constructor
  · intro h c hc
    exact h c.val (Multiset.count_ne_zero.mp hc)
  · intro h r hr
    have hw := (pattern_iff n 1 d L.val).mp L.property
    let c : Color 1 d := ⟨r,(weight_le_of_mem hr).trans hw.1.le,one_dvd _⟩
    exact h c (Multiset.count_ne_zero.mpr hr)

def signedTableEquiv (n k d : ℕ) : ChiralPatterns n k d ≃ SignedTables n k d where
  toFun L := ⟨unpack L.val,((patternTableEquiv n 1 d) L.val).property.1,
    ((patternTableEquiv n 1 d) L.val).property.2,(unpack_signed L.val).mp L.property⟩
  invFun f := ⟨tableToPattern (⟨f.val,f.property.1,f.property.2.1⟩ : Tables n 1 d),by
    apply (unpack_signed _).mpr
    have hu : unpack (tableToPattern (⟨f.val,f.property.1,f.property.2.1⟩ : Tables n 1 d)) = f.val :=
      congrArg (fun t : Tables n 1 d => t.val) ((patternTableEquiv n 1 d).apply_symm_apply _)
    rw [hu]
    exact f.property.2.2⟩
  left_inv L := Subtype.ext ((patternTableEquiv n 1 d).symm_apply_apply L.val)
  right_inv f := by
    apply Subtype.ext
    exact congrArg (fun t : Tables n 1 d => t.val) ((patternTableEquiv n 1 d).apply_symm_apply
      ⟨f.val,f.property.1,f.property.2.1⟩)

def signedEuler (n k d : ℕ) : Bivariate :=
  ∏ c : Color 1 d, (if (k:ℤ) ∣ chiralCharge c.val then geometricFactor n (rowWeight c.val) else 1)

theorem local_chiral_factor (n k d : ℕ) (c : Color 1 d) :
    (if (k:ℤ) ∣ chiralCharge c.val then geometricFactor n (rowWeight c.val) else 1) =
    ∑ j : Fin (n+1), if j.val=0 ∨ (k:ℤ) ∣ chiralCharge c.val then term j.val (j.val*rowWeight c.val) else 0 := by
  classical
  by_cases h : (k:ℤ) ∣ chiralCharge c.val
  · simp [h,geometricFactor]
  · simp only [h,ite_false,or_false]
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · change 1 = (if (0:ℕ)=0 then term 0 (0*_) else 0)
      simp [term,AddMonoidAlgebra.one_def]; rfl
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h))
    · simp

open Classical in
theorem chiral_occupation_product (n k d : ℕ) (f : Color 1 d → Fin (n+1)) :
    (∏ c : Color 1 d, (if (f c).val=0 ∨ (k:ℤ) ∣ chiralCharge c.val then
      term (f c).val ((f c).val*rowWeight c.val) else 0)) =
    if occupationLegal k f then term (particles f) (weightSum f) else 0 := by
  classical
  by_cases h : occupationLegal k f
  · rw [ite_eq_left h,particles,weightSum,← term_prod (fun c => (f c).val) (fun c => (f c).val*rowWeight c.val)]
    exact Finset.prod_congr rfl fun c _ => ite_eq_left ((by by_cases hz : (f c).val=0; exact Or.inl hz; exact Or.inr (h c hz)))
  · rw [ite_eq_right h]
    unfold occupationLegal at h
    push_neg at h
    obtain ⟨c,hc,hd⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right (not_or.mpr ⟨hc,hd⟩))

theorem signedEuler_coefficient (n k d : ℕ) :
    (signedEuler n k d).coeff (n,d) = Nat.card (SignedTables n k d) := by
  classical
  rw [signedEuler]
  simp_rw [local_chiral_factor, Fintype.prod_sum, chiral_occupation_product]
  rw [AddMonoidAlgebra.coeff_sum,sum_apply]
  have hc (f : Color 1 d → Fin (n+1)) :
      ((if occupationLegal k f then term (particles f) (weightSum f) else 0) : Bivariate).coeff (n,d) =
      if particles f=n ∧ weightSum f=d ∧ occupationLegal k f then 1 else 0 := by
    by_cases h : occupationLegal k f <;> simp [h,term,Finsupp.single_apply,eq_comm]
  simp_rw [hc]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole]

/-- Finite-rank signed-polarization Hilbert function on the *same* real
    orbifold as the SU(4)-holomorphic one. Its Euler factors select
    p−q ≡ 0 mod k, not the total degree p+q ≡ 0 mod k. -/
theorem signed_finiteN_euler_product (n k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (chiralVacuumFunctions n k d)) = (signedEuler n k d).coeff (n,d) := by
  rw [signed_finiteN_hilbert,signedEuler_coefficient,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (signedTableEquiv n k d)

abbrev PairRows (m : ℕ) := {r : Fin 2 → ℕ // ∑ i, r i = m}

theorem pair_degeneracy (m : ℕ) : Nat.card (PairRows m) = m+1 := by
  rw [Nat.card_congr (Sym.equivNatSumOfFintype (Fin 2) m).symm,Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose,Fintype.card_fin,show 2+m-1=m+1 by omega]
  simp

def joinPairRows (u v : Fin 2 → ℕ) : Row := Fin.addCases (motive:=fun _ => ℕ) u v

theorem joinPair_degrees (u v : Fin 2 → ℕ) :
    plusDegree (joinPairRows u v) = ∑ i, u i ∧ minusDegree (joinPairRows u v) = ∑ i, v i := by
  simp only [joinPairRows,plusDegree,minusDegree,Fin.addCases_left,Fin.addCases_right,and_self]

def bidegreeRowsEquiv (a b : ℕ) :
    {r : Row // plusDegree r = a ∧ minusDegree r = b} ≃ PairRows a × PairRows b where
  toFun r := (⟨fun i => r.val (Fin.castAdd 2 i),r.property.1⟩,⟨fun i => r.val (Fin.natAdd 2 i),r.property.2⟩)
  invFun p := ⟨joinPairRows p.1.val p.2.val,((joinPair_degrees ..).1.trans p.1.property),
    ((joinPair_degrees ..).2.trans p.2.property)⟩
  left_inv r := by
    apply Subtype.ext; funext i
    fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp only [joinPairRows,Fin.addCases_left,Fin.addCases_right]

theorem bidegree_row_count (a b : ℕ) :
    Nat.card {r : Row // plusDegree r = a ∧ minusDegree r = b} = (a+1)*(b+1) := by
  rw [Nat.card_congr (bidegreeRowsEquiv a b),Nat.card_prod,pair_degeneracy,pair_degeneracy]

def flavorDegree {d : ℕ} (c : Color 1 d) : Fin (d+1) × Fin (d+1) :=
  (⟨plusDegree c.val,by have := plus_add_minus c.val; have := c.property.1; omega⟩,
   ⟨minusDegree c.val,by have := plus_add_minus c.val; have := c.property.1; omega⟩)

theorem flavorDegree_card (d : ℕ) (m : Fin (d+1) × Fin (d+1)) :
    Nat.card {c : Color 1 d // flavorDegree c = m} =
      if m.1.val+m.2.val ≤ d then (m.1.val+1)*(m.2.val+1) else 0 := by
  by_cases h : m.1.val+m.2.val ≤ d
  · rw [ite_eq_left h]
    let I := {r : Row // plusDegree r = m.1.val ∧ minusDegree r = m.2.val}
    let e : {c : Color 1 d // flavorDegree c = m} ≃ I :=
      { toFun := fun c => ⟨c.val.val,congrArg (fun x : Fin (d+1) × Fin (d+1) => x.1.val) c.property,
          congrArg (fun x : Fin (d+1) × Fin (d+1) => x.2.val) c.property⟩
        invFun := fun r => ⟨⟨r.val,by rw [← plus_add_minus,r.property.1,r.property.2]; exact h,one_dvd _⟩,
          Prod.ext (Fin.ext r.property.1) (Fin.ext r.property.2)⟩
        left_inv := by intro c; rfl
        right_inv := by intro r; rfl }
    exact (Nat.card_congr e).trans (bidegree_row_count ..)
  · rw [ite_eq_right h]
    letI : IsEmpty {c : Color 1 d // flavorDegree c = m} := ⟨fun c => by
      apply h; rw [← c.property]
      exact (plus_add_minus c.val.val).le.trans c.val.property.1⟩
    simp

/-- Grouped product in conventional N=2 letters. A bidegree (a,b) has
    charge a−b and (a+1)(b+1) one-body monomials because there are two
    independent A and two independent B letters. -/
theorem grouped_signed_euler (n k d : ℕ) :
    signedEuler n k d = ∏ m : Fin (d+1) × Fin (d+1),
      geometricFactor n (m.1.val+m.2.val) ^
        (if m.1.val+m.2.val ≤ d ∧ (k:ℤ) ∣ ((m.1.val:ℤ)-m.2.val) then (m.1.val+1)*(m.2.val+1) else 0) := by
  classical
  let E (m : Fin (d+1) × Fin (d+1)) := if (k:ℤ) ∣ ((m.1.val:ℤ)-m.2.val) then geometricFactor n (m.1.val+m.2.val) else 1
  have hh : signedEuler n k d = ∏ c : Color 1 d, E (flavorDegree c) := by
    apply Finset.prod_congr rfl
    intro c _
    change (if (k:ℤ) ∣ chiralCharge c.val then geometricFactor n (rowWeight c.val) else 1) =
      (if (k:ℤ) ∣ chiralCharge c.val then geometricFactor n (plusDegree c.val+minusDegree c.val) else 1)
    rw [plus_add_minus]
  rw [hh,← Fintype.prod_fiberwise' flavorDegree E]
  apply Finset.prod_congr rfl; intro m _
  simp only [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,flavorDegree_card]
  by_cases h₁ : m.1.val+m.2.val ≤ d <;> by_cases h₂ : (k:ℤ) ∣ ((m.1.val:ℤ)-m.2.val) <;> simp [h₁,h₂,E]

theorem N2_chiral_hilbert (n k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (chiralVacuumFunctions n k d)) =
      (∏ m : Fin (d+1) × Fin (d+1), geometricFactor n (m.1.val+m.2.val) ^
        (if m.1.val+m.2.val ≤ d ∧ (k:ℤ) ∣ ((m.1.val:ℤ)-m.2.val)
         then (m.1.val+1)*(m.2.val+1) else 0)).coeff (n,d) := by
  rw [signed_finiteN_euler_product,grouped_signed_euler]

abbrev SignedRows (k d : ℕ) := {r : Row // rowWeight r = d ∧ (k:ℤ) ∣ chiralCharge r}

def singletonChiral (k d : ℕ) (r : SignedRows k d) : ChiralPatterns 1 k d :=
  ⟨onePattern (one_dvd d) ⟨r.val,r.property.1⟩,fun s hs => by
    change s ∈ ({r.val} : Multiset Row) at hs
    exact (Multiset.mem_singleton.mp hs) ▸ r.property.2⟩

theorem singletonChiral_bijective (k d : ℕ) : Function.Bijective (singletonChiral k d) := by
  constructor
  · intro r s h
    have h' : (⟨r.val,r.property.1⟩ : DegreeRows d) = ⟨s.val,s.property.1⟩ :=
      (onePattern_bijective (one_dvd d)).injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun t : DegreeRows d => t.val) h')
  · intro L
    obtain ⟨r,hr⟩ := (onePattern_bijective (one_dvd d)).surjective L.val
    have hm : r.val ∈ L.val.val.val := by rw [← hr]; exact Multiset.mem_singleton_self _
    exact ⟨⟨r.val,r.property,L.property _ hm⟩,Subtype.ext hr⟩

noncomputable instance signedRowsFintype (k d : ℕ) : Fintype (SignedRows k d) :=
  Fintype.ofInjective (singletonChiral k d) (singletonChiral_bijective k d).injective

def plusIndex {k d : ℕ} (r : SignedRows k d) : Fin (d+1) :=
  ⟨plusDegree r.val,by have := plus_add_minus r.val; have := r.property.1; omega⟩

theorem signedRow_fibre (k d : ℕ) (i : Fin (d+1)) :
    Nat.card {r : SignedRows k d // plusIndex r = i} =
      if (k:ℤ) ∣ ((i.val:ℤ)-((d-i.val:ℕ):ℤ)) then (i.val+1)*(d-i.val+1) else 0 := by
  have rest (r : SignedRows k d) (hi : plusIndex r = i) :
      plusDegree r.val = i.val ∧ minusDegree r.val = d-i.val := by
    have ha : plusDegree r.val = i.val := congrArg Fin.val hi
    have hb := (plus_add_minus r.val).trans r.property.1
    omega
  by_cases h : (k:ℤ) ∣ ((i.val:ℤ)-((d-i.val:ℕ):ℤ))
  · rw [ite_eq_left h]
    let e : {r : SignedRows k d // plusIndex r = i} ≃
        {r : Row // plusDegree r = i.val ∧ minusDegree r = d-i.val} :=
      { toFun := fun r => ⟨r.val.val,rest r.val r.property⟩
        invFun := fun r => ⟨⟨r.val,by rw [← plus_add_minus,r.property.1,r.property.2]; exact Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),
          by rw [chiralCharge,r.property.1,r.property.2]; exact h⟩,Fin.ext r.property.1⟩
        left_inv := by intro r; rfl
        right_inv := by intro r; rfl }
    exact (Nat.card_congr e).trans (bidegree_row_count ..)
  · rw [ite_eq_right h]
    letI : IsEmpty {r : SignedRows k d // plusIndex r = i} := ⟨fun r => by
      obtain ⟨ha,hb⟩ := rest r.val r.property
      exact h (by simpa only [chiralCharge,ha,hb] using r.val.property.2)⟩
    simp

theorem chiral_rank_one_hilbert (k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (chiralVacuumFunctions 1 k d)) =
      ∑ i : Fin (d+1), if (k:ℤ) ∣ ((i.val:ℤ)-((d-i.val:ℕ):ℤ)) then (i.val+1)*(d-i.val+1) else 0 := by
  classical
  rw [signed_finiteN_hilbert,← Fintype.card_congr (Equiv.ofBijective _ (singletonChiral_bijective k d)),
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv (plusIndex (k:=k) (d:=d))),Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ => (Nat.card_eq_fintype_card.symm).trans (signedRow_fibre k d i)

/-- For k≥3 there are four holomorphic N=2 quadratic mesons AᵢBⱼ, versus
    zero SU(4)-Y holomorphic quadratic modes and fifteen neutral harmonic
    quadratics in all real coordinates. They are different observables. -/
theorem rank_one_chiral_quadratics (k : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (chiralVacuumFunctions 1 k 2)) = if k=1 ∨ k=2 then 10 else 4 := by
  have hd : (k:ℤ) ∣ (2:ℤ) ↔ k=1 ∨ k=2 := by exact_mod_cast Nat.dvd_prime Nat.prime_two
  rw [chiral_rank_one_hilbert]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  by_cases h : k=1 ∨ k=2
  · have h' := hd.mpr h; norm_num [h,h']
  · have h' := mt hd.mp h; norm_num [h,h']

/-- Two independent color-node Gauss constraints before identifying the
    fluxes. The matter charges are (q,−q), the bare charges (−km,k m').
    Neutrality forces equality of the fluxes rather than presupposing it. -/
theorem rank_one_Chern_Simons_Gauss (k : ℕ) [NeZero k] (r : Row) (m m' : ℤ) :
    chiralCharge r - (k:ℤ)*m = 0 ∧ -chiralCharge r + (k:ℤ)*m' = 0 ↔
    m'=m ∧ chiralCharge r = (k:ℤ)*m := by
  constructor
  · rintro ⟨hr,h'⟩
    exact ⟨mul_left_cancel₀ (show (k:ℤ)≠0 by exact_mod_cast (NeZero.ne k)) (by linarith),
      sub_eq_zero.mp hr⟩
  · rintro ⟨rfl,hr⟩; rw [hr]; simp


/-! ### Rank-one dressed monomials as an algebra, rather than state counts -/

theorem chiralCharge_add (r s : Row) : chiralCharge (r+s) = chiralCharge r + chiralCharge s := by
  simp [chiralCharge,plusDegree,minusDegree,Pi.add_apply,Finset.sum_add_distrib]
  ring

def allowedChiralMonoid (k : ℕ) : AddSubmonoid Row where
  carrier := {r | (k:ℤ) ∣ chiralCharge r}
  zero_mem' := by simp [chiralCharge,plusDegree,minusDegree]
  add_mem' := by
    intro a b ha hb
    change (k:ℤ) ∣ chiralCharge (a+b)
    rw [chiralCharge_add]; exact dvd_add ha hb

/-- Nonnegative matter exponents and one *signed* Laurent exponent for the
    compact dual photon. Its degree-zero monomials satisfy q−km=0. -/
def neutralDressedMonoid (k : ℕ) : AddSubmonoid (Row × ℤ) where
  carrier := {x | chiralCharge x.1 = (k:ℤ)*x.2}
  zero_mem' := by simp [chiralCharge,plusDegree,minusDegree]
  add_mem' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ha hb
    change chiralCharge a = (k:ℤ)*i at ha
    change chiralCharge b = (k:ℤ)*j at hb
    change chiralCharge (a+b) = (k:ℤ)*(i+j)
    rw [chiralCharge_add,ha,hb,mul_add]

def forgetDressing (k : ℕ) : neutralDressedMonoid k →+ allowedChiralMonoid k where
  toFun x := ⟨x.val.1,x.val.2,x.property⟩
  map_zero' := rfl
  map_add' := by intro x y; rfl

theorem forgetDressing_bijective (k : ℕ) [NeZero k] : Function.Bijective (forgetDressing k) := by
  constructor
  · intro x y h; apply Subtype.ext; apply Prod.ext
    · exact congrArg (fun r : allowedChiralMonoid k => r.val) h
    · apply mul_left_cancel₀ (show (k:ℤ)≠0 by exact_mod_cast (NeZero.ne k))
      exact x.property.symm.trans ((congrArg (fun r : allowedChiralMonoid k => chiralCharge r.val) h).trans y.property)
  · rintro ⟨r,m,hm⟩
    exact ⟨⟨(r,m),hm⟩,rfl⟩

def dressingMonoidEquiv (k : ℕ) [NeZero k] : neutralDressedMonoid k ≃+ allowedChiralMonoid k :=
  AddEquiv.ofBijective (forgetDressing k) (forgetDressing_bijective k)

/-- Multiplicative identification of all finite linear combinations of
    Gauss-neutral Laurent matter+dual-photon monomials with the residual
    invariant affine semigroup ring. In particular it respects products
    and the cancellation of opposite magnetic charges. The Laurent-coordinate
    premises are classical, not a derivation of an interacting quantum OPE. -/
def dressingAlgebraEquiv (k : ℕ) [NeZero k] :
    AddMonoidAlgebra ℂ (neutralDressedMonoid k) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (allowedChiralMonoid k) :=
  AddMonoidAlgebra.domCongr ℂ ℂ (dressingMonoidEquiv k)

theorem dressing_on_monomials (k : ℕ) [NeZero k] (r : neutralDressedMonoid k) (c : ℂ) :
    dressingAlgebraEquiv k (AddMonoidAlgebra.single r c) = AddMonoidAlgebra.single (forgetDressing k r) c :=
  AddMonoidAlgebra.domCongr_single .. 

/-- A character trivial on the entire circle has zero integer weight. This
    rules out aliasing a nonzero continuous gauge charge with the finite
    residual selection modulo k. -/
theorem circle_character_zero_iff (q : ℤ) :
    (∀ g : Circle, (g:ℂ)^q = 1) ↔ q=0 := by
  constructor
  · intro h; by_contra hq
    let n := q.natAbs+1
    letI : NeZero n := ⟨Nat.succ_ne_zero _⟩
    have hd : (n:ℤ) ∣ q := (residual_int_character_iff n q).mp (fun g => h g)
    have hn : n ∣ q.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hp : 0 < q.natAbs := Int.natAbs_pos.mpr hq
    have hle := Nat.le_of_dvd hp hn
    dsimp [n] at hle; omega
  · rintro rfl g; simp

def monomialEmbedding {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    AddMonoidAlgebra ℂ S →ₐ[ℂ] AddMonoidAlgebra ℂ M :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ S.subtype

theorem monomialEmbedding_injective {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    Function.Injective (monomialEmbedding S) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

theorem monomialEmbedding_range {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M)
    (P : AddMonoidAlgebra ℂ M) :
    P ∈ (monomialEmbedding S).range ↔ ∀ u, P.coeff u ≠ 0 → u ∈ S := by
  constructor
  · rintro ⟨Q,rfl⟩ u hu; by_contra hn
    have hr : u ∉ Set.range (fun r : S => r.val) := fun ⟨r,e⟩ => hn (e ▸ r.property)
    exact hu (Finsupp.mapDomain_of_notMem_range Q.coeff u hr)
  · intro h
    refine ⟨AddMonoidAlgebra.comapDomain (fun r : S => r.val) Subtype.val_injective P,?_⟩
    apply AddMonoidAlgebra.mapDomain_comapDomain _ Subtype.val_injective
    intro u hu
    exact ⟨⟨u,h u (Finsupp.mem_support_iff.mp hu)⟩,rfl⟩

/-- The actual Laurent-polynomial subalgebra fixed by every gauge circle
    phase character. Its continuous charge is q(r)−km. -/
theorem continuous_dressed_fixed_iff (k : ℕ) (P : AddMonoidAlgebra ℂ (Row × ℤ)) :
    P ∈ (monomialEmbedding (neutralDressedMonoid k)).range ↔
      ∀ (g : Circle) (u : Row × ℤ), (g:ℂ)^(chiralCharge u.1-(k:ℤ)*u.2) * P.coeff u = P.coeff u := by
  rw [monomialEmbedding_range]
  constructor
  · intro h g u; by_cases hz : P.coeff u=0
    · simp [hz]
    · have hu : chiralCharge u.1 = (k:ℤ)*u.2 := h u hz
      rw [hu,sub_self,zpow_zero,one_mul]
  · intro h u hu
    apply sub_eq_zero.mp
    exact (circle_character_zero_iff _).mp fun g => mul_right_cancel₀ hu ((h g u).trans (one_mul _).symm)

theorem residual_covariant_fixed_iff (k : ℕ) [NeZero k] (P : AddMonoidAlgebra ℂ Row) :
    P ∈ (monomialEmbedding (allowedChiralMonoid k)).range ↔
      ∀ (g : residual k) (r : Row), ((g:Circle):ℂ)^(chiralCharge r) * P.coeff r = P.coeff r := by
  rw [monomialEmbedding_range]
  constructor
  · intro h g r; by_cases hz : P.coeff r=0
    · simp [hz]
    · rw [(residual_int_character_iff k _).mpr (h r hz) g,one_mul]
  · intro h r hr
    exact (residual_int_character_iff k _).mp fun g => mul_right_cancel₀ hr ((h g r).trans (one_mul _).symm)

/-- Equivalence of the *embedded ambient subalgebras* cut out by the previous
    fixed-point tests, rather than merely a bijection of labels. -/
def rank_one_dressed_ring_equiv (k : ℕ) [NeZero k] :
    (monomialEmbedding (neutralDressedMonoid k)).range ≃ₐ[ℂ]
      (monomialEmbedding (allowedChiralMonoid k)).range :=
  ((AlgEquiv.ofInjective _ (monomialEmbedding_injective (neutralDressedMonoid k))).symm.trans
    (dressingAlgebraEquiv k)).trans (AlgEquiv.ofInjective _ (monomialEmbedding_injective (allowedChiralMonoid k)))

end
end AdS4CFT3.ABJM.Hilbert
#print axioms AdS4CFT3.ABJM.Hilbert.finiteN_hilbert_grouped
#print axioms AdS4CFT3.ABJM.Hilbert.first_holomorphic_level
#print axioms AdS4CFT3.ABJM.Hilbert.second_holomorphic_level

#print axioms AdS4CFT3.ABJM.Hilbert.chiral_phase_selection
#print axioms AdS4CFT3.ABJM.Hilbert.unique_dressing_flux

#print axioms AdS4CFT3.ABJM.Hilbert.signed_finiteN_hilbert

#print axioms AdS4CFT3.ABJM.Hilbert.N2_chiral_hilbert
#print axioms AdS4CFT3.ABJM.Hilbert.rank_one_chiral_quadratics
#print axioms AdS4CFT3.ABJM.Hilbert.rank_one_Chern_Simons_Gauss

#print axioms AdS4CFT3.ABJM.Hilbert.rank_one_dressed_ring_equiv
#print axioms AdS4CFT3.ABJM.Hilbert.continuous_dressed_fixed_iff
