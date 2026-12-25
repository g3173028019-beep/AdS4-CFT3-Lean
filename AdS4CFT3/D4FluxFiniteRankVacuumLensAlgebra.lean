import AdS4CFT3.D4FluxTorusLensRestriction

/-! # Whole finite-rank chiral vacuum algebra on unordered lens points

Start with honest polynomials in four polarized variables per
brane and require invariance under the independent residual gauge
rotations and simultaneous Weyl permutations. This condition
includes coincident branes. Their restrictions form a faithful
algebra of functions on Symⁿ(S⁷/Zₖ), preserving all products,
cross-brane terms, and inhomogeneous expressions. It also realizes
the existing signed finite-N Hilbert/Euler coefficients on the
actual compact angular configuration space. This is a boundary
vacuum-coordinate ring, not a reconstruction of full interacting
monopole OPEs off the moduli space. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteRankVacuumLensAlgebra
open ABJM Gravity
open ABJM.Hilbert (Polys physicalChiralCoords chiralGradedPiece chiralVacuumFunctions signedEuler)
open D4FluxTorusLensRestriction (values unordered includeLens diagonal separates)
def value {n:ℕ} (p:Polys n) (x:Fin n→C4):ℂ:=MvPolynomial.eval (physicalChiralCoords x) p
def invariant (n k:ℕ):Subalgebra ℂ (Polys n) where
  carrier:={p|∀x y:Fin n→C4,diagonalSpectrum k x=diagonalSpectrum k y→value p x=value p y}
  mul_mem':=by intro p q P Q x y e;simp only [value,map_mul];exact congrArg₂ (·*·) (P x y e) (Q x y e)
  add_mem':=by intro p q P Q x y e;simp only [value,map_add];exact congrArg₂ (·+·) (P x y e) (Q x y e)
  algebraMap_mem':=by intro c x y _;simp [value]
theorem compact_weyl (n k:ℕ) (p:Polys n):p∈invariant n k ↔
    ∀(π:Equiv.Perm (Fin n)) (g:Fin n → residual k) (x:Fin n→C4),value p (fun i=>g i • x (π i))=value p x := by
  constructor
  · intro h π g x;exact h _ x ((diagonalSpectrum_eq_iff _ _).mpr ⟨π,g,fun _=>rfl⟩)
  · intro h x y e
    obtain ⟨π,g,a⟩:=(diagonalSpectrum_eq_iff _ _).mp e
    rw [←funext a];exact h π g y
def choose {n:ℕ} (k:ℕ) (x:Sym (Lens k) n):Fin n→C4:=Classical.choose (diagonalSpectrum_surjective n k (x.map (includeLens k)))
theorem chosen {n:ℕ} (k:ℕ) (x:Sym (Lens k) n):diagonalSpectrum k (choose k x)=x.map (includeLens k):=
  Classical.choose_spec (diagonalSpectrum_surjective n k (x.map (includeLens k)))
def realize (n k:ℕ):invariant n k→ₐ[ℂ](Sym (Lens k) n→ℂ) where
  toFun p:=fun x=>value p.val (choose k x)
  map_zero':=by funext x;simp [value]
  map_one':=by funext x;simp [value]
  map_add' p q:=by funext x;change MvPolynomial.eval _ (p.val+q.val)=_;simp [value]
  map_mul' p q:=by funext x;change MvPolynomial.eval _ (p.val*q.val)=_;simp [value]
  commutes' c:=by funext x;simp [value]
theorem on_spheres {n k:ℕ} (p:invariant n k) (x:Fin n→SevenSphere):
    realize n k p (unordered k x)=MvPolynomial.eval (values x) p.val := by
  exact p.property _ _ ((chosen k (unordered k x)).trans (diagonal k x))
theorem faithful (n k:ℕ):Function.Injective (realize n k) := by
  intro p q e;apply Subtype.ext;apply separates;intro x
  rw [←on_spheres p x,←on_spheres q x,e]
def restriction (n k d:ℕ) [NeZero k]:chiralGradedPiece n k d→ₗ[ℂ](Sym (Lens k) n→ℂ) where
  toFun p:=fun x=>chiralVacuumFunctions n k d p (x.map (includeLens k))
  map_add' p q:=by funext x;simp
  map_smul' r p:=by funext x;simp
theorem restricted {n k d:ℕ} [NeZero k] (p:chiralGradedPiece n k d) (s:Fin n→SevenSphere):
    restriction n k d p (unordered k s)=MvPolynomial.eval (values s) p.val := by
  change chiralVacuumFunctions n k d p ((unordered k s).map _)=_
  rw [diagonal,ABJM.Hilbert.chiralVacuum_diagonal];rfl
theorem graded_faithful (n k d:ℕ) [NeZero k]:Function.Injective (restriction n k d) := by
  intro p q h;apply Subtype.ext;apply separates;intro x;rw [←restricted p x,←restricted q x,h]
theorem finite_rank_dimension (n k d:ℕ) [NeZero k]:
    Module.finrank ℂ (LinearMap.range (restriction n k d))=(signedEuler n k d).coeff (n,d) := by
  rw [LinearMap.finrank_range_of_inj (graded_faithful n k d),←LinearMap.finrank_range_of_inj (ABJM.Hilbert.chiralVacuum_injective n k d)]
  exact ABJM.Hilbert.signed_finiteN_euler_product n k d
theorem represents {n k d:ℕ} [NeZero k] (p:chiralGradedPiece n k d):
    ∃!P:invariant n k,P.val=p.val ∧ realize n k P=restriction n k d p := by
  let P:invariant n k:=⟨p.val,ABJM.Hilbert.chiral_eval_respects_orbits p⟩
  refine ⟨P,⟨rfl,?_⟩,fun Q h=>Subtype.ext h.1⟩
  funext x
  rw [show realize n k P x=value p.val (choose k x) by rfl]
  change value p.val (choose k x)=chiralVacuumFunctions n k d p (x.map (includeLens k))
  rw [←chosen k x,ABJM.Hilbert.chiralVacuum_diagonal];rfl
end AdS4CFT3.D4FluxFiniteRankVacuumLensAlgebra
#print axioms AdS4CFT3.D4FluxFiniteRankVacuumLensAlgebra.faithful
#print axioms AdS4CFT3.D4FluxFiniteRankVacuumLensAlgebra.finite_rank_dimension
