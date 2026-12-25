import AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces

/-! # Exact Cartan-refined ordinary monogenic rank recurrence

Restrict the independently verified genuine harmonic Fischer
isomorphism to the four simultaneous actual Cartan characters.
Both its true lower/upper maps and the inverse field
reconstruction preserve the required individual charges. The
actual finite-dimensional harmonic multiplicity is therefore
the sum of the degree-(n+1) ordinary monogenic multiplicity
and the opposite chirality degree-n multiplicity at the same
four weights. No character-table multiplicities are assumed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanOrdinaryFischerRank
open D4FluxActualCartanOrdinaryFischerSpaces
  (cartanField harmonicCartan monoCartan splitCartanMap cartan_slash)
open D4FluxActualOrdinaryRankFromScalarFischer (MS fischerEquiv upperMap lowerMap ground_equal)
open D4FluxActualHarmonicSpinorFiniteSpace (HS)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (slash)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem splitCartan_inj (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Function.Injective (splitCartanMap b n q):=by
  intro f g E
  apply Subtype.ext
  have U:upperMap n f.val=upperMap n g.val:=
    congrArg (fun z:monoCartan b (n+1) q×monoCartan (!b) n q=>z.1.val) E
  have V:lowerMap n f.val=lowerMap n g.val:=
    congrArg (fun z:monoCartan b (n+1) q×monoCartan (!b) n q=>z.2.val) E
  have W:(fischerEquiv b n) ⟨f.val,f.2.1⟩=(fischerEquiv b n) ⟨g.val,g.2.1⟩:=
    Prod.ext (Subtype.ext U) (Subtype.ext V)
  exact congrArg (fun z:HS b (n+1)=>z.val) ((fischerEquiv b n).injective W)

theorem splitCartan_surj (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Function.Surjective (splitCartanMap b n q):=by
  rintro ⟨u,v⟩
  let a:MS b (n+1):=⟨u.val,u.2.1⟩
  let z:MS (!b) n:=⟨v.val,v.2.1⟩
  let w:HS b (n+1):=(fischerEquiv b n).symm (a,z)
  have W:w.val∈cartanField q:=(cartanField q).add_mem u.2.2 (cartan_slash v.2.2)
  let f:harmonicCartan b (n+1) q:=⟨w.val,w.2,W⟩
  refine ⟨f,?_⟩
  have E:(fischerEquiv b n) w=(a,z):=(fischerEquiv b n).apply_symm_apply _
  exact Prod.ext (Subtype.ext (congrArg (fun x:MS b (n+1)×MS (!b) n=>x.1.val) E))
    (Subtype.ext (congrArg (fun x:MS b (n+1)×MS (!b) n=>x.2.val) E))

def true_cartan_fischer (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    harmonicCartan b (n+1) q≃ₗ[ℂ](monoCartan b (n+1) q×monoCartan (!b) n q):=
  LinearEquiv.ofBijective (splitCartanMap b n q) ⟨splitCartan_inj b n q,splitCartan_surj b n q⟩

theorem true_cartan_rank_recursion (b:Bool) (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (monoCartan b (n+1) q)+Module.finrank ℂ (monoCartan (!b) n q)=
      Module.finrank ℂ (harmonicCartan b (n+1) q):=by
  have E:=(true_cartan_fischer b n q).finrank_eq
  rw [Module.finrank_prod] at E
  exact E.symm

theorem true_cartan_ground (b:Bool) (q:Fin 4→ℤ):
    monoCartan b 0 q=harmonicCartan b 0 q:=by
  unfold monoCartan harmonicCartan
  rw [ground_equal]

end D4FluxActualCartanOrdinaryFischerRank
#print axioms AdS4CFT3.D4FluxActualCartanOrdinaryFischerRank.true_cartan_rank_recursion
