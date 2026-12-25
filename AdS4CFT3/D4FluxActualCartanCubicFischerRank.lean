import AdS4CFT3.D4FluxActualCartanSpinProjectionCartesian
import AdS4CFT3.D4FluxActualCartanMonogenicHaarRank
import AdS4CFT3.D4FluxActualCubicSpinorRank

/-! # Actual cubic Dirac tangency target at full Cartan weight

The original cubic Dirac kernel splits into its genuine
harmonic degree-(n+1) remainder and radius squared times
its genuine degree-(n-1) monogenic last component. The
true Cartan character is invariant under the actual D
and normal slash, hence their radius-square composition.
Restrict the already verified real Fischer equivalence
and count both independently derived full-weight pieces.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanCubicFischerRank
open D4FluxActualCartanSpinProjectionCartesian (actual_cartan_radius)
open D4FluxActualCartanOrdinaryFischerSpaces (cartanField harmonicCartan monoCartan cartan_dirac)
open D4FluxActualCartanMonogenicHaarRank (monoMultiplicity true_monogenic_rank)
open D4FluxActualCartanHarmonicSpinRank (harmonicMultiplicity true_harmonic_spin_cartan_rank)
open D4FluxActualCubicSpinorRank (Cube CMap restMap C_in_MS rest_in_HS splitEquiv restMap_apply CMap_apply)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualHarmonicSpinorFiniteSpace (HS)
open D4FluxRaritaCubicFischerSplit (Cpart rest)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (D radius2)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def cubeCartan (b:Bool) (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ F:=Cube b n⊓cartanField q

theorem last_cartan_selected {q:Fin 4→ℤ} {f:F} (n:ℕ) (H:f∈cartanField q):
    CMap n f∈cartanField q:=by
  rw [CMap_apply]
  unfold Cpart
  exact (cartanField q).smul_mem _ (cartan_dirac (cartan_dirac H))

theorem rest_cartan_selected {q:Fin 4→ℤ} {f:F} (n:ℕ) (H:f∈cartanField q):
    restMap n f∈cartanField q:=by
  change f-radius2 actual (CMap n f)∈cartanField q
  exact (cartanField q).sub_mem H (actual_cartan_radius (last_cartan_selected n H))

def cubicCartanSplit (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    cubeCartan b n q→ₗ[ℂ](harmonicCartan b (n+1) q×monoCartan b (n-1) q) where
  toFun f:=⟨⟨restMap n f.val,rest_in_HS b n ⟨f.val,f.2.1⟩,rest_cartan_selected n f.2.2⟩,
    ⟨CMap n f.val,C_in_MS b n hn ⟨f.val,f.2.1⟩,last_cartan_selected n f.2.2⟩⟩
  map_add' f g:=Prod.ext (Subtype.ext (map_add (restMap n) _ _)) (Subtype.ext (map_add (CMap n) _ _))
  map_smul' a f:=Prod.ext (Subtype.ext (map_smul (restMap n) _ _)) (Subtype.ext (map_smul (CMap n) _ _))

theorem cubicCartan_inj (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    Function.Injective (cubicCartanSplit b n hn q):=by
  intro f g E
  apply Subtype.ext
  have U:restMap n f.val=restMap n g.val:=congrArg (fun x:harmonicCartan b (n+1) q×monoCartan b (n-1) q=>x.1.val) E
  have V:CMap n f.val=CMap n g.val:=congrArg (fun x:harmonicCartan b (n+1) q×monoCartan b (n-1) q=>x.2.val) E
  have W:(splitEquiv b n hn) ⟨f.val,f.2.1⟩=(splitEquiv b n hn) ⟨g.val,g.2.1⟩:=
    Prod.ext (Subtype.ext U) (Subtype.ext V)
  exact congrArg (fun z:Cube b n=>z.val) ((splitEquiv b n hn).injective W)

theorem cubicCartan_surj (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    Function.Surjective (cubicCartanSplit b n hn q):=by
  rintro ⟨u,v⟩
  let a:HS b (n+1):=⟨u.val,u.2.1⟩
  let z:MS b (n-1):=⟨v.val,v.2.1⟩
  let w:Cube b n:=(splitEquiv b n hn).symm (a,z)
  have E:splitEquiv b n hn w=(a,z):=(splitEquiv b n hn).apply_symm_apply _
  have A:restMap n w.val=u.val:=congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.1.val) E
  have B:CMap n w.val=v.val:=congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.2.val) E
  rw [restMap_apply,rest] at A
  rw [CMap_apply] at B
  rw [B] at A
  have J:w.val=u.val+radius2 actual v.val:=sub_eq_iff_eq_add.mp A
  have W:w.val∈cartanField q:=by rw [J];exact (cartanField q).add_mem u.2.2 (actual_cartan_radius v.2.2)
  let f:cubeCartan b n q:=⟨w.val,w.2,W⟩
  refine ⟨f,?_⟩
  exact Prod.ext (Subtype.ext (congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.1.val) E))
    (Subtype.ext (congrArg (fun x:HS b (n+1)×MS b (n-1)=>x.2.val) E))

def cubicCartanEquiv (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    cubeCartan b n q≃ₗ[ℂ](harmonicCartan b (n+1) q×monoCartan b (n-1) q):=
  LinearEquiv.ofBijective (cubicCartanSplit b n hn q) ⟨cubicCartan_inj b n hn q,cubicCartan_surj b n hn q⟩

theorem cube_cartan_finite (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):Module.Finite ℂ (cubeCartan b n q):=
  Module.Finite.equiv (cubicCartanEquiv b n hn q).symm

theorem true_cubic_cartan_rank (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    Module.finrank ℂ (cubeCartan b n q)=harmonicMultiplicity b (n+1) q+monoMultiplicity q (n-1) b:=by
  rw [(cubicCartanEquiv b n hn q).finrank_eq,Module.finrank_prod,true_harmonic_spin_cartan_rank,true_monogenic_rank]

end D4FluxActualCartanCubicFischerRank
#print axioms AdS4CFT3.D4FluxActualCartanCubicFischerRank.true_cubic_cartan_rank
