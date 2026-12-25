import AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer
import AdS4CFT3.D4FluxActualAllDegreeVectorSpinCoupling

/-! # Actual all-degree ordinary monogenic angular generation by scalar × Fock kets

The finite actual harmonic Weyl coefficient space
consists precisely of true scalar harmonics multiplied by
individual constant Fock kets and summed. Under the
genuine two-term Clifford Fischer splitting, the upper
degree-n+1 projection is onto the actual same-Weyl
monogenic space; the lower degree-n coefficient
projection is onto the opposite-Weyl monogenic space.
The latter has the explicit preimage normal slash of
that monogenic field.

Therefore every state in both actual monogenic angular
families is in the span of the projected scalar ×
constant spinor couplings. This is a true all-degree
surjective angular generation theorem, not an assumed
representation decomposition or a claim that an
individual scalar-spin polarization always gives
nonzero upper and lower components.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinaryPolarizationGeneration
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem upperMap lowerMap upper_in_MS lower_in_MS)
open D4FluxActualScalarSpinHarmonicCoupling (polarize polarize_apply scalar_spin_harmonic constant_chiral slash_chiral)
open D4FluxActualAllDegreeVectorSpinCoupling (basisPolar)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualDiracLaplacianFischer (upper lower harmonic dirac_square)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaPolynomialGrades (mono hom_slash slash_mono)
open D4FluxRaritaWeylCliffordAlgebra (D slash)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def polarizedHS (b:Bool) (n:ℕ) (s:Ket) (f:H n):HS b n:=
  ⟨polarize (basisPolar b s) f.1,(HS_mem b n _).mpr
    ⟨scalar_spin_harmonic ((H_mem n _).mp f.2) _,constant_chiral b _ _ (by
      intro c hc t;simp [basisPolar,hc])⟩⟩

theorem harmonic_polarization_expansion (b:Bool) (n:ℕ) (f:HS b n):
    (∑s:Ket,polarizedHS b n s ⟨f.1 b s,scalar_component n f.1 f.2.1 b s⟩)=f:=by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext c t
  simp only [Finset.sum_apply,polarizedHS,polarize_apply,basisPolar]
  by_cases h:c=b
  · subst c
    simp [Finset.sum_ite_eq',ite_mul]
  · simp [h,f.2.2 c h t]

def upperProjection (b:Bool) (n:ℕ):HS b (n+1)→ₗ[ℂ]MS b (n+1) where
  toFun f:=⟨upperMap n f.1,upper_in_MS b n f⟩
  map_add' f g:=Subtype.ext (map_add (upperMap n) f.1 g.1)
  map_smul' r f:=Subtype.ext (map_smul (upperMap n) r f.1)
def lowerProjection (b:Bool) (n:ℕ):HS b (n+1)→ₗ[ℂ]MS (!b) n where
  toFun f:=⟨lowerMap n f.1,lower_in_MS b n f⟩
  map_add' f g:=Subtype.ext (map_add (lowerMap n) f.1 g.1)
  map_smul' r f:=Subtype.ext (map_smul (lowerMap n) r f.1)

theorem upper_onto (b:Bool) (n:ℕ):Function.Surjective (upperProjection b n):=by
  intro f
  have H:=(MS_mem b (n+1) _).mp f.2
  let u:HS b (n+1):=⟨f.1,f.2.1⟩
  refine ⟨u,Subtype.ext ?_⟩
  change upper actual (n:ℂ) f.1=f.1
  rw [upper,lower,H.1.2,smul_zero,map_zero,sub_zero]

theorem lower_onto (b:Bool) (n:ℕ):Function.Surjective (lowerProjection b n):=by
  intro f
  have H:=(MS_mem (!b) n _).mp f.2
  have T:harmonic actual ((n+1:ℕ):ℂ) (slash actual f.1):=by
    refine ⟨?_,?_⟩
    · rw [Nat.cast_succ]
      exact hom_slash H.1.1
    · rw [←dirac_square,slash_mono actual H.1,map_smul,H.1.2,smul_zero]
  have S:=slash_chiral H.2
  rw [Bool.not_not] at S
  let u:HS b (n+1):=⟨slash actual f.1,(HS_mem b _ _).mpr ⟨T,S⟩⟩
  refine ⟨u,Subtype.ext ?_⟩
  change lower actual (n:ℂ) (slash actual f.1)=f.1
  have NZ:8+2*(n:ℂ)≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  rw [lower,slash_mono actual H.1,smul_smul,inv_mul_cancel₀ NZ,one_smul]

def upperGenerators (b:Bool) (n:ℕ):Set (MS b (n+1)):=
  Set.range (fun x:Ket×H (n+1)=>upperProjection b n (polarizedHS b (n+1) x.1 x.2))
def lowerGenerators (b:Bool) (n:ℕ):Set (MS (!b) n):=
  Set.range (fun x:Ket×H (n+1)=>lowerProjection b n (polarizedHS b (n+1) x.1 x.2))

theorem upper_span (b:Bool) (n:ℕ):Submodule.span ℂ (upperGenerators b n)=⊤:=by
  apply le_antisymm le_top
  intro f _
  obtain ⟨u,rfl⟩:=upper_onto b n f
  rw [←harmonic_polarization_expansion b (n+1) u,map_sum]
  apply Submodule.sum_mem
  intro s _
  apply Submodule.subset_span
  exact ⟨(s,⟨u.1 b s,scalar_component (n+1) u.1 u.2.1 b s⟩),rfl⟩

theorem lower_span (b:Bool) (n:ℕ):Submodule.span ℂ (lowerGenerators b n)=⊤:=by
  apply le_antisymm le_top
  intro f _
  obtain ⟨u,rfl⟩:=lower_onto b n f
  rw [←harmonic_polarization_expansion b (n+1) u,map_sum]
  apply Submodule.sum_mem
  intro s _
  apply Submodule.subset_span
  exact ⟨(s,⟨u.1 b s,scalar_component (n+1) u.1 u.2.1 b s⟩),rfl⟩

end D4FluxActualOrdinaryPolarizationGeneration
#print axioms AdS4CFT3.D4FluxActualOrdinaryPolarizationGeneration.upper_span
#print axioms AdS4CFT3.D4FluxActualOrdinaryPolarizationGeneration.lower_span
