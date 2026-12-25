import AdS4CFT3.D4FluxActualVectorSpinCoexactBridge
import AdS4CFT3.D4FluxActualTensorHarmonicCoordinates

/-! # Exact finite all-degree vector × constant-spinor source of the TT RS kernel

The genuine ambient tangential/coclosed harmonic vector
coefficients form a finite-dimensional submodule of
the earlier actual harmonic vector space. Its eight Fock
copies assemble injectively into the fixed-output-Weyl
spinor-vector fields by summing the genuine products
with the constant occupation basis polarizations.

The assembled fields already satisfy actual degree,
tangency, scalar harmonicity and divergence. The only
additional constraint for the true transverse monogenic
RS kernel is the actual ambient componentwise Dirac
operator. Every true chiral transverse monogenic field
has a unique preimage in this finite vector-spinor source
kernel, by the independently proved coefficient recovery
and vector coexact bridge. No arbitrary product is assumed
to already solve the spinor equation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorSpinFiniteSource
open D4FluxActualAllDegreeVectorSpinCoupling
open D4FluxActualTensorPolynomialTT (VecField)
open D4FluxActualTensorVectorHarmonic (V V_mem vN vD vN_add vD_add vN_smul vD_smul)
open D4FluxActualTensorHarmonicCoordinates (vector_finite)
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize polarize_apply supported)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D tangency)
open D4FluxRaritaPolynomialGrades (mono hom hom_sum)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false

def normalMap:VecField→ₗ[ℂ]P where
  toFun:=vN
  map_add':=vN_add
  map_smul':=vN_smul
def divMap:VecField→ₗ[ℂ]P where
  toFun:=vD
  map_add':=vD_add
  map_smul':=vD_smul

def vectorSource (n:ℕ):Submodule ℂ VecField:=V n⊓LinearMap.ker normalMap⊓LinearMap.ker divMap
theorem vectorSource_mem (n:ℕ) (v:VecField):
    v∈vectorSource n↔vectorHarmonic n v:=by
  change (v∈V n∧vN v=0)∧vD v=0↔_
  rw [V_mem]
  unfold vectorHarmonic
  tauto
instance source_finite (n:ℕ):Module.Finite ℂ (vectorSource n):=by
  letI:Module.Finite ℂ (V n):=vector_finite n
  exact Submodule.finiteDimensional_of_le ((show vectorSource n≤V n⊓LinearMap.ker normalMap from inf_le_left).trans inf_le_left)

def polarizationMap (η:Spin):VecField→ₗ[ℂ]SpinVector where
  toFun:=polarization η
  map_add' v w:=by funext i;exact map_add (polarize η) (v i) (w i)
  map_smul' a v:=by funext i;exact map_smul (polarize η) a (v i)

def assemble (c:Bool) (n:ℕ):(Ket→vectorSource n)→ₗ[ℂ]SpinVector where
  toFun v:=∑s:Ket,polarization (basisPolar c s) (v s).1
  map_add' v w:=by
    change ∑s:Ket,polarizationMap (basisPolar c s) (v s+w s).1=
      ∑s:Ket,polarizationMap (basisPolar c s) (v s).1+∑s:Ket,polarizationMap (basisPolar c s) (w s).1
    simp only [Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' a v:=by
    change ∑s:Ket,polarizationMap (basisPolar c s) (a • v s).1=
      a • ∑s:Ket,polarizationMap (basisPolar c s) (v s).1
    simp only [Submodule.coe_smul,map_smul,Finset.smul_sum]

theorem assemble_apply (c:Bool) (n:ℕ) (v:Ket→vectorSource n):
    assemble c n v=∑s:Ket,polarization (basisPolar c s) (v s).1:=rfl
theorem recover_component (c:Bool) (n:ℕ) (v:Ket→vectorSource n) (s:Ket):
    coefficient (assemble c n v) c s=(v s).1:=by
  funext i
  simp only [coefficient,assemble_apply,Finset.sum_apply,polarization,polarize_apply,basisPolar]
  simp [Finset.sum_ite_eq',ite_mul]
theorem assemble_inj (c:Bool) (n:ℕ):Function.Injective (assemble c n):=by
  intro v w H
  funext s
  apply Subtype.ext
  have E:=congrArg (fun z:SpinVector=>coefficient z c s) H
  simpa only [recover_component] using E

theorem assembled_tangency (c:Bool) (n:ℕ) (v:Ket→vectorSource n):
    tangency actual (assemble c n v)=0:=by
  rw [assemble_apply]
  unfold tangency
  simp only [Finset.sum_apply,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  exact polarized_tangent ((vectorSource_mem n _).mp (v s).2) (basisPolar c s)
theorem assembled_homogeneity (c:Bool) (n:ℕ) (v:Ket→vectorSource n) (i:Axis):
    hom actual (n:ℂ) (assemble c n v i):=by
  rw [assemble_apply,Finset.sum_apply]
  exact hom_sum _ (fun s=>(polarized_harmonic ((vectorSource_mem n _).mp (v s).2) (basisPolar c s) i).1)
theorem assembled_chirality (c:Bool) (n:ℕ) (v:Ket→vectorSource n) (i:Axis):
    supported c (assemble c n v i):=by
  intro b hb t
  simp [assemble_apply,polarization,polarize_apply,basisPolar,hb]

def componentDirac:SpinVector→ₗ[ℂ]SpinVector:=
  LinearMap.pi (fun i=> (D actual).comp (LinearMap.proj i))

def transverseSource (c:Bool) (n:ℕ):Submodule ℂ (Ket→vectorSource n):=
  LinearMap.ker (componentDirac.comp (assemble c n))

theorem source_constraint_iff (c:Bool) (n:ℕ) (v:Ket→vectorSource n):
    v∈transverseSource c n↔∀i,mono actual (n:ℂ) (assemble c n v i):=by
  change componentDirac (assemble c n v)=0↔_
  constructor
  · intro E i
    exact ⟨assembled_homogeneity c n v i,congrFun E i⟩
  · intro E
    funext i
    exact (E i).2

theorem actual_transverse_preimage (c:Bool) (n:ℕ) (w:SpinVector)
    (hm:∀i,mono actual (n:ℂ) (w i)) (ht:tangency actual w=0) (hc:∀i,supported c (w i)):
    ∃!v:Ket→vectorSource n,v∈transverseSource c n∧assemble c n v=w:=by
  let v:Ket→vectorSource n:=fun s=>⟨coefficient w c s,(vectorSource_mem n _).mpr (true_vector_components hm ht c s)⟩
  have E:assemble c n v=w:=actual_chiral_expansion c w hc
  have F:v∈transverseSource c n:=(source_constraint_iff c n v).mpr (by rw [E];exact hm)
  refine ⟨v,⟨F,E⟩,?_⟩
  intro u hu
  exact assemble_inj c n (hu.2.trans E.symm)

theorem source_angular_layers (c:Bool) (n:ℕ) (v:transverseSource c (n+1)) (s:Ket):
    D4FluxActualHaarFormHilbertRestriction.restrict 1
      (D4FluxActualVectorSpinCoexactBridge.vectorForm (v.1 s).1)∈
        D4FluxActualCoexactFormLayers.coexactLayer n 1:=
  D4FluxActualVectorSpinCoexactBridge.actual_coexact_membership
    ((vectorSource_mem (n+1) _).mp (v.1 s).2)

end D4FluxActualVectorSpinFiniteSource
#print axioms AdS4CFT3.D4FluxActualVectorSpinFiniteSource.actual_transverse_preimage
