import AdS4CFT3.D4FluxActualTensorPolynomialTT
import AdS4CFT3.D4FluxWeakSpectralExhaustion

/-! # Actual tensor-valued Haar Hilbert space and full ordinary harmonic layers

A genuine Cartesian symmetric two-tensor has 64 scalar
coefficient functions before imposing symmetry and tangency.
Their Hilbert space is the actual finite PiLp Haar L² sum,
not a formal SO(8) direct sum. Every ordinary angular
degree layer consists exactly of restrictions of degree-n
coefficientwise homogeneous harmonic polynomials. A single
coordinate insertion proves density of all layers from the
checked scalar harmonic density, and scalar Green gives
mutual orthogonality. This supplies the unconstrained
Hilbert spectral resolution for the intrinsic TT problem. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis euler lap degree)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualAmbientFormEvaluation (coeff reconstruct)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualExteriorBasisCreation (basis_empty)
open D4FluxActualTensorPolynomialTT
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_injective_hom wrong_coeff_zero)
open D4FluxActualHaarHarmonicOrthogonality (layer layer_finite different_degree total_layers)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open scoped TensorProduct InnerProductSpace

abbrev Idx:=Axis×Axis
abbrev HT:=PiLp 2 (fun _:Idx=>H 0)
def coords:HT≃ₗ[ℂ] (Idx→H 0):=(PiLp.continuousLinearEquiv 2 ℂ _).toLinearEquiv
def scalarRep:P→ₗ[ℂ] H 0:=(restrict 0).comp scalarEmbed
def tensorRep:Field→ₗ[ℂ] HT:=
  coords.symm.toLinearMap.comp (LinearMap.pi fun i=>scalarRep.comp (LinearMap.proj i))
theorem tensor_coordinate (T:Field) (i:Idx):coords (tensorRep T) i=scalarRep (T i):=rfl
theorem scalarEmbed_of_grade_zero {T:Form} (h:degree actual T=0):
    scalarEmbed (coeff ∅ T)=T:=by
  conv_rhs => rw [←reconstruct T]
  -- Only the empty exterior component contributes.
  rw [Finset.sum_eq_single (∅:S)]
  · rw [scalarEmbed_apply,basis_empty]
  · intro s _ hs
    have H:s.card≠0:=fun e=>hs (Finset.card_eq_zero.mp e)
    rw [wrong_coeff_zero (p:=0) (by simpa using h) H,TensorProduct.zero_tmul]
  · simp
theorem scalar_harmonic_embed (n:ℕ) (f:P):
    scalarHarmonic n f↔scalarEmbed f∈harmonic actual (n:ℂ) 0:=by
  rw [harmonic_mem]
  constructor
  · rintro ⟨he,hl⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [scalarEmbed_euler,he,map_smul]
    · rw [scalarEmbed_grade,zero_smul]
    · rw [scalarEmbed_lap,hl,map_zero]
  · rintro ⟨⟨he,_⟩,hl⟩
    refine ⟨scalarEmbed_inj ?_,scalarEmbed_inj ?_⟩
    · rwa [←scalarEmbed_euler,map_smul]
    · rwa [←scalarEmbed_lap,map_zero]
theorem scalarHaar_rep (n:ℕ) (v:H 0):
    v∈layer 0 n↔∃f:P,scalarHarmonic n f∧scalarRep f=v:=by
  constructor
  · rintro ⟨T,hT,rfl⟩
    have E:=scalarEmbed_of_grade_zero (T:=T) (by simpa using ((harmonic_mem actual _ _ _).mp hT).1.2)
    exact ⟨coeff ∅ T,(scalar_harmonic_embed _ _).mpr (by rwa [E]),by change restrict 0 (scalarEmbed (coeff ∅ T))=_;rw [E]⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨scalarEmbed f,(scalar_harmonic_embed _ _).mp hf,rfl⟩
theorem scalarRep_injective_hom {n:ℕ} {f g:P} (hf:scalarEuler f=(n:ℂ) • f) (hg:scalarEuler g=(n:ℂ) • g)
    (E:scalarRep f=scalarRep g):f=g:=by
  apply scalarEmbed_inj
  exact restrict_injective_hom n 0 (by rw [scalarEmbed_euler,hf,map_smul])
    (by rw [scalarEmbed_euler,hg,map_smul]) (by simp [scalarEmbed_grade]) (by simp [scalarEmbed_grade]) E

def tensorLayer (n:ℕ):Submodule ℂ HT:=
  (Submodule.pi Set.univ (fun _:Idx=>layer 0 n)).map coords.symm.toLinearMap
theorem tensorLayer_mem (n:ℕ) (v:HT):v∈tensorLayer n↔∀i:Idx,coords v i∈layer 0 n:=by
  constructor
  · rintro ⟨f,hf,rfl⟩ i
    simpa using hf i (Set.mem_univ i)
  · intro h
    exact ⟨coords v,fun i _=>h i,coords.symm_apply_apply v⟩
theorem tensorLayer_rep (n:ℕ) (v:HT):v∈tensorLayer n↔∃T:Field,tensorHarmonic n T∧tensorRep T=v:=by
  rw [tensorLayer_mem]
  constructor
  · intro h
    choose f hf he using fun i=> (scalarHaar_rep n (coords v i)).mp (h i)
    refine ⟨f,hf,coords.injective ?_⟩
    funext i
    exact he i
  · rintro ⟨T,hT,rfl⟩ i
    exact (scalarHaar_rep _ _).mpr ⟨T i,hT i,rfl⟩
instance tensorLayer_finite (n:ℕ):Module.Finite ℂ (tensorLayer n):=by
  let V:=∀i:Idx,layer 0 n
  let f:V→ₗ[ℂ] HT:=coords.symm.toLinearMap.comp
    (LinearMap.pi fun i=>(layer 0 n).subtype.comp (LinearMap.proj i))
  have E:LinearMap.range f=tensorLayer n:=by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      exact (tensorLayer_mem _ _).mpr (fun i=>(g i).2)
    · intro v hv
      exact ⟨fun i=>⟨coords v i,(tensorLayer_mem _ _).mp hv i⟩,coords.symm_apply_apply v⟩
  rw [←E]
  exact LinearMap.finiteDimensional_range f
theorem tensor_inner (u v:HT):inner ℂ u v=∑i:Idx,inner ℂ (coords u i) (coords v i):=PiLp.inner_apply _ _
theorem tensor_layers_orthogonal {n m:ℕ} (h:n≠m) {u v:HT} (hu:u∈tensorLayer n) (hv:v∈tensorLayer m):
    inner ℂ u v=0:=by
  rw [tensor_inner]
  exact Finset.sum_eq_zero (fun i _=>different_degree h ((tensorLayer_mem _ _).mp hu i) ((tensorLayer_mem _ _).mp hv i))
def insert (i:Idx) (v:H 0):HT:=coords.symm (Pi.single (M:=fun _:Idx=>H 0) i v)
theorem insert_layer {n:ℕ} {v:H 0} (i:Idx) (h:v∈layer 0 n):insert i v∈tensorLayer n:=by
  apply (tensorLayer_mem _ _).mpr
  intro j
  change (Pi.single (M:=fun _:Idx=>H 0) i v) j∈layer 0 n
  by_cases E:j=i
  · subst j;simpa
  · simpa [Pi.single_eq_of_ne E] using (layer 0 n).zero_mem
theorem insert_inner (i:Idx) (v:H 0) (u:HT):inner ℂ (insert i v) u=inner ℂ v (coords u i):=by
  rw [tensor_inner,Finset.sum_eq_single i]
  · simp [insert]
  · intro j _ h
    change inner ℂ ((Pi.single (M:=fun _:Idx=>H 0) i v) j) (coords u j)=0
    rw [Pi.single_eq_of_ne h,inner_zero_left]
  · simp
theorem tensor_total:(⨆n:ℕ,tensorLayer n).topologicalClosure=⊤:=by
  let S:Submodule ℂ HT:=(⨆n:ℕ,tensorLayer n).topologicalClosure
  have hclosed:IsClosed (S:Set HT):=Submodule.isClosed_topologicalClosure _
  letI:CompleteSpace S:=hclosed.completeSpace_coe
  apply (Submodule.orthogonal_eq_bot_iff (K:=S)).mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  apply coords.injective
  funext i
  change coords u i=0
  apply D4FluxWeakSpectralExhaustion.dense_annihilator (layer 0) (total_layers 0) (coords u i)
  intro n v hv
  rw [←insert_inner i v u]
  exact Submodule.inner_right_of_mem_orthogonal
    ((Submodule.le_topologicalClosure _) ((le_iSup tensorLayer n) (insert_layer i hv))) hu
end D4FluxActualTensorHaarHarmonicLayers
#print axioms AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers.tensor_total
