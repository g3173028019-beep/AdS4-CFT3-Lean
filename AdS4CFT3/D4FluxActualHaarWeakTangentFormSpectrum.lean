import AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality
import AdS4CFT3.D4FluxAmbientHarmonicFormWeakTests
import AdS4CFT3.D4FluxActualHaarFormGradientAdjoint
import AdS4CFT3.D4FluxWeakTTClosedSpectralSpan

/-! # Complete genuine weak L² tangential coclosed form spectrum on S⁷

The physical grade-(p+1) Hilbert subspace annihilates all
actual polynomial normal-wedge and derivative tests of
grade p. Every scalar harmonic layer projection preserves
the test space: the normal top correction and its lower
derivative each lie in one harmonic layer and are themselves
tests. The actual round Haar normal adjoint then recovers
polynomial tangency in each projected layer, using the true
homogeneous restriction injection. Conversely each
tangential harmonic form annihilates both test classes by
genuine angular Green. The bounded finite projections and
their totality give exact equality of the whole closed
physical span with the actual weak L² annihilator. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarWeakTangentFormSpectrum
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 50000
open D4FluxAmbientFormOscillator (degree euler exterior radial wedgeRadial)
open D4FluxAmbientFormGradeShift (degree_radial euler_radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_radius restrict_injective_hom)
open D4FluxActualHaarHarmonicOrthogonality (layer layer_finite different_degree total_layers)
open D4FluxAmbientTangentialHarmonicFormLift (tangentHarmonic tangent_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem derivative_harmonic)
open D4FluxAmbientHarmonicFormWeakTests (allTests harmonicTests tests_eq wedgeTop wedgeTop_apply wedge_top_harmonic top_wedge_is_test)
open D4FluxActualFormRadialHarmonicDecomposition (gradeOnly gradeOnly_mem)
open D4FluxActualHaarExteriorAdjoint (normal_adjoint)
open D4FluxActualHaarFormGradientAdjoint (derivative_weak_zero)
open D4FluxActualFormLaplacianSurjectivity (negative_euler_zero)
open scoped InnerProductSpace

local instance layerComplete (p n:ℕ):CompleteSpace (layer p n):=by
  letI:FiniteDimensional ℂ (layer p n):=layer_finite p n
  exact FiniteDimensional.complete ℂ _
local instance layerProjection (p n:ℕ):(layer p n).HasOrthogonalProjection:=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (layer p n)
def tests (p:ℕ):Submodule ℂ (H (p+1)):=allTests (restrict (p+1)) p
def weak (p:ℕ):Submodule ℂ (H (p+1)):=(tests p)ᗮ

theorem normal_test {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    restrict (p+1) (wedgeRadial actual T)∈tests p:=by
  exact Submodule.mem_sup.mpr ⟨_,⟨T,(gradeOnly_mem _ _).mpr h,rfl⟩,0,Submodule.zero_mem _,add_zero _⟩
theorem deRham_test {p:ℕ} {T:Form} (h:degree actual T=(p:ℂ) • T):
    restrict (p+1) (exterior actual T)∈tests p:=by
  exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,_,⟨T,(gradeOnly_mem _ _).mpr h,rfl⟩,zero_add _⟩

theorem layer_test_projection {p n:ℕ} (m:ℕ) {v:H (p+1)} (hv:v∈layer (p+1) n)
    (ht:v∈tests p):(layer (p+1) m).starProjection v∈tests p:=by
  by_cases hm:n=m
  · subst m;rw [(layer (p+1) n).starProjection_eq_self_iff.mpr hv];exact ht
  · have E:(layer (p+1) m).starProjection v=0:=by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
      intro w hw
      rw [sub_zero]
      exact different_degree hm hv hw
    rw [E]
    exact Submodule.zero_mem _
theorem derivative_projection {p n:ℕ} (m:ℕ) {T:Form} (h:T∈harmonic actual (n:ℂ) (p:ℂ)):
    (layer (p+1) m).starProjection (restrict (p+1) (exterior actual T))∈tests p:=by
  have H:=(harmonic_mem actual _ _ _).mp h
  by_cases hn:n=0
  · subst n
    have E:=((harmonic_mem actual _ _ _).mp (derivative_harmonic actual h)).1.1
    have Z:exterior actual T=0:=negative_euler_zero E (by norm_num)
    rw [Z,map_zero,map_zero]
    exact Submodule.zero_mem _
  · have hN:exterior actual T∈harmonic actual ((n-1:ℕ):ℂ) ((p+1:ℕ):ℂ):=by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn),Nat.cast_add]
      exact derivative_harmonic actual h
    exact layer_test_projection m ⟨_,hN,rfl⟩ (deRham_test H.1.2)
theorem normal_projection {p n:ℕ} (m:ℕ) {T:Form} (h:T∈harmonic actual (n:ℂ) (p:ℂ)):
    (layer (p+1) m).starProjection (restrict (p+1) (wedgeRadial actual T))∈tests p:=by
  have hn:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
  have hN:wedgeTop (n:ℂ) T∈harmonic actual ((n+1:ℕ):ℂ) ((p+1:ℕ):ℂ):=by
    push_cast
    exact wedge_top_harmonic h hn
  have ht:restrict (p+1) (wedgeTop (n:ℂ) T)∈tests p:=by
    rw [tests,tests_eq _ (restrict_radius (p+1))]
    exact top_wedge_is_test _ (restrict_radius (p+1)) h
  have Q:restrict (p+1) (wedgeRadial actual T)=restrict (p+1) (wedgeTop (n:ℂ) T)+
      (1/(2*((n:ℂ)+3)):ℂ) • restrict (p+1) (exterior actual T):=by
    rw [wedgeTop_apply,map_sub,map_smul,restrict_radius,sub_add_cancel]
  rw [Q,map_add,map_smul]
  exact (tests p).add_mem (layer_test_projection m ⟨_,hN,rfl⟩ ht)
    ((tests p).smul_mem _ (derivative_projection m h))
theorem projection_tests (p m:ℕ) (v:H (p+1)) (h:v∈tests p):
    (layer (p+1) m).starProjection v∈tests p:=by
  have ht:v∈harmonicTests (restrict (p+1)) p:=by
    rwa [←tests_eq _ (restrict_radius (p+1))]
  have incl:harmonicTests (restrict (p+1)) p≤
      (tests p).comap (layer (p+1) m).starProjection.toLinearMap:=by
    apply iSup_le
    intro n
    apply sup_le
    · rintro _ ⟨T,hT,rfl⟩
      exact normal_projection m hT
    · rintro _ ⟨T,hT,rfl⟩
      exact derivative_projection m hT
  exact incl ht

def physicalLayer (p n:ℕ):Submodule ℂ (H (p+1)):=
  (tangentHarmonic actual (n:ℂ) ((p+1:ℕ):ℂ)).map (restrict (p+1))
theorem tangent_from_weak {p n:ℕ} {v:H (p+1)} (hv:v∈layer (p+1) n∧v∈weak p):v∈physicalLayer p n:=by
  obtain ⟨T,hT,rfl⟩:=hv.1
  have H:=(harmonic_mem actual _ _ _).mp hT
  have hR:degree actual (radial actual T)=(p:ℂ) • radial actual T:=by
    rw [degree_radial,H.1.2,Nat.cast_add,map_smul]
    module
  have N:=Submodule.inner_right_of_mem_orthogonal (normal_test hR) hv.2
  rw [normal_adjoint p hR H.1.2] at N
  have E:restrict p (radial actual T)=0:=inner_self_eq_zero.mp N
  have heR:euler actual (radial actual T)=((n+1:ℕ):ℂ) • radial actual T:=by
    push_cast
    rw [euler_radial,H.1.1,map_smul]
    module
  have Z:radial actual T=0:=restrict_injective_hom (n+1) p heR (by simp) hR (by simp)
    (by simpa using E)
  exact ⟨T,(tangent_mem actual _ _ _).mpr ⟨H,Z⟩,rfl⟩
theorem weak_from_tangent {p n:ℕ} {v:H (p+1)} (h:v∈physicalLayer p n):v∈layer (p+1) n⊓weak p:=by
  obtain ⟨U,hU,rfl⟩:=h
  have H:=(tangent_mem actual _ _ _).mp hU
  refine ⟨⟨U,(harmonic_mem actual _ _ _).mpr H.1,rfl⟩,?_⟩
  change restrict (p+1) U∈(tests p)ᗮ
  apply ((tests p).mem_orthogonal _).mpr
  intro w hw
  obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hw
  obtain ⟨T,hT,rfl⟩:=ha
  obtain ⟨V,hV,rfl⟩:=hb
  rw [inner_add_left]
  change inner ℂ (restrict (p+1) (wedgeRadial actual T)) (restrict (p+1) U)+
    inner ℂ (restrict (p+1) (exterior actual V)) (restrict (p+1) U)=0
  rw [normal_adjoint p ((gradeOnly_mem _ _).mp hT) H.1.1.2,H.2,map_zero,inner_zero_right,
    derivative_weak_zero ((gradeOnly_mem _ _).mp hV) hU,zero_add]
theorem exact_layer (p n:ℕ):layer (p+1) n⊓weak p=physicalLayer p n:=
  le_antisymm (fun _ h=>tangent_from_weak h) (fun _ h=>weak_from_tangent h)
theorem complete_weak (p:ℕ):(⨆n:ℕ,physicalLayer p n).topologicalClosure=weak p:=by
  have E:=D4FluxWeakTTClosedSpectralSpan.complete (layer (p+1)) (tests p) (total_layers (p+1))
    (projection_tests p)
  unfold D4FluxWeakTTClosedSpectralSpan.finished D4FluxWeakTTClosedSpectralSpan.modes at E
  change (⨆n:ℕ,layer (p+1) n⊓weak p).topologicalClosure=weak p at E
  simpa only [exact_layer] using E
end D4FluxActualHaarWeakTangentFormSpectrum
#print axioms AdS4CFT3.D4FluxActualHaarWeakTangentFormSpectrum.projection_tests
#print axioms AdS4CFT3.D4FluxActualHaarWeakTangentFormSpectrum.exact_layer
#print axioms AdS4CFT3.D4FluxActualHaarWeakTangentFormSpectrum.complete_weak
