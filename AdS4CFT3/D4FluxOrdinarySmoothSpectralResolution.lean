import AdS4CFT3.D4FluxOrdinaryPolynomialOrbit
import AdS4CFT3.D4FluxOrdinarySphereHilbertCore

/-! # Ordinary smooth spectral exhaustion from actual Green identity

The finite-dimensional polynomial ordinary eigenspaces are dense in
the genuine fixed-Weyl angular L² space. Polynomial representatives
are actual uniform rotation tests, and the Dirac Green identity
applies to any field with its genuine Banach rotation orbit jet.
A nonzero ordinary smooth eigenfield must therefore have one of
the two polynomial eigenvalues and belong to the corresponding
finite polynomial family. Equality in L² is equality of continuous
representatives by the actual measure's full support. This is the
precise ordinary smooth spectral input needed for the inverse TT
component reduction. -/
noncomputable section
namespace AdS4CFT3.D4FluxOrdinarySmoothSpectralResolution
open scoped InnerProductSpace
open D4FluxOrdinarySpinorGreen
open D4FluxOrdinarySphereContinuousCore
open D4FluxOrdinarySphereHilbertCore
open D4FluxOrdinaryPolynomialOrbit (orbit poly_hasOrbit poly_negative poly_positive)
open D4FluxRealSphereAngularMeasure (embed)
open D4FluxWeakSpectralExhaustion (weak exact_eigenspace exhausted)
open D4FluxRaritaActualChiralParity (grading actual_chiral_iff)
open D4FluxRaritaPolynomialChirality (chiral chiral_slash)
open D4FluxRaritaWeylCliffordAlgebra (slash)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaChiralKernelRank (CM CM_mem)

def supported (b:Bool) (f:Fun):Prop:=∀c,c≠b→∀s,f c s=0
theorem poly_support (b:Bool) (f:F) (h:chiral grading b f):supported b (evF f):=by
  intro c hc s
  change D4FluxRealSpherePolynomialDensity.evalPoly (f c s)=0
  rw [(actual_chiral_iff _ _).mp h c hc s,map_zero]
theorem normal_support (b:Bool) (f:F) (h:chiral grading (!b) f):
    supported b (N (evF f)):=by
  rw [N_eval]
  apply poly_support
  simpa only [Bool.not_not] using chiral_slash h
theorem pair_fixed_Weyl (b:Bool) (f g:Fun) (h:supported b f):
    D4FluxOrdinarySpinorGreen.pair f g=inner ℂ (project b f) (project b g):=by
  rw [D4FluxOrdinarySpinorGreen.pair_def,Fintype.sum_prod_type,PiLp.inner_apply]
  rw [Finset.sum_eq_single b]
  · rfl
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro s _
    simp [h c hc s,D4FluxRealSphereRotationalGreen.pair]
  · simp
theorem project_inj_supported (b:Bool) {f g:Fun} (hf:supported b f) (hg:supported b g)
    (H:project b f=project b g):f=g:=by
  have E:f b=g b:=hilbert_inj H
  funext c
  by_cases hc:c=b
  · simpa [hc] using E
  · funext s;rw [hf c hc s,hg c hc s]

/-- Every Hilbert test vector is represented by one actual polynomial
ordinary eigenfield in the fixed output chirality. -/
theorem mode_realization (b:Bool) (i:Index) (v:Hilb) (hv:v∈B b i):
    ∃(f:Fun)(J:Orbit),supported b f ∧HasOrbit f J∧
      angular f J=(eigenvalue i:ℂ) • f∧project b f=v:=by
  rcases i with ⟨p,s⟩
  cases s
  · change v∈LinearMap.range (negRep b p) at hv
    obtain ⟨u,rfl⟩:=hv
    have H:=(CM_mem grading b (p:ℂ) _).mp u.2
    refine ⟨evF u.1,orbit u.1,poly_support b _ H.2,poly_hasOrbit _,?_,rfl⟩
    simpa [eigenvalue] using poly_negative p _ H.1
  · change v∈LinearMap.range (posRep b p) at hv
    obtain ⟨u,rfl⟩:=hv
    have H:=(CM_mem grading (!b) (p:ℂ) _).mp u.2
    refine ⟨N (evF u.1),orbit (slash actual u.1),normal_support b _ H.2,?_,?_,rfl⟩
    · rw [N_eval];exact poly_hasOrbit _
    · simpa [eigenvalue] using poly_positive p _ H.1
theorem weak_of_eigen (b:Bool) (lam:ℝ) (f:Fun) (J:Orbit)
    (H:HasOrbit f J) (he:angular f J=(lam:ℂ) • f):weak (B b) eigenvalue lam (project b f):=by
  intro i v hv
  obtain ⟨g,K,hg,hK,eg,E⟩:=mode_realization b i v hv
  have G:=ordinary_green hK H
  rw [eg,he,pair_smul_left,pair_smul_right,pair_fixed_Weyl b g f hg,E] at G
  rw [show star (eigenvalue i:ℂ)=(eigenvalue i:ℂ) by simp] at G
  rw [sub_mul,G,sub_self]
theorem family_weak (b:Bool) (i:Index) (v:Hilb) (hv:v∈B b i):
    weak (B b) eigenvalue (eigenvalue i) v:=by
  obtain ⟨g,K,_,hK,eg,rfl⟩:=mode_realization b i v hv
  exact weak_of_eigen b _ g K hK eg

def represented (b:Bool) (i:Index) (f:Fun):Prop:=
  if i.2 then ∃u:CM grading (!b) (i.1:ℂ),f=N (evF u.1)
  else ∃u:CM grading b (i.1:ℂ),f=evF u.1
theorem represented_of_mem (b:Bool) (i:Index) (f:Fun) (hf:supported b f)
    (hv:project b f∈B b i):represented b i f:=by
  rcases i with ⟨p,s⟩
  cases s
  · change project b f∈LinearMap.range (negRep b p) at hv
    obtain ⟨u,H⟩:=hv
    have hu:=(CM_mem grading b (p:ℂ) _).mp u.2
    refine ⟨u,?_⟩
    apply project_inj_supported b hf (poly_support b _ hu.2)
    exact H.symm
  · change project b f∈LinearMap.range (posRep b p) at hv
    obtain ⟨u,H⟩:=hv
    have hu:=(CM_mem grading (!b) (p:ℂ) _).mp u.2
    refine ⟨u,?_⟩
    apply project_inj_supported b hf (normal_support b _ hu.2)
    exact H.symm

theorem smooth_exact (b:Bool) (i:Index) (f:Fun) (J:Orbit) (hf:supported b f)
    (H:HasOrbit f J) (he:angular f J=(eigenvalue i:ℂ) • f):represented b i f:=by
  apply represented_of_mem b i f hf
  exact exact_eigenspace (B b) eigenvalue (total b) eigen_injective (family_weak b) i _
    (weak_of_eigen b _ f J H he)
theorem smooth_exhausted (b:Bool) (lam:ℝ) (f:Fun) (J:Orbit) (hf:supported b f)
    (H:HasOrbit f J) (he:angular f J=(lam:ℂ) • f) (hne:f≠0):
    ∃i,lam=eigenvalue i ∧represented b i f:=by
  have Z:project b f≠0:=by
    intro P
    apply hne
    have E:project b f=project b 0:=by rw [P,map_zero]
    exact project_inj_supported b hf (by intro c hc s;rfl) E
  obtain ⟨i,hi,Hmem⟩:=exhausted (B b) eigenvalue (total b) eigen_injective
    (family_weak b) lam _ (weak_of_eigen b lam f J H he) Z
  exact ⟨i,hi,represented_of_mem b i f hf Hmem⟩
end D4FluxOrdinarySmoothSpectralResolution
#print axioms AdS4CFT3.D4FluxOrdinarySmoothSpectralResolution.smooth_exhausted
#print axioms AdS4CFT3.D4FluxOrdinarySmoothSpectralResolution.smooth_exact
