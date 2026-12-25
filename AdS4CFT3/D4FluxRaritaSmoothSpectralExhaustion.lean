import AdS4CFT3.D4FluxOrdinarySmoothSpectralResolution
import AdS4CFT3.D4FluxRaritaSmoothPolynomialLift

/-! # Exhaustion of genuine transverse spherical eigenmodes

There is no homogeneous ansatz in the input. A continuous spinor-vector
field carries the projected tangent derivative of each ambient component;
the rotation-orbit condition records genuine uniform derivatives along the
actual sphere rotations. The geometrically defined covariant Rarita Dirac
agrees with ordinary Dirac on all components because gamma-trace vanishes.
The actual Hilbert spectral resolution then gives monogenic representatives
at one common integer degree and branch. Tangency uniquely lifts those
components to the prior exact polynomial transverse kernel.

In particular no degree-zero mode, fractional level, or missing additional
smooth eigenbranch survives. The output is the unique actual kernel
representative, not merely an abstract eigenvalue list. This result covers
eigenfields with the specified first derivative regularity; it does not
assert completeness of an arbitrary distributional RS operator domain. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaSmoothSpectralExhaustion
open D4FluxRaritaSmoothPolynomialLift
open D4FluxOrdinarySmoothSpectralResolution
open D4FluxOrdinarySphereContinuousCore (Fun N N_at N_square evF)
open D4FluxOrdinarySpinorGreen (Orbit HasOrbit angular)
open D4FluxOrdinaryPolynomialOrbit (atPoint angular_at at_evF at_smul)
open D4FluxRaritaOrdinaryComponentReduction (TTJet raritaD divergence)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxRaritaPolynomialFieldJets (G G_full Spin evaluate)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaActualTowerRank (Kernel valueMap)
open D4FluxRaritaActualTowerPhysicalResidual (positiveMap)
open D4FluxAmbientSphereCliffordSplit (normal intrinsic)
open D4FluxRealSpherePolynomialDensity (coord)
open D4FluxOrdinarySphereHilbertCore (Index eigenvalue)

def field (W:Axis→Fun):Field:=fun n a=>atPoint (W a) n
def orbitJet (J:Axis→Axis→Fun) (a:Axis):Orbit:=fun i j c s=>
  coord i * J j a c s - coord j * J i a c s

structure Data (b:Bool) where
  W:Axis→Fun
  J:Axis→Axis→Fun
  chirality:∀a,supported b (W a)
  tangent:tangent (field W)
  radial_zero:∀n a,(∑i,complexify n.1 i • atPoint (J i a) n)=0
  diff_tangent:∀n i,(∑a,complexify n.1 a • atPoint (J i a) n)= -field W n i
  trace_zero:∀n,(∑i,intrinsic G (complexify n.1) i (field W n i))=0
  hasOrbit:∀a,HasOrbit (W a) (orbitJet J a)

def jet {b:Bool} (d:Data b) (n:Sphere):TTJet G (complexify n.1) where
  w:=field d.W n
  J:=fun i a=>atPoint (d.J i a) n
  value_tangent:=d.tangent n
  radial_zero:=d.radial_zero n
  diff_tangent:=d.diff_tangent n
  trace_zero:=d.trace_zero n

theorem TT_angular {b:Bool} (d:Data b) (n:Sphere) (a:Axis):
    atPoint (angular (d.W a) (orbitJet d.J a)) n=raritaD (jet d n) a:=by
  rw [angular_at,D4FluxOrdinaryRotationalDirac.TT_orbital (jet d n) G_full (complex_unit n)]
  rfl

def eigen {b:Bool} (d:Data b) (e:ℝ):Prop:=
  ∀n a,raritaD (jet d n) a=(e:ℂ) • field d.W n a

theorem angular_eigen {b:Bool} {d:Data b} {e:ℝ} (h:eigen d e) (a:Axis):
    angular (d.W a) (orbitJet d.J a)=(e:ℂ) • d.W a:=by
  funext c s;ext n
  exact congrFun (congrFun ((TT_angular d n a).trans (h n a)) c) s

theorem negative_component {b:Bool} (d:Data b) (p:ℕ)
    (r:∀a,represented b (p,false) (d.W a)):component p b (field d.W):=by
  intro a
  obtain ⟨f,hf⟩:=r a
  refine ⟨f,?_⟩
  intro n
  rw [field,hf,at_evF]
  rfl

theorem positive_component {b:Bool} (d:Data b) (p:ℕ)
    (r:∀a,represented b (p,true) (d.W a)):component p (!b) (normalField (field d.W)):=by
  intro a
  obtain ⟨f,hf⟩:=r a
  refine ⟨f,?_⟩
  intro n
  have H:N (d.W a)=evF f.1:=by rw [hf,N_square]
  have E:=congrArg (fun g:Fun=>atPoint g n) H
  rw [at_evF] at E
  exact E.symm.trans (N_at (d.W a) n)

theorem exhausted {b:Bool} (d:Data b) (e:ℝ) (h:eigen d e)
    (hne:field d.W≠0):
    (∃p:ℕ,0<p ∧ e= -((p:ℝ)+7/2) ∧
      ∃!u:Kernel p b,valueMap p b u=field d.W) ∨
    (∃p:ℕ,0<p ∧ e=(p:ℝ)+7/2 ∧
      ∃!u:Kernel p (!b),positiveMap p b u=field d.W):=by
  have H:∃a,d.W a≠0:=by
    by_contra! E
    apply hne
    funext n a
    rw [field,E a];rfl
  obtain ⟨a,ha⟩:=H
  obtain ⟨⟨p,s⟩,he,_⟩:=smooth_exhausted b e _ _
    (d.chirality a) (d.hasOrbit a) (angular_eigen h a) ha
  have R (a:Axis):represented b (p,s) (d.W a):=by
    apply smooth_exact b (p,s) _ _ (d.chirality a) (d.hasOrbit a)
    rw [←he]
    exact angular_eigen h a
  cases s
  · apply Or.inl
    have hc:=negative_component d p R
    have hp:0<p:=by
      by_contra! P
      have Z:p=0:=Nat.eq_zero_of_le_zero P
      subst p
      exact hne (negative_bottom_zero b _ d.tangent hc)
    exact ⟨p,hp,by simpa [eigenvalue] using he,lift_negative p b _ d.tangent hc⟩
  · apply Or.inr
    have hc:=positive_component d p R
    have hp:0<p:=by
      by_contra! P
      have Z:p=0:=Nat.eq_zero_of_le_zero P
      subst p
      exact hne (positive_bottom_zero b _ d.tangent hc)
    exact ⟨p,hp,by simpa [eigenvalue] using he,lift_positive p b _ d.tangent hc⟩
end D4FluxRaritaSmoothSpectralExhaustion
#print axioms AdS4CFT3.D4FluxRaritaSmoothSpectralExhaustion.exhausted
