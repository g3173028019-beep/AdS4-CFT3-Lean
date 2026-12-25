import AdS4CFT3.TwistedABJMInfinityEscapeCompactness
import AdS4CFT3.TwistedABJMReciprocalEscapeGraph
/-! # Small holonomies and compact normalized reciprocal shapes
This applies finite-dimensional compactness to the inverted spectrum.
Unlike merely taking x↦x⁻¹ in the original Bethe equations, the proof
keeps the same physical fugacities and identifies all exterior links
by ratios of converging inverse roots. Consequently the precise
nonresonance condition also controls approach to zero. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

def inverseRadius (x y:J→ℂ):ℝ:=cartanRadius (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)
def unitInverseSpectrum (x y:J→ℂ):WholeTuple J:=
  unitSpectrum (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)

theorem inverse_spectrum_unit_norm (x y:J→ℂ)(nx:∀i,x i≠0):
    ‖unitInverseSpectrum x y‖=1:=exact_unit_spectrum _ _ (fun i=>inv_ne_zero (nx i))

theorem inverse_normalization_recovers_physical_root (x y:J→ℂ)(nx:∀i,x i≠0)
    (v:J⊕J):wholeSpectrum x y v=(inverseRadius x y:ℂ)⁻¹*(unitInverseSpectrum x y v)⁻¹:=by
  have E:=congrArg Inv.inv (normalized_cartesian_reconstruction
    (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹) (fun i=>inv_ne_zero (nx i)) v)
  rw [mul_inv] at E
  cases v <;>simpa only [wholeSpectrum,Sum.elim_inl,Sum.elim_inr,inv_inv,inverseRadius,unitInverseSpectrum] using E

set_option maxHeartbeats 500000 in
theorem no_zero_without_a_discrete_resonance (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(t:ℕ→ℂ)(x y:ℕ→J→ℂ)
    (ht:Tendsto t atTop (𝓝 0))
    (S:∀n,solutions k τ (pairedMass a b (t n)) (x n) (y n))
    (R:∀n,configurationRegular (pairedMass a b (t n)) (x n) (y n))
    (escape:Tendsto (fun n=>inverseRadius (x n) (y n)) atTop atTop):
    ∃m:ℕ,0<m ∧ m≤Fintype.card J ∧ ∃q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))=1:=by
  let normalized(n:ℕ):WholeTuple J:=unitInverseSpectrum (x n) (y n)
  obtain ⟨φ,w,mono,normw,conv⟩:=compact_unit_shape_subsequence (fun n i=>(x n i)⁻¹) (fun n j=>(y n j)⁻¹)
    (fun n i=>inv_ne_zero ((R n).1 i))
  have some_nonzero:∃v:J⊕J,w v≠0:=by
    by_contra! H
    have E:w=0:=funext H
    rw [E,norm_zero] at normw;exact zero_ne_one normw
  obtain ⟨v,nv⟩:=some_nonzero
  let x₁(n:ℕ):J→ℂ:=x (φ n)
  let y₁(n:ℕ):J→ℂ:=y (φ n)
  let t₁(n:ℕ):ℂ:=t (φ n)
  let scaleSeq (n:ℕ):ℂ:=(inverseRadius (x₁ n) (y₁ n):ℂ)⁻¹
  let X(n:ℕ)(i:J):ℂ:=normalized (φ n) (.inl i)
  let Z(n:ℕ)(j:J):ℂ:=normalized (φ n) (.inr j)
  let χ(i:J):ℂ:=w (.inl i)
  let ψ(j:J):ℂ:=w (.inr j)
  have scale:∀ᶠn in atTop,(∀i,x₁ n i=scaleSeq n*(X n i)⁻¹) ∧ (∀j,y₁ n j=scaleSeq n*(Z n j)⁻¹):=
    .of_forall (fun n=>⟨fun i=>inverse_normalization_recovers_physical_root (x₁ n) (y₁ n) (R (φ n)).1 (.inl i),
      fun j=>inverse_normalization_recovers_physical_root (x₁ n) (y₁ n) (R (φ n)).1 (.inr j)⟩)
  have sn:∀ᶠn in atTop,scaleSeq n≠0:=.of_forall (fun n=>inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (positive_cartan_radius _ _ (fun i=>inv_ne_zero ((R (φ n)).1 i))).ne'))
  have radial:Tendsto scaleSeq atTop (𝓝 0):=by
    have E:Tendsto (fun n:ℕ=>(inverseRadius (x₁ n) (y₁ n))⁻¹) atTop (𝓝 (0:ℝ)):=
      tendsto_inv_atTop_zero.comp (escape.comp mono.tendsto_atTop)
    have B:=Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)).tendsto.comp E
    change Tendsto (fun n:ℕ=>Complex.ofReal ((inverseRadius (x₁ n) (y₁ n))⁻¹)) atTop (𝓝 (Complex.ofReal 0)) at B
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero] using B
  have NX(i:J):Tendsto (fun n=>X n i) atTop (𝓝 (χ i)):=by
    have T:ContinuousAt (fun p:WholeTuple J=>p (.inl i)) w:=(continuous_apply (Sum.inl i:J⊕J)).continuousAt
    exact T.tendsto.comp conv
  have NZ(j:J):Tendsto (fun n=>Z n j) atTop (𝓝 (ψ j)):=by
    have T:ContinuousAt (fun p:WholeTuple J=>p (.inr j)) w:=(continuous_apply (Sum.inr j:J⊕J)).continuousAt
    exact T.tendsto.comp conv
  have nv':Sum.elim χ ψ v≠0:=by cases v <;>exact nv
  have ht₁:Tendsto t₁ atTop (𝓝 0):=ht.comp mono.tendsto_atTop
  have hs₁:∀ᶠn:ℕ in atTop,solutions k τ (pairedMass a b (t₁ n)) (x₁ n) (y₁ n):=.of_forall (fun n=>S (φ n))
  have hr₁:∀ᶠn:ℕ in atTop,(∀i,x₁ n i≠0) ∧ ∀j,y₁ n j≠0:=.of_forall (fun n=>⟨(R (φ n)).1,(R (φ n)).2.1⟩)
  exact inverse_normalized_zero_family_forced_resonance (F:=(atTop:Filter ℕ)) k hk na nb nt t₁ ht₁ x₁ y₁ X Z χ ψ scaleSeq hs₁ scale sn hr₁
    radial NX NZ v nv'

theorem mirror_bounded_sequence_excludes_zero (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1)
    (t:ℕ→ℂ)(x y:ℕ→J→ℂ)(ht:Tendsto t atTop (𝓝 0))
    (S:∀n,solutions k τ (pairedMass a b (t n)) (x n) (y n))
    (R:∀n,configurationRegular (pairedMass a b (t n)) (x n) (y n)):
    ¬Tendsto (fun n=>inverseRadius (x n) (y n)) atTop atTop:=by
  intro e
  obtain ⟨m,pos,bd,q,H⟩:=no_zero_without_a_discrete_resonance k hk na nb nt t x y ht S R e
  exact NR m pos bd q H

#print axioms no_zero_without_a_discrete_resonance
end AdS4CFT3.Twisted.CyclicSector.Star

