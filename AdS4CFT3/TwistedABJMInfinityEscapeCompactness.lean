import AdS4CFT3.TwistedABJMConnectedEscapeExclusion
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! # From an unbounded genuine sequence to a balanced resonant cluster
A sequence of nonzero Cartan spectra is normalized by its full
complex tuple norm. On a finite-dimensional sphere the normalized
spectra have a convergent subsequence with a nonzero limiting
coordinate. Thus the isolated-cluster resonance theorem applies
to any sequence whose largest holonomy runs to infinity as the
balanced mass approaches the reciprocal surface. No prior choice
of color ordering or dominant saddle is needed. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

abbrev WholeTuple (J:Type*):=J⊕J→ℂ
def wholeSpectrum (x y:J→ℂ):WholeTuple J:=Sum.elim x y
def cartanRadius (x y:J→ℂ):ℝ:=‖wholeSpectrum x y‖
def unitSpectrum (x y:J→ℂ):WholeTuple J:=
  ((cartanRadius x y:ℂ)⁻¹) • wholeSpectrum x y

theorem positive_cartan_radius (x y:J→ℂ)(nx:∀i,x i≠0):0<cartanRadius x y:=by
  have nz:wholeSpectrum x y≠0:=by
    intro e;obtain ⟨i⟩:=‹Nonempty J›
    exact nx i (congrFun e (.inl i))
  exact norm_pos_iff.mpr nz

theorem exact_unit_spectrum (x y:J→ℂ)(nx:∀i,x i≠0):‖unitSpectrum x y‖=1:=by
  have p:=positive_cartan_radius x y nx
  rw [unitSpectrum,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,←cartanRadius]
  exact inv_mul_cancel₀ p.ne'

theorem normalized_cartesian_reconstruction (x y:J→ℂ)(nx:∀i,x i≠0):
    ∀v: J⊕J,wholeSpectrum x y v=(cartanRadius x y:ℂ)*unitSpectrum x y v:=by
  have nz:(cartanRadius x y:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive_cartan_radius x y nx).ne'
  intro v;change wholeSpectrum x y v=(cartanRadius x y:ℂ)*((cartanRadius x y:ℂ)⁻¹*wholeSpectrum x y v)
  rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul]

theorem compact_unit_shape_subsequence
    (x y:ℕ→J→ℂ)(nx:∀n i,x n i≠0):
    ∃(φ:ℕ→ℕ)(w:WholeTuple J),StrictMono φ ∧ ‖w‖=1 ∧
      Tendsto (fun n=>unitSpectrum (x (φ n)) (y (φ n))) atTop (𝓝 w):=by
  let normalized(n:ℕ):WholeTuple J:=unitSpectrum (x n) (y n)
  let sphere:=Metric.sphere (0:WholeTuple J) 1
  have compact:IsCompact sphere:=isCompact_sphere _ _
  have onSphere(n:ℕ):normalized n∈sphere:=by
    simpa [sphere,Metric.mem_sphere,dist_eq_norm] using exact_unit_spectrum (x n) (y n) (nx n)
  obtain ⟨w,hw,φ,mono,conv⟩:=compact.tendsto_subseq onSphere
  have normw:‖w‖=1:=by simpa [sphere,Metric.mem_sphere,dist_eq_norm] using hw
  exact ⟨φ,w,mono,normw,conv⟩

set_option maxHeartbeats 500000 in
theorem no_infinity_without_a_discrete_resonance (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(t:ℕ→ℂ)(x y:ℕ→J→ℂ)
    (ht:Tendsto t atTop (𝓝 0))
    (S:∀n,solutions k τ (pairedMass a b (t n)) (x n) (y n))
    (R:∀n,configurationRegular (pairedMass a b (t n)) (x n) (y n))
    (escape:Tendsto (fun n=>cartanRadius (x n) (y n)) atTop atTop):
    ∃m:ℕ,0<m ∧ m≤Fintype.card J ∧ ∃q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))=1:=by
  let normalized(n:ℕ):WholeTuple J:=unitSpectrum (x n) (y n)
  obtain ⟨φ,w,mono,normw,conv⟩:=compact_unit_shape_subsequence x y (fun n=>(R n).1)
  have some_nonzero:∃v:J⊕J,w v≠0:=by
    by_contra! H
    have E:w=0:=funext H
    rw [E,norm_zero] at normw;exact zero_ne_one normw
  obtain ⟨v,nv⟩:=some_nonzero
  let x₁(n:ℕ):J→ℂ:=x (φ n)
  let y₁(n:ℕ):J→ℂ:=y (φ n)
  let t₁(n:ℕ):ℂ:=t (φ n)
  let scaleSeq (n : ℕ):ℂ:=(cartanRadius (x₁ n) (y₁ n):ℂ)
  let X(n:ℕ)(i:J):ℂ:=normalized (φ n) (.inl i)
  let Z(n:ℕ)(j:J):ℂ:=normalized (φ n) (.inr j)
  let ξ(i:J):ℂ:=w (.inl i)
  let η(j:J):ℂ:=w (.inr j)
  have scale:∀ᶠn in atTop,(∀i,x₁ n i=scaleSeq n*X n i) ∧ (∀j,y₁ n j=scaleSeq n*Z n j):=
    .of_forall (fun n=>⟨fun i=>normalized_cartesian_reconstruction (x₁ n) (y₁ n) (R (φ n)).1 (.inl i),
      fun j=>normalized_cartesian_reconstruction (x₁ n) (y₁ n) (R (φ n)).1 (.inr j)⟩)
  have sn:∀ᶠn in atTop,scaleSeq n≠0:=.of_forall (fun n=>Complex.ofReal_ne_zero.mpr (positive_cartan_radius _ _ (R (φ n)).1).ne')
  have radial:Tendsto (fun n=>(scaleSeq n)⁻¹) atTop (𝓝 0):=by
    have E:Tendsto (fun n:ℕ=>(cartanRadius (x₁ n) (y₁ n))⁻¹) atTop (𝓝 (0:ℝ)):=
      tendsto_inv_atTop_zero.comp (escape.comp mono.tendsto_atTop)
    have B:=Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)).tendsto.comp E
    change Tendsto (fun n:ℕ=>Complex.ofReal ((cartanRadius (x₁ n) (y₁ n))⁻¹)) atTop (𝓝 (Complex.ofReal 0)) at B
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero] using B
  have NX(i:J):Tendsto (fun n=>X n i) atTop (𝓝 (ξ i)):=by
    have T:ContinuousAt (fun p:WholeTuple J=>p (.inl i)) w:=(continuous_apply (Sum.inl i:J⊕J)).continuousAt
    exact T.tendsto.comp conv
  have NZ(j:J):Tendsto (fun n=>Z n j) atTop (𝓝 (η j)):=by
    have T:ContinuousAt (fun p:WholeTuple J=>p (.inr j)) w:=(continuous_apply (Sum.inr j:J⊕J)).continuousAt
    exact T.tendsto.comp conv
  have nv':Sum.elim ξ η v≠0:=by cases v <;>exact nv
  have ht₁:Tendsto t₁ atTop (𝓝 0):=ht.comp mono.tendsto_atTop
  have hs₁:∀ᶠn:ℕ in atTop,solutions k τ (pairedMass a b (t₁ n)) (x₁ n) (y₁ n):=.of_forall (fun n=>S (φ n))
  have hr₁:∀ᶠn:ℕ in atTop,(∀i,x₁ n i≠0) ∧ ∀j,y₁ n j≠0:=.of_forall (fun n=>⟨(R (φ n)).1,(R (φ n)).2.1⟩)
  exact normalized_escaping_family_forced_resonance (F:=(atTop:Filter ℕ)) k hk na nb nt t₁ ht₁ x₁ y₁ X Z ξ η scaleSeq hs₁ scale sn hr₁
    (Or.inr radial) NX NZ v nv'

theorem bounded_sequence_excludes_infinity (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1)
    (t:ℕ→ℂ)(x y:ℕ→J→ℂ)(ht:Tendsto t atTop (𝓝 0))
    (S:∀n,solutions k τ (pairedMass a b (t n)) (x n) (y n))
    (R:∀n,configurationRegular (pairedMass a b (t n)) (x n) (y n)):
    ¬Tendsto (fun n=>cartanRadius (x n) (y n)) atTop atTop:=by
  intro e
  obtain ⟨m,pos,bd,q,H⟩:=no_infinity_without_a_discrete_resonance k hk na nb nt t x y ht S R e
  exact NR m pos bd q H

#print axioms no_infinity_without_a_discrete_resonance
end AdS4CFT3.Twisted.CyclicSector.Star

