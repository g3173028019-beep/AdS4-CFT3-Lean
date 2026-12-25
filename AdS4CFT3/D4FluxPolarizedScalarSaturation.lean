import AdS4CFT3.D4FluxCylinderScalarPDE
import AdS4CFT3.D4FluxHolomorphicGNOStacks

/-! # Why saturated single-flavor scalar letters live on equal-flux tiles

On the paired common-flavor rotating saddle, the transverse charged
scalar PDE fixes each positive-frequency mode. A free product of a
single positive-R holomorphic species saturates E=R precisely when no
letter jumps between unequal GNO labels and each shell is at its bottom.
This supplies the dynamical restriction behind the tile polynomial
classification. We assume the usual additive weak-oscillator grading
and R=1/2 per positive letter. No inference about spinful short
multiplets, all graviton states, or exact interacting anomalous
dimensions follows from this spin-zero calculation. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolarizedScalarSaturation
open Matrix Complex
open OneLoop.Frame OneLoop.MatrixModes MonopoleHorizontal MonopoleHopf
open D4FluxRotatingGauss (Gauss)
open D4FluxMagneticLaplacian (jmag total up down)
open D4FluxEdgeHiggsCancellation (oneFlavor mSq)
open D4FluxCylinderScalarPDE (wave equation positive_frequency)
structure Letter (N:ℕ) where
  source:Fin N
  target:Fin N
  shell:ℕ
def jump {N:ℕ} (m:Fin N→ℤ) (e:Letter N):ℤ:=m e.source-m e.target
def defect {N:ℕ} (m:Fin N→ℤ) (e:Letter N):ℝ:=jmag (jump m e) e.shell
def solves {N:ℕ} (k:ℝ) (z:Fin N→ℂ) (m:Fin N→ℤ) (e:Letter N)
    (h:Fin (total (jump m e) e.shell+1)) (ω:ℝ):Prop:=
  let p:=jump m e
  let f:=poly (weight (total p e.shell) h.val) (up p e.shell) (down p e.shell)
  ∀ t:ℝ,∀q:S3,equation (mSq k (oneFlavor (z e.source)) (oneFlavor (z e.target))) (wave ω f) t q.val=0
theorem shell_energy {N:ℕ} {k τ:ℝ} (hk:k≠0) (z:Fin N→ℂ) (m:Fin N→ℤ)
    (saddle:∀i,Gauss k (oneFlavor (z i)) (m i) (m i) τ) (e:Letter N)
    (h:Fin (total (jump m e) e.shell+1)) (ω:ℝ) (pos:0≤ω):
    solves k z m e h ω ↔ ω=defect m e+1/2 :=
  positive_frequency hk (saddle e.source) (saddle e.target) e.shell h ω pos
theorem nonneg {N:ℕ} (m:Fin N→ℤ) (e:Letter N):0≤defect m e:=by unfold defect jmag;positivity
theorem equal_flux {N:ℕ} (m:Fin N→ℤ) (e:Letter N):
    defect m e=0 ↔ m e.source=m e.target ∧ e.shell=0 := by
  unfold defect jmag;constructor
  · intro h
    have a:((jump m e).natAbs:ℝ)=0:=by nlinarith [show 0≤(e.shell:ℝ) by positivity,show 0≤((jump m e).natAbs:ℝ) by positivity]
    have b:(e.shell:ℝ)=0:=by linarith
    have c:(jump m e).natAbs=0:=by exact_mod_cast a
    have s:e.shell=0:=by exact_mod_cast b
    exact ⟨sub_eq_zero.mp (Int.natAbs_eq_zero.mp c),s⟩
  · rintro ⟨q,l⟩;simp [jump,q,l]
theorem saturated {N L:ℕ} {k τ:ℝ} (hk:k≠0) (z:Fin N→ℂ) (m:Fin N→ℤ)
    (saddle:∀i,Gauss k (oneFlavor (z i)) (m i) (m i) τ) (e:Fin L→Letter N)
    (h:∀l,Fin (total (jump m (e l)) (e l).shell+1)) (ω:Fin L→ℝ) (pos:∀l,0≤ω l)
    (pde:∀l,solves k z m (e l) (h l) (ω l)):
    ((L:ℝ)/2≤∑l,ω l) ∧ ((∑l,ω l)=(L:ℝ)/2 ↔ ∀l,m (e l).source=m (e l).target ∧ (e l).shell=0) := by
  have w:∀l,ω l=defect m (e l)+1/2:=fun l=>(shell_energy hk z m saddle (e l) (h l) (ω l) (pos l)).mp (pde l)
  have sum:(∑l,ω l)=(∑l,defect m (e l))+(L:ℝ)/2:=by simp [w,Finset.sum_add_distrib];ring
  have p:0≤∑l,defect m (e l):=Finset.sum_nonneg fun l _=>nonneg m (e l)
  constructor
  · linarith
  · constructor
    · intro v l;have q:(∑l,defect m (e l))=0:=by linarith
      exact (equal_flux ..).mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _=>nonneg m (e i))).mp q l (Finset.mem_univ l))
    · intro z;have q:(∑l,defect m (e l))=0:=Finset.sum_eq_zero fun l _=>(equal_flux ..).mpr (z l)
      linarith
end AdS4CFT3.D4FluxPolarizedScalarSaturation
#print axioms AdS4CFT3.D4FluxPolarizedScalarSaturation.saturated
