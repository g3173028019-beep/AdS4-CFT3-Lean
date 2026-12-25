import AdS4CFT3.SpinorEigenDensity
import AdS4CFT3.L2HopfProjection
/-! Full L² completeness for both polynomial Dirac branches. The target
is the independently defined ae-equivariant Weyl spinor space on the
actual sphere cover, not the completion of a stipulated algebraic core. -/
noncomputable section
namespace AdS4CFT3.LensSpinorL2
open Gravity ABJM HopfClifford SpherePolynomialDensity HopfWeightedDensity L2HopfProjection SpinorEigenDensity
open MonogenicRestriction LensSpinorSections SpinorWeightCoordinates
open MeasureTheory
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
abbrev Hilb:=PiLp 2 (fun _:SpinState=>H)
abbrev wt (t:ℤ) (w:SpinState):=t+HopfClifford.weight w.val

def lift:V→L[ℂ]Hilb:=(PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
  (ContinuousLinearMap.pi fun i=>embed.comp (ContinuousLinearMap.proj i))
theorem lift_dense:DenseRange lift:=by
  let I:=PiLp.continuousLinearEquiv 2 ℂ (fun _:SpinState=>H)
  have h:DenseRange (Pi.map (fun _:SpinState=>embed)):=DenseRange.piMap (fun _=>embed_dense)
  exact I.symm.surjective.denseRange.comp h I.symm.continuous

def scalarCov {k:ℕ} (t:ℤ) (w:SpinState) (g:HopfGroup k):Hilb→L[ℂ]H:=
  let e:Hilb→L[ℂ]H:=(ContinuousLinearMap.proj w).comp (PiLp.continuousLinearEquiv 2 ℂ _).toContinuousLinearMap
  (U g).toContinuousLinearMap.comp e-HopfWeightedDensity.weight (wt t w) g • e

def equivariant (k:ℕ) (t:ℤ):Submodule ℂ Hilb:=⨅ (w:SpinState) (g:HopfGroup k),LinearMap.ker (scalarCov t w g).toLinearMap
theorem mem_equiv (k:ℕ) (t:ℤ) (x:Hilb):x∈equivariant k t ↔ ∀w:SpinState,∀g:HopfGroup k,U g (x w)=HopfWeightedDensity.weight (wt t w) g • x w:=by
  simp only [equivariant,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀w:SpinState,∀g:HopfGroup k,U g (x w)-HopfWeightedDensity.weight (wt t w) g • x w=0) ↔ _
  simp only [sub_eq_zero]

theorem closed_equiv (k:ℕ) (t:ℤ):IsClosed (equivariant k t:Set Hilb):=by
  simp only [equivariant,Submodule.coe_iInf];exact isClosed_iInter (fun w=>isClosed_iInter (fun g=>(scalarCov t w g).isClosed_ker))

theorem scalar_cov {k:ℕ} {m:ℤ} {p:MixedPolynomial} (hz:Charged k m p):spherePoly p∈sector k m:=by
  intro g u;rw [spherePoly_apply,spherePoly_apply]
  change mixedEval (g.val • (fun j=>u.val j)) p=HopfWeightedDensity.weight m g*mixedEval (fun j=>u.val j) p
  rw [←mixedPhase_eval,hz];change MvPolynomial.aeval _ (_ • p)=_;rw [map_smul];rfl

theorem E_mem (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool) (F:Modes k t d b):lift (eigen k t d b F)∈equivariant k t:=by
  rw [mem_equiv];intro w g
  let f:V:=eigen k t d b F
  have hc:f w∈sector k (wt t w):=scalar_cov ((deck_iff k t _).mp (rep_deck (b:=b) F.val.property.2) w.val)
  change U g (embed (f w))=HopfWeightedDensity.weight (wt t w) g • embed (f w)
  rw [Uembed,←map_smul];congr 1;ext u
  exact (congrArg (f w) (turn_action g u)).trans (hc g u)

def L2core (k:ℕ) (t:ℤ):Submodule ℂ Hilb:=(space k t).map lift.toLinearMap

def projector (k:ℕ) [NeZero k] (t:ℤ) (v:Hilb):Hilb:=WithLp.toLp 2 (fun w:SpinState=>project k (wt t w) (v w))
theorem projector_cont (k:ℕ) [NeZero k] (t:ℤ):Continuous (projector k t):=by
  apply (PiLp.continuous_toLp 2 (fun _:SpinState=>H)).comp
  apply continuous_pi;intro w
  exact (project_continuous k _).comp ((continuous_apply w).comp (PiLp.homeomorph 2 (fun _:SpinState=>H)).continuous)

theorem image_mem (k:ℕ) [NeZero k] (t:ℤ) (v:V):projector k t (lift v)∈(L2core k t).topologicalClosure:=by
  let f:V:=fun w=>av k (wt t w) (v w)
  have e:projector k t (lift v)=lift f:=by apply PiLp.ext;intro w;exact project_embed k (wt t w) (v w)
  rw [e]
  exact mem_closure_image lift.continuous.continuousAt (uniform k t f (fun w=>av_mem k (wt t w) (v w)))

theorem complete (k:ℕ) [NeZero k] (t:ℤ):(L2core k t).topologicalClosure=equivariant k t:=by
  apply le_antisymm
  · apply (L2core k t).topologicalClosure_minimal _ (closed_equiv _ _)
    apply Submodule.map_le_iff_le_comap.mpr;apply Submodule.span_le.mpr;rintro _ ⟨d,b,F,rfl⟩;exact E_mem k t d b F
  · intro x hx
    have h:projector k t x=x:=by
      apply PiLp.ext;intro w;exact project_fixed ((mem_equiv k t x).mp hx w)
    rw [←h]
    have mem:=mem_closure_image (projector_cont k t).continuousAt (lift_dense x)
    apply closure_minimal _ (L2core k t).isClosed_topologicalClosure mem
    rintro _ ⟨_,⟨f,rfl⟩,rfl⟩;exact image_mem k t f

end AdS4CFT3.LensSpinorL2
#print axioms AdS4CFT3.LensSpinorL2.complete
