import AdS4CFT3.TwistedABJMActualSplitLegacyBranchEquivalence
import AdS4CFT3.TwistedFlavorPhysicalIndexCoefficient
import AdS4CFT3.TwistedABJMCyclicArchivedFlavorHandle
/-! # Named archive wrapper for the old selected coefficient and new actual saddle

The finite physical branch/label/handle equality has been directly
checked in TwistedABJMActualSplitLegacyBranchEquivalence. This thin
wrapper references the previously archived original full_simplex selected
index and the previously archived original fourHandle/handleElement
identity at their exact names.

Scope: positive k, four strictly positive angles below π with sum 2π,
both doublets genuinely split, τ=1; actual triangular physical root
family. Does not assert all-sector dominance or arbitrary nonunit source.
The old exact coefficient imports a large historical dependency chain;
the current CP70 direct check of this wrapper is pending, not a claimed
new kernel receipt. The independent finite equivalence and pressure
transfer endpoint are directly checked.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
open AdS4CFT3.Twisted.AlgebraicBethe
open AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Baryonic
open AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open AdS4CFT3.Twisted.CyclicSector

theorem actual_split_archived_shifted_pair(θ:Fin 4→ℝ)(N:ℕ)(w:Point N)(i j:Fin N):
    dif (Baryonic.unshift (physicalMean θ) w) i j=actualSplitShiftedPair θ w i j:=by
  rw [Baryonic.unshiftDif]
  unfold dif Strip.imShift physicalMean actualSplitAngleCenter actualSplitShiftedPair low high
  ring

theorem actual_split_archived_window(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(N:ℕ)(w:Point N)
    (S:Baryonic.fullWindow (physicalRegion θ (fun a=>(P a).1) Bal) (physicalMean θ) w):
    actualSplitCartanStrip θ w:=by
  intro i j
  rw [←actual_split_archived_shifted_pair θ N w i j,actual_split_legacy_window_iff θ Bal]
  have E:=S i j
  exact E

theorem actual_split_archived_edge(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(s:ℂ):
    Independent.logChi (physicalRegion θ (fun a=>(P a).1) Bal) s=actualSplitLegacyEdge θ s:=by
  unfold Independent.logChi Independent.chi Independent.pole Independent.a Independent.b
    physicalRegion Homotopy.center actualSplitLegacyEdge
  dsimp
  congr 2 <;>ring

theorem actual_split_archived_rows(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(k N:ℕ)(w:Point N):
    Baryonic.fullLog (physicalRegion θ (fun a=>(P a).1) Bal) (k:ℝ) (physicalMean θ) w=
      actualSplitLegacyRows k θ w:=by
  funext u
  rw [Baryonic.log_form]
  cases u with
  | inl i=>
    change (k:ℂ)*w (.inl i)+(∑j:Fin N,Independent.logChi _ (dif (Baryonic.unshift (physicalMean θ) w) i j))=
      (k:ℂ)*w (.inl i)+∑j:Fin N,actualSplitLegacyEdge θ (actualSplitShiftedPair θ w i j)
    simp_rw [actual_split_archived_shifted_pair,actual_split_archived_edge]
  | inr j=>
    change (k:ℂ)*w (.inr j)+(∑i:Fin N,Independent.logChi _ (dif (Baryonic.unshift (physicalMean θ) w) i j))=
      0+((k:ℂ)*w (.inr j)+∑i:Fin N,actualSplitLegacyEdge θ (actualSplitShiftedPair θ w i j))
    simp_rw [actual_split_archived_shifted_pair,actual_split_archived_edge,zero_add]

theorem actual_split_archived_Fugacity(θ:Fin 4→ℝ):
    physicalY θ=actualPhysicalAngleFugacity θ:=by
  funext a
  unfold physicalY Strip.phaseM Strip.imShift actualPhysicalAngleFugacity
  congr 1
  ring

theorem actual_split_archived_original_coefficient(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (splitA:θ 0≠θ 1)(splitB:θ 2≠θ 3)(u:∀N:ℕ,CoeffPoint N)
    (U:∀N,0<N→actualSplitCartanStrip θ (u N))
    (L:∀N,0<N→actualSplitIntegerLabel k 0 θ (u N) (actualTriangularPhaseLabels N))
    (A:∀N,0<N→ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint (u N))):
    Tendsto (fun N:ℕ=>Real.log ‖handleElement k 1 (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint (u N))) (upperTuple (actualExpCartanLogPoint (u N)))‖/((N:ℝ)*Real.sqrt N))
      atTop (𝓝 (Real.sqrt (2*(k:ℝ)*(∏a,θ a))/3*(∑a,1/θ a))) := by
  obtain ⟨z,B,H⟩:=full_simplex_selected_index k hk θ (fun a=>(P a).1) Bal splitA splitB
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have W:=actual_split_archived_window θ P Bal N (z N) (B N).1.1
  have Label(i:CoeffIndex N):actualSplitLegacyRows k θ (z N) i=
      (actualSplitLegacyLabels N i:ℂ)*(2*(Real.pi:ℂ)*I):=by
    rw [←actual_split_archived_rows θ P Bal k N (z N)]
    exact (B N).1.2.1 i
  have E:=actual_split_legacy_selected_handle_same θ P Bal hk (u N) (z N) (U N hN) W (L N hN) Label (A N hN)
  have NY:∀a,physicalY θ a≠0:=by rw [actual_split_archived_Fugacity];intro a;exact Complex.exp_ne_zero _
  have Old:=genuine_archived_handle k 1 (physicalY θ) (hol (z N)) NY (B N).2.2.1
  rw [actual_split_archived_Fugacity] at Old
  change handleElement k 1 (actualPhysicalAngleFugacity θ)
    (lowerTuple (actualExpCartanLogPoint (z N))) (upperTuple (actualExpCartanLogPoint (z N)))=
    Physical.fourHandle k 1 (actualPhysicalAngleFugacity θ) (hol (z N)) at Old
  change Real.log ‖Physical.fourHandle k 1 (physicalY θ) (hol (z N))‖/((N:ℝ)*Real.sqrt N)=_
  rw [actual_split_archived_Fugacity,←Old,E]

#print axioms actual_split_archived_original_coefficient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
