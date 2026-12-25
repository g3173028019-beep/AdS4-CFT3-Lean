import AdS4CFT3.AnnularHRTIntegratedSheets
import AdS4CFT3.AnnularRTFiniteInfimum

/-!
# A graph-maximin theorem with actual projected spacelike areas

For a fixed-time entangling rim, any admissible bulk achronal graph
is based on the same spatial domain. Every spatial competitor in the
chosen homology/presentation class can be lifted to that graph with
the very same rim, and its actual Lorentzian area cannot increase.
The static graph realizes the opposite inequality. This is a minimax
statement with its orders of optimization kept separate; no achronal
foliation is postulated to extremize the area. It is a static-AdS
graph result, not a derivation of HRT for arbitrary dynamical spacetimes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def spatialValues (C : Set ChartedSheet) := ChartedSheet.spatialArea '' C
def onGraphValues (C : Set ChartedSheet) (T : TimeGraph) := (fun S:ChartedSheet=>S.graphArea T) '' C
def graphSliceInf (C : Set ChartedSheet) (T : TimeGraph) := sInf (onGraphValues C T)
def staticSliceInf (C : Set ChartedSheet) := sInf (spatialValues C)

def graphAnchored (C : Set ChartedSheet) (rim : Set UpperCoord) (τ : ℝ) (T : TimeGraph) : Prop :=
  (∀p∈rim,T.time p=τ) ∧ ∀S∈C,S.admits T

def sliceInfima (C : Set ChartedSheet) (rim : Set UpperCoord) (τ : ℝ) :=
  {v | ∃T:TimeGraph,graphAnchored C rim τ T ∧ v=graphSliceInf C T}
def graphMaximin (C : Set ChartedSheet) (rim : Set UpperCoord) (τ : ℝ) := sSup (sliceInfima C rim τ)

theorem graph_infimum_le_projected {C : Set ChartedSheet} (N : C.Nonempty) {T : TimeGraph} (meas : ∀S∈C,S.admits T) :
    graphSliceInf C T≤staticSliceInf C := by
  have B : BddBelow (onGraphValues C T) := ⟨0,fun _ ⟨S,_,e⟩=>e ▸ S.graph_nonneg T⟩
  apply le_csInf (N.image _)
  rintro _ ⟨S,Q,rfl⟩
  exact (csInf_le B (show S.graphArea T∈onGraphValues C T from ⟨S,Q,rfl⟩)).trans (S.area_comparison T (meas S Q))

theorem static_graph_values (C : Set ChartedSheet) (τ : ℝ) : onGraphValues C (levelTime τ)=spatialValues C := by
  ext a; constructor <;> rintro ⟨s,Q,E⟩
  · exact ⟨s,Q,(s.static_value τ).symm.trans E⟩
  · exact ⟨s,Q,(s.static_value τ).trans E⟩

theorem static_graph_maximizes {C : Set ChartedSheet} (N : C.Nonempty) (rim : Set UpperCoord) (τ : ℝ) :
    IsGreatest (sliceInfima C rim τ) (staticSliceInf C) := by
  constructor
  · refine ⟨levelTime τ,⟨fun _ _=>rfl,fun S _=>S.static_admissible τ⟩,?_⟩
    unfold graphSliceInf staticSliceInf; rw [static_graph_values]
  · rintro _ ⟨T,A,rfl⟩; exact graph_infimum_le_projected N A.2

theorem covariant_graph_maximin {C : Set ChartedSheet} (N : C.Nonempty) (rim : Set UpperCoord) (τ : ℝ) :
    graphMaximin C rim τ=staticSliceInf C := (static_graph_maximizes N rim τ).csSup_eq

/-- Circular Dirichlet contours in the finite cutoff plane. -/
def cutoffRims (r R δ : ℝ) := {p:UpperCoord | p.z=δ ∧ (p.x^2+p.y^2=r^2 ∨ p.x^2+p.y^2=R^2)}

/-- Direct transport for a class whose projected areas realize the
charted fixed-circle problem. This premise is about the spatial
coverage of the class, not about its covariant areas or maximizer. -/
theorem projected_class_annular_limit {r R : ℝ} (rp : 0<r) (sep : r<R) (C : ℝ→Set ChartedSheet) (τ : ℝ)
    (classData : ∀ᶠ δ in 𝓝[>] (0:ℝ),spatialValues (C δ)=fixedRawAreas r R δ) :
    Tendsto (fun δ=>graphMaximin (C δ) (cutoffRims r R δ) τ/(2*π)-(r+R)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (2*optimizedHalf (boundaryWidth r R))) := by
  apply (sharp_regulated_infimum_limit rp sep).congr'
  filter_upwards [classData,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with δ H D
  have N : (C δ).Nonempty := by
    have n := fixed_raw_nonempty rp (rp.trans sep) D
    rw [←H] at n; exact n.of_image
  rw [covariant_graph_maximin N]; unfold staticSliceInf regulatedInfimum; rw [H]

#print axioms static_graph_maximizes
#print axioms projected_class_annular_limit
end AdS4CFT3.AnnularHRT
