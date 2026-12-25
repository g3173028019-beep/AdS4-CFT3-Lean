import AdS4CFT3.D4FluxActualSpinVectorDeckTangency
import AdS4CFT3.D4FluxActualCubicDeckFischerRank

/-! # Genuine all-residue transverse tangency surjectivity and rank

The exact unrestricted real monogenic vector tangency map
was proved onto the true cubic-Dirac kernel. Project an
actual preimage into the prescribed physical deck sector
using the verified physical slot projector, whose exact
commutation with genuine ambient tangency has just been
established. No target changes under this projection.

The domain is the actual product of shifted monogenic
vector slots, independently identified with the genuine
geometric vector+spinor action. The target is the actual
selected cubic Fischer space. Thus rank-nullity obtains
the exact charge-specific transverse coefficient kernel,
rather than extrapolating an unrestricted rank.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTransverseDeckTangencyRank
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values tangentMap tangent_surj tangent_mem_cube)
open D4FluxActualSpinVectorSlotCoordinates (SlotSource readSlots writeSlots read_write write_read writeMono readMono mono_read_formula mono_write_formula mono_read_write mono_write_read physicalVectorSelected vector_selected_iff source_rank)
open D4FluxActualSpinVectorDeckTangency (slotProject slot_projection_tangency)
open D4FluxActualSpinDeckProjection (project project_MS project_selected project_fixed)
open D4FluxActualCubicDeckFischerRank (cubeDeck cube_deck_finite exact_cubic_deck_rank)
open D4FluxActualCubicSpinorRank (Cube)
open D4FluxActualMonogenicDeckFischerRank (monoDeck monogenicMultiplicity harmonicMultiplicity)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open D4FluxActualNullCoframeTransform (weight)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

def slotInclusion (b:Bool) (p k:ℕ) (m:ℤ):SlotSource b p k m→ₗ[ℂ]MonoVector b p:=
  LinearMap.pi fun i=>(Submodule.inclusion (show monoDeck b p k (m-weight i)≤MS b p from inf_le_left)).comp (LinearMap.proj i)
def sourceWrite (b:Bool) (p k:ℕ) (m:ℤ):SlotSource b p k m→ₗ[ℂ]MonoVector b p:=
  (writeMono b p).comp (slotInclusion b p k m)

theorem sourceWrite_values (b:Bool) (p k:ℕ) (m:ℤ) (u:SlotSource b p k m):
    values b p (sourceWrite b p k m u)=writeSlots (fun i=>(u i).1):=by
  change values b p (writeMono b p (slotInclusion b p k m u))=_
  rw [mono_write_formula] <;> rfl

theorem sourceWrite_inj (b:Bool) (p k:ℕ) (m:ℤ):Function.Injective (sourceWrite b p k m):=by
  intro u v E
  have Q:=congrArg (values b p) E
  rw [sourceWrite_values,sourceWrite_values] at Q
  have H:=congrArg readSlots Q
  rw [read_write,read_write] at H
  funext i
  exact Subtype.ext (congrFun H i)

def projectedInput (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (w:MonoVector b p):SlotSource b p k m:=
  fun i=>⟨project k (m-weight i) ((readMono b p w i).1),
    ⟨project_MS b p k (m-weight i) (readMono b p w i).2,project_selected k hk (m-weight i) _⟩⟩

theorem projectedInput_values (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (w:MonoVector b p):
    values b p (sourceWrite b p k m (projectedInput b p k hk m w))=slotProject k m (values b p w):=by
  rw [sourceWrite_values,slotProject]
  congr 1

theorem source_fixed (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (u:SlotSource b p k m):
    slotProject k m (values b p (sourceWrite b p k m u))=values b p (sourceWrite b p k m u):=by
  rw [sourceWrite_values,slotProject,read_write]
  congr 1
  funext i
  exact project_fixed hk (u i).2.2

theorem selected_tangent (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (u:SlotSource b p k m):
    tangency actual (values b p (sourceWrite b p k m u))∈cubeDeck b p k m:=by
  refine ⟨tangent_mem_cube b p (sourceWrite b p k m u),?_⟩
  have E:=slot_projection_tangency k m (values b p (sourceWrite b p k m u))
  rw [source_fixed b p k hk m u] at E
  rw [E]
  exact project_selected k hk m _

def chargedTangent (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):SlotSource b p k m→ₗ[ℂ]cubeDeck b p k m where
  toFun u:=⟨tangency actual (values b p (sourceWrite b p k m u)),selected_tangent b p k hk m u⟩
  map_add' u v:=by
    apply Subtype.ext
    exact congrArg (fun x:Cube b p=>x.1) (map_add ((tangentMap b p).comp (sourceWrite b p k m)) u v)
  map_smul' r u:=by
    apply Subtype.ext
    exact congrArg (fun x:Cube b p=>x.1) (map_smul ((tangentMap b p).comp (sourceWrite b p k m)) r u)

theorem charged_tangent_surj (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    Function.Surjective (chargedTangent b p k hk m):=by
  intro f
  obtain ⟨w,E⟩:=tangent_surj b p (⟨f.1,f.2.1⟩:Cube b p)
  have H:tangency actual (values b p w)=f.1:=congrArg (fun x:Cube b p=>x.1) E
  refine ⟨projectedInput b p k hk m w,?_⟩
  apply Subtype.ext
  change tangency actual (values b p (sourceWrite b p k m (projectedInput b p k hk m w)))=f.1
  rw [projectedInput_values,slot_projection_tangency,H,project_fixed hk f.2.2]

abbrev chargedKernel (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):=
  LinearMap.ker (chargedTangent b p k hk m)

def transverseMultiplicity (b:Bool) (p k:ℕ) (m:ℤ):ℕ:=
  (∑i:Axis,monogenicMultiplicity k (m-weight i) p b) -
    (harmonicMultiplicity b (p+1) k m+monogenicMultiplicity k m (p-1) b)

theorem exact_transverse_coefficient_rank (b:Bool) (p k:ℕ) (hp:0<p) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (chargedKernel b p k hk m)=transverseMultiplicity b p k m:=by
  letI:Module.Finite ℂ (cubeDeck b p k m):=cube_deck_finite b p k hp hk m
  have E:=(chargedTangent b p k hk m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (charged_tangent_surj b p k hk m),finrank_top,
    source_rank b p k hk m,exact_cubic_deck_rank b p k hp hk m,add_comm] at E
  exact Nat.eq_sub_of_add_eq E

end D4FluxActualTransverseDeckTangencyRank
#print axioms AdS4CFT3.D4FluxActualTransverseDeckTangencyRank.charged_tangent_surj
#print axioms AdS4CFT3.D4FluxActualTransverseDeckTangencyRank.exact_transverse_coefficient_rank
