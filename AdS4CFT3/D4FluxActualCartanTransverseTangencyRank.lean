import AdS4CFT3.D4FluxActualCartanTransverseSource
import AdS4CFT3.D4FluxActualCartanCubicFischerRank

/-! # True transverse vector-spinor coefficient rank at independent Cartan weights

The actual unrestricted monogenic vector tangency surjection
was independently verified. Its true four-weight projector
intertwines the real original tangency map, so projecting
any unrestricted preimage gives the correct actual preimage
of a prescribed full-weight cubic Dirac target. The finite
domain rank is the sum of eight genuine shifted ordinary
ranks and the target was counted by true cubic Fischer.
Rank-nullity consequently computes the exact original
transverse coefficient kernel at all four Cartan weights.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanTransverseTangencyRank
open D4FluxActualCartanTransverseSource (SlotCartanSource cartanSourceWrite cartan_source_values cartan_source_inj projectedCartanInput projected_cartan_values cartan_source_fixed actual_cartan_source_rank)
open D4FluxActualCartanCubicFischerRank (cubeCartan cube_cartan_finite true_cubic_cartan_rank)
open D4FluxActualCartanVectorTangentProjection (actual_cartan_slot_projection_tangency)
open D4FluxActualCartanSpinProjectionCartesian (actual_cartan_project_charged actual_cartan_project_fixed)
open D4FluxActualCartanVectorNullTangency (shiftedVector)
open D4FluxActualCartanMonogenicHaarRank (monoMultiplicity)
open D4FluxActualCartanHarmonicSpinRank (harmonicMultiplicity)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values tangentMap tangent_mem_cube tangent_surj)
open D4FluxActualCubicSpinorRank (Cube)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem selected_cartan_tangency (b:Bool) (n:ℕ) (q:Fin 4→ℤ) (u:SlotCartanSource b n q):
    tangency actual (values b n (cartanSourceWrite b n q u))∈cubeCartan b n q:=by
  refine ⟨tangent_mem_cube b n (cartanSourceWrite b n q u),?_⟩
  have W:=actual_cartan_slot_projection_tangency q (values b n (cartanSourceWrite b n q u))
  rw [cartan_source_fixed] at W
  rw [W]
  exact actual_cartan_project_charged q _

def cartanTangentMap (b:Bool) (n:ℕ) (q:Fin 4→ℤ):SlotCartanSource b n q→ₗ[ℂ]cubeCartan b n q where
  toFun u:=⟨tangency actual (values b n (cartanSourceWrite b n q u)),selected_cartan_tangency b n q u⟩
  map_add' u v:=Subtype.ext (congrArg (fun x:Cube b n=>x.val) (map_add ((tangentMap b n).comp (cartanSourceWrite b n q)) u v))
  map_smul' a u:=Subtype.ext (congrArg (fun x:Cube b n=>x.val) (map_smul ((tangentMap b n).comp (cartanSourceWrite b n q)) a u))

theorem actual_cartan_tangency_surj (b:Bool) (n:ℕ) (q:Fin 4→ℤ):Function.Surjective (cartanTangentMap b n q):=by
  intro f
  obtain ⟨w,E⟩:=tangent_surj b n (⟨f.val,f.2.1⟩:Cube b n)
  have W:tangency actual (values b n w)=f.val:=congrArg (fun x:Cube b n=>x.val) E
  refine ⟨projectedCartanInput b n q w,?_⟩
  apply Subtype.ext
  change tangency actual (values b n (cartanSourceWrite b n q (projectedCartanInput b n q w)))=f.val
  rw [projected_cartan_values,actual_cartan_slot_projection_tangency,W,actual_cartan_project_fixed f.2.2]

abbrev transverseCartanKernel (b:Bool) (n:ℕ) (q:Fin 4→ℤ):=LinearMap.ker (cartanTangentMap b n q)

def transverseCartanMultiplicity (b:Bool) (n:ℕ) (q:Fin 4→ℤ):ℕ:=
  (∑i:Axis,monoMultiplicity (shiftedVector q i) n b)-
    (harmonicMultiplicity b (n+1) q+monoMultiplicity q (n-1) b)

theorem true_transverse_cartan_rank (b:Bool) (n:ℕ) (hn:0<n) (q:Fin 4→ℤ):
    Module.finrank ℂ (transverseCartanKernel b n q)=transverseCartanMultiplicity b n q:=by
  letI:Module.Finite ℂ (cubeCartan b n q):=cube_cartan_finite b n hn q
  have W:=(cartanTangentMap b n q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (actual_cartan_tangency_surj b n q),finrank_top,
    true_cubic_cartan_rank b n hn q,actual_cartan_source_rank b n q,add_comm] at W
  exact Nat.eq_sub_of_add_eq W

end D4FluxActualCartanTransverseTangencyRank
#print axioms AdS4CFT3.D4FluxActualCartanTransverseTangencyRank.actual_cartan_tangency_surj
#print axioms AdS4CFT3.D4FluxActualCartanTransverseTangencyRank.true_transverse_cartan_rank
