import AdS4CFT3.SevenSphereTopology
import AdS4CFT3.LensFlux
import AdS4CFT3.HopfWrapping
/-! The quotient S⁷→S⁷/ℤₖ is the actual universal cover. Every
continuous based loop in the geometric ABJM lens, not merely the
explicit Hopf family, has its complete winding invariant in ℤ/kℤ.
With the positive Hopf generator the invariant of the lifted
exp(2πiqt/k) is q, fixing the orientation of the identification. -/
noncomputable section
namespace AdS4CFT3.LensFundamental
open Gravity LensCover LensWinding SevenSphereTopology Complex CategoryTheory
open scoped Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
local instance sphereConnected:PathConnectedSpace SevenSphere:=by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [←Module.finrank_eq_rank,LensFlux.dim_eight];norm_num
theorem base_trivial (p:FundamentalGroup SevenSphere b):p=1:=by
  cases p with
  | of p=>
    obtain ⟨γ⟩:=p
    apply End.ext
    exact Quotient.sound (straighten γ)
instance sphereSimple:SimplyConnectedSpace SevenSphere:=by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance,?_⟩
  intro x γ
  let e:=FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x b
  have h:FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)=1:=e.injective (by rw [map_one];apply base_trivial)
  exact Quotient.exact (congrArg End.asHom h)
def classifyAt (k:ℕ) [NeZero k] (x:Lens k) (ex:(projection k) ⁻¹' {x}):
    FundamentalGroup (Lens k) x ≃* Multiplicative (ZMod k):=
  (((lens_quotient_cover k).fundamentalGroupEquiv ex).trans MulOpposite.opMulEquiv.symm).trans
    (ABJM.cyclicResidualEquiv k).symm
def classify (k:ℕ) [NeZero k]:FundamentalGroup (Lens k) (point k) ≃* Multiplicative (ZMod k):=
  classifyAt k (point k) (based k)
theorem deck_label (k:ℕ) [NeZero k] (q:ℤ):ABJM.cyclicResidualEquiv k (Multiplicative.ofAdd (q:ZMod k))=deck k q:=by
  apply Subtype.ext;apply Circle.ext
  change ((ZMod.toCircle (q:ZMod k):Circle):ℂ)=((spin k q 1:Circle):ℂ)
  rw [ZMod.toCircle_intCast,end_char,RankOneBF.unitRoot,←exp_int_mul];congr 1;ring
theorem hopf_label (k:ℕ) [NeZero k] (q:ℤ):
    classify k (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop k q)))=Multiplicative.ofAdd (q:ZMod k):=by
  change (ABJM.cyclicResidualEquiv k).symm (((lens_quotient_cover k).fundamentalGroupToMulOpposite (based k) (.of (.mk (loop k q)))).unop)=_
  rw [monodromy,MulOpposite.unop_op,←deck_label,MulEquiv.symm_apply_apply]
theorem same_wrapping (k:ℕ) [NeZero k] (q r:ℤ):(loop k q).Homotopic (loop k r) ↔ (k:ℤ) ∣ q-r:=by
  let L (x:ℤ):FundamentalGroup (Lens k) (point k):=FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop k x))
  have e: (loop k q).Homotopic (loop k r) ↔ L q=L r:=⟨fun h=>congrArg End.of (Quotient.sound h),fun h=>Quotient.exact (congrArg End.asHom h)⟩
  rw [e,←(classify k).injective.eq_iff,show classify k (L q)=_ from hopf_label k q,show classify k (L r)=_ from hopf_label k r]
  change (q:ZMod k)=(r:ZMod k) ↔ _
  rw [←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
theorem exhaustive (k:ℕ) [NeZero k] (γ:Path (point k) (point k)):∃q:ℤ, γ.Homotopic (loop k q):=by
  let p:=FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let t:ZMod k:=Multiplicative.toAdd (classify k p)
  obtain ⟨q,hq⟩:=ZMod.intCast_surjective t
  refine ⟨q,?_⟩
  have eq:p=FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop k q)):=by
    apply (classify k).injective;rw [hopf_label,hq];rfl
  exact Quotient.exact (congrArg End.asHom eq)
end AdS4CFT3.LensFundamental
#print axioms AdS4CFT3.LensFundamental.classifyAt
#print axioms AdS4CFT3.LensFundamental.exhaustive
