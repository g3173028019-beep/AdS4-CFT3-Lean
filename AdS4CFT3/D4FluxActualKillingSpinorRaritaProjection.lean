import AdS4CFT3.D4FluxEightCliffordChiralRealization

/-! # Actual lowest transverse RS projection of Killing rotations × Fock spinors

The ambient linear Killing vector angular labels are the
skew coordinate pair coefficients. Tensoring a rotation
label by a constant chiral spinor in the true Fock module
gives a spinor-valued skew two-form coefficient. Its
gamma trace is the independently checked actual Clifford
contraction. Subtract the explicit right inverse of that
contraction (the skew Clifford insertion with coefficients
1/6 and 1/84) to project to the actual lowest transverse
vector-spinor kernel.

The operation is linear, fixes every genuine transverse
coefficient and is onto the whole rank-160 chiral kernel.
Moreover the projected products of genuine individual
coordinate rotations with constant Fock polarizations span
the kernel. This is an explicit angular coupling and an
actual generating description, stronger than counting the
tensor product dimensions. Full nonlinear local SUSY
transformations of all fields are not asserted.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualKillingSpinorRaritaProjection
open D4FluxChiralRaritaTwoFormRank (Axis Pair wedge adjust ctrace contraction right_inverse)
open D4FluxEightCliffordChiralRealization (S Ket gamma lowest_chiral_rank)
set_option backward.isDefEq.respectTransparency false

abbrev Rotation:=Pair→ℂ
abbrev TwoSpin:=Pair→S
abbrev TraceSpin:=Axis→S

def product (r:Rotation) (η:S):TwoSpin:=fun a=>r a • η

def correction (c:Bool) (v:TraceSpin):TwoSpin:=
  wedge (gamma (!c)) (adjust (gamma (!c)) v)

theorem correction_apply (c:Bool) (v:TraceSpin) (a:Pair):
    correction c v a=(gamma (!c)).m a.1.1 (adjust (gamma (!c)) v a.1.2)-
      (gamma (!c)).m a.1.2 (adjust (gamma (!c)) v a.1.1):=rfl
theorem correction_add (c:Bool) (v w:TraceSpin):correction c (v+w)=correction c v+correction c w:=by
  funext a
  simp only [correction_apply,adjust,ctrace,Pi.add_apply,map_add,
    Finset.sum_add_distrib,smul_add,map_sub,map_smul]
  abel
theorem correction_smul (c:Bool) (r:ℂ) (v:TraceSpin):correction c (r • v)=r • correction c v:=by
  funext a
  simp only [correction_apply,adjust,ctrace,Pi.smul_apply,map_smul,RingHom.id_apply,←Finset.smul_sum,map_sub,smul_sub,smul_smul]
  module

def correct (c:Bool):TraceSpin→ₗ[ℂ]TwoSpin where
  toFun:=correction c
  map_add':=correction_add c
  map_smul':=correction_smul c

theorem correction_trace (c:Bool) (v:TraceSpin):contraction (gamma (!c)) (correct c v)=v:=
  right_inverse (gamma (!c)) v

def projected (c:Bool):TwoSpin→ₗ[ℂ]TwoSpin:=
  LinearMap.id-(correct c).comp (contraction (gamma (!c)))

theorem projected_apply (c:Bool) (t:TwoSpin):
    projected c t=t-correct c (contraction (gamma (!c)) t):=rfl

abbrev Transverse (c:Bool):Submodule ℂ TwoSpin:=LinearMap.ker (contraction (gamma (!c)))
theorem projected_mem (c:Bool) (t:TwoSpin):projected c t∈Transverse c:=by
  change contraction (gamma (!c)) (projected c t)=0
  rw [projected_apply,map_sub,correction_trace,sub_self]
theorem projected_fixed (c:Bool) {t:TwoSpin} (h:t∈Transverse c):projected c t=t:=by
  change contraction (gamma (!c)) t=0 at h
  rw [projected_apply,h,map_zero,sub_zero]
theorem projection_idempotent (c:Bool) (t:TwoSpin):projected c (projected c t)=projected c t:=
  projected_fixed c (projected_mem c t)

def physicalProjection (c:Bool):TwoSpin→ₗ[ℂ]Transverse c where
  toFun t:=⟨projected c t,projected_mem c t⟩
  map_add' t u:=Subtype.ext (map_add (projected c) t u)
  map_smul' r t:=Subtype.ext (map_smul (projected c) r t)
theorem onto_transverse (c:Bool):Function.Surjective (physicalProjection c):=by
  intro t
  exact ⟨t.1,Subtype.ext (projected_fixed c t.2)⟩

def individualRotation (a:Pair):Rotation:=fun p=>if p=a then 1 else 0
theorem rotation_expansion (t:TwoSpin):
    ∑a:Pair,product (individualRotation a) (t a)=t:=by
  funext p
  simp [product,individualRotation,Finset.sum_apply]

def coupling (c:Bool) (a:Pair) (η:S):Transverse c:=
  physicalProjection c (product (individualRotation a) η)
def generated (c:Bool):Set (Transverse c):=Set.range (fun x:Pair×S=>coupling c x.1 x.2)
theorem angular_coupling_spans (c:Bool):Submodule.span ℂ (generated c)=⊤:=by
  apply le_antisymm le_top
  intro t _
  obtain ⟨s,rfl⟩:=onto_transverse c t
  rw [←rotation_expansion s,map_sum]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.subset_span
  exact ⟨(a,s a),rfl⟩

theorem physical_rank (c:Bool):Module.finrank ℂ (Transverse c)=160:=
  lowest_chiral_rank (!c)
theorem spatial_projection_rank (c:Bool):Module.finrank ℂ (LinearMap.range (physicalProjection c))=160:=by
  rw [LinearMap.range_eq_top.mpr (onto_transverse c),finrank_top,physical_rank]

end D4FluxActualKillingSpinorRaritaProjection
#print axioms AdS4CFT3.D4FluxActualKillingSpinorRaritaProjection.angular_coupling_spans
