import AdS4CFT3.D4FluxActualKillingSpinorRaritaDiagonal
import AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm
import AdS4CFT3.D4FluxRaritaLowestPhysicalPolynomial

/-! # Genuine spherical RS image of projected rotation–spinor couplings

Transport the actual transverse projection of a rotation
plane times a constant Fock polarization through the
previous verified lowest real-sphere polynomial restriction
and spherical Rarita differential operators. The image
is a true spinor-vector field with zero tangent gamma trace,
zero covariant divergence and negative unit-sphere Rarita
Dirac eigenvalue −9/2. No nonzero projected individual
coupling can vanish under real sphere restriction.

Moreover their actual linear field span is the whole
rank-160 chiral lowest spherical coefficient family.
The positive branch follows separately from the normal
Clifford transform. This is a concrete local angular
intertwiner; the full eleven-dimensional supersymmetry
variation contains further external and gauge terms.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualKillingSpinorRaritaSphereJoin
open D4FluxActualKillingSpinorRaritaProjection (Transverse coupling physicalProjection onto_transverse rotation_expansion individualRotation product physical_rank)
open D4FluxActualKillingSpinorRaritaDiagonal (individual_coupling_nonzero)
open D4FluxRaritaLowestPhysicalPolynomial (field const const_add actual_kernel_mode restriction_injective)
open D4FluxRaritaPolynomialFieldJets (Spin G evaluate evaluate_X actual_negative data)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxRealSpherePolynomialDensity (coord)
open D4FluxActualRaritaHaarProjectionNorm (linearField)
open D4FluxRaritaActualPolynomialOps (value)
open D4FluxRaritaActualPolynomialOps (actual)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxRaritaWeylCliffordAlgebra (tangency Axis)
open D4FluxAmbientSphereCliffordSplit (intrinsic unit)
open D4FluxRaritaHomogeneousSphereJets (sphereDiv sphereD)
open D4FluxChiralRaritaTwoFormRank (Pair expand_add expand_smul)
open D4FluxEightCliffordChiralRealization (S)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

abbrev RealSphere:={n:Axis→ℂ//unit n∧∀i,(n i).im=0}

theorem const_smul (c:Bool) (r:ℂ) (η:S):const c (r • η)=r • const c η:=by
  funext k b
  by_cases h:k=c
  · simp [const,h,Pi.smul_apply,MvPolynomial.smul_eq_C_mul]
  · simp [const,h]
def mode (c:Bool):Transverse c→ₗ[ℂ](RealSphere→Axis→Spin) where
  toFun t n a:=evaluate n.1 (field c t.1 a)
  map_add' t u:=by
    funext n a
    simp only [field,Submodule.coe_add,expand_add,const_add,map_add,map_sum,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' r t:=by
    funext n a
    simp only [field,Submodule.coe_smul,expand_smul,const_smul,map_smul,RingHom.id_apply,
      Finset.smul_sum,Pi.smul_apply]

theorem mode_injective (c:Bool):Function.Injective (mode c):=by
  intro t u H
  exact Subtype.ext (restriction_injective c H)
theorem actual_mode_rank (c:Bool):Module.finrank ℂ (LinearMap.range (mode c))=160:=by
  rw [LinearMap.finrank_range_of_inj (mode_injective c),physical_rank]
theorem actual_mode_constraints (c:Bool) (t:Transverse c):
    (∀a,mono actual 1 (field c t.1 a))∧tangency actual (field c t.1)=0:=
  actual_kernel_mode c t.1 t.2

theorem negative_mode_equation (c:Bool) (t:Transverse c) (n:RealSphere):
    let d:=data 1 (field c t.1) (actual_mode_constraints c t).1 (actual_mode_constraints c t).2 n.1
    (∑i,intrinsic G n.1 i (d.w i))=0∧sphereDiv d=0∧
      ∀a,sphereD d a=(-9/2:ℂ) • d.w a:=by
  have E:=actual_negative 1 (field c t.1) (actual_mode_constraints c t).1 (actual_mode_constraints c t).2 n.1 n.2.1
  dsimp only at E ⊢
  convert E using 3 <;>norm_num

theorem each_rotation_field_nonzero (c:Bool) (a:Pair) {η:S} (h:η≠0):
    mode c (coupling c a η)≠0:=by
  intro E
  apply individual_coupling_nonzero c a h
  apply mode_injective c
  rw [E,map_zero]
def generatedFields (c:Bool):Set (RealSphere→Axis→Spin):=
  Set.range (fun x:Pair×S=>mode c (coupling c x.1 x.2))

theorem actual_fields_span (c:Bool):
    Submodule.span ℂ (generatedFields c)=LinearMap.range (mode c):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨coupling c x.1 x.2,rfl⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨s,rfl⟩:=onto_transverse c t
    rw [←rotation_expansion s,map_sum,map_sum]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.subset_span
    exact ⟨(a,s a),rfl⟩
theorem actual_field_agrees_with_Haar_linear (c:Bool) (t:Transverse c) (n:Sphere)
    (i:Axis) (s:D4FluxEightCliffordChiralRealization.Ket):
    evaluate (complexify n.1) (field c t.1 i) c s=
      D4FluxActualRaritaHaarProjectionNorm.field t.1 i s n:=by
  simp only [field,map_sum,evaluate_X,Finset.sum_apply,Pi.smul_apply,
    D4FluxActualRaritaHaarProjectionNorm.field,linearField,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have E:evaluate (complexify n.1) (const c (D4FluxChiralRaritaTwoFormRank.expand t.1 i j)) c s=
      D4FluxChiralRaritaTwoFormRank.expand t.1 i j s:=by
    change eval (complexify n.1) (C (if c=c then D4FluxChiralRaritaTwoFormRank.expand t.1 i j s else 0))=_
    simp
  rw [E]
  change complexify n.1 j*D4FluxChiralRaritaTwoFormRank.expand t.1 i j s=
    D4FluxChiralRaritaTwoFormRank.expand t.1 i j s*complexify n.1 j
  ring

end D4FluxActualKillingSpinorRaritaSphereJoin
#print axioms AdS4CFT3.D4FluxActualKillingSpinorRaritaSphereJoin.actual_fields_span
