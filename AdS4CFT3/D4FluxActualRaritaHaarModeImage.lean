import AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm

/-! # The projected rotation–spinor image in actual sphere Hilbert space

Real coordinate unit normals recover every coefficient of
the linear vector-spinor angular field, independently of
any smooth-eigenfunction uniqueness assertion. The actual
continuous-to-Haar Hilbert map is injective by full support,
so the genuine projected rotation × spinor fields retain
the entire rank160 chiral coefficient kernel in physical L².

This supplies an independently checked actual Haar image
for the normalized transverse projector. The previous
spherical local Rarita eigen-jet theorem proves the
corresponding differential eigenvalue for these same
linear skew coefficients; the local eigen-equation join
is separate from the actual image/rank proof.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRaritaHaarModeImage
open D4FluxActualRaritaHaarProjectionNorm (field linearField)
open D4FluxActualKillingSpinorRaritaProjection (TwoSpin Transverse coupling onto_transverse physicalProjection angular_coupling_spans physical_rank rotation_expansion)
open D4FluxActualKillingSpinorRaritaDiagonal (individual_coupling_nonzero)
open D4FluxRealSphereAngularMeasure (embed embed_inj HilbScalar)
open D4FluxRealSpherePolynomialDensity (coord)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxChiralRaritaTwoFormRank (Axis Pair expand expand_add expand_smul)
open D4FluxEightCliffordChiralRealization (Ket S)
set_option backward.isDefEq.respectTransparency false

def coordinateNormal (j:Axis):Sphere:=
  ⟨fun i=>if i=j then 1 else 0,by
    change (∑i:Axis,(if i=j then (1:ℝ) else 0)^2)=1
    simp [ite_pow,Finset.sum_ite_eq']⟩
theorem coord_at_normal (i j:Axis):coord i (coordinateNormal j)=if i=j then 1 else 0:=by
  by_cases h:i=j <;>simp [coordinateNormal,coord,complexify,h]

theorem linear_recover (v:Axis→ℂ) (j:Axis):linearField v (coordinateNormal j)=v j:=by
  simp only [linearField,ContinuousMap.sum_apply,ContinuousMap.smul_apply,coord_at_normal,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h;simp [h]
  · simp

theorem recover (t:TwoSpin) (a:Pair) (s:Ket):
    field t a.1.1 s (coordinateNormal a.1.2)=t a s:=by
  rw [field,linear_recover]
  simp [expand,a.2]

theorem field_injective:Function.Injective field:=by
  intro t u E
  funext a s
  have H:=congrArg (fun v:Axis→Ket→C(Sphere,ℂ)=>v a.1.1 s (coordinateNormal a.1.2)) E
  simpa only [recover] using H

def linearFieldMap:(Axis→ℂ)→ₗ[ℂ]C(Sphere,ℂ) where
  toFun:=linearField
  map_add' v w:=by
    unfold linearField
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r v:=by
    unfold linearField
    simp [Pi.smul_apply,smul_smul,Finset.smul_sum,smul_eq_mul]

def realMode:TwoSpin→ₗ[ℂ](Axis→Ket→HilbScalar) where
  toFun t i s:=embed (field t i s)
  map_add' t u:=by
    funext i s
    change embed (linearField (fun j=>expand (t+u) i j s))=
      embed (linearField (fun j=>expand t i j s))+embed (linearField (fun j=>expand u i j s))
    simp only [expand_add,Pi.add_apply]
    exact (embed.toLinearMap.comp linearFieldMap).map_add (fun j=>expand t i j s) (fun j=>expand u i j s)
  map_smul' r t:=by
    funext i s
    change embed (linearField (fun j=>expand (r • t) i j s))=
      r • embed (linearField (fun j=>expand t i j s))
    simp only [expand_smul,Pi.smul_apply,RingHom.id_apply]
    exact (embed.toLinearMap.comp linearFieldMap).map_smul r (fun j=>expand t i j s)

theorem realMode_inj:Function.Injective realMode:=by
  intro t u E
  apply field_injective
  funext i s
  exact embed_inj (congrFun (congrFun E i) s)

def transverseMode (c:Bool):Transverse c→ₗ[ℂ](Axis→Ket→HilbScalar):=
  realMode.comp (Transverse c).subtype
theorem transverseMode_inj (c:Bool):Function.Injective (transverseMode c):=
  realMode_inj.comp Subtype.val_injective
theorem actual_Haar_rank (c:Bool):
    Module.finrank ℂ (LinearMap.range (transverseMode c))=160:=by
  rw [LinearMap.finrank_range_of_inj (transverseMode_inj c),physical_rank]

def couplingField (c:Bool) (a:Pair) (η:S):Axis→Ket→HilbScalar:=
  transverseMode c (coupling c a η)
theorem couplingField_nonzero (c:Bool) (a:Pair) {η:S} (h:η≠0):
    couplingField c a η≠0:=by
  intro E
  apply individual_coupling_nonzero c a h
  apply transverseMode_inj c
  simpa only [couplingField,map_zero] using E

def generatedFields (c:Bool):Set (Axis→Ket→HilbScalar):=
  Set.range (fun x:Pair×S=>couplingField c x.1 x.2)

theorem exact_Haar_coupling_span (c:Bool):
    Submodule.span ℂ (generatedFields c)=LinearMap.range (transverseMode c):=by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨coupling c x.1 x.2,rfl⟩
  · rintro _ ⟨v,rfl⟩
    obtain ⟨t,rfl⟩:=onto_transverse c v
    rw [←rotation_expansion t,map_sum,map_sum]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.subset_span
    exact ⟨(a,t a),rfl⟩

end D4FluxActualRaritaHaarModeImage
#print axioms AdS4CFT3.D4FluxActualRaritaHaarModeImage.actual_Haar_rank
#print axioms AdS4CFT3.D4FluxActualRaritaHaarModeImage.exact_Haar_coupling_span
