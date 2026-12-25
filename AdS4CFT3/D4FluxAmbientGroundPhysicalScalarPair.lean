import AdS4CFT3.D4FluxAmbientConstantFormModes
import AdS4CFT3.D4FluxActualThreeFormFreundRubinMass

/-! # Two genuine parity-odd AdS scalar multiplets at the spherical ground

Embed the constant ambient Hodge helicity eigenspaces into the
actual polynomial angular mass operator. The light sector has
35 independent gauge-nonexact modes of mass squared -2 in AdS units,
the heavy sector 35 of mass squared 10. Their sum is direct even
as polynomial ambient three-forms, and the kinetic mass operator
diagonalizes there with neither an assumed KK representation nor
a formal angular basis. The ground light branch permits two
radial dimensions (1 and 2); the standard supergravity
pseudoscalar dictionary selects 2. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientGroundPhysicalScalarPair
open D4FluxActualAmbientExteriorForms (A Form actual)
open D4FluxAmbientFormOscillator (radial exterior)
open D4FluxAmbientMiddleFormHelicity (eigenspace eigenspace_mem)
open D4FluxAmbientConstantFormModes (constant constant_closed constant_inj constant_hodge)
open D4FluxActualSphericalThreeFormCurl (coneThree helicity frequency dimensionlessMass nonzero_three)
open D4FluxActualThreeFormFreundRubinMass (curl massOperator eigen physical_mass physical_not_exact)

def angular (heavy:Bool):eigenspace heavy→ₗ[ℂ] Form:=
  (radial actual).comp (constant.comp (eigenspace heavy).subtype)
theorem angular_apply (heavy:Bool) (T:eigenspace heavy):
    angular heavy T=coneThree (constant T.1):=rfl
theorem angular_injective (heavy:Bool):Function.Injective (angular heavy):=by
  intro u v hu
  by_contra hn
  have H:(u-v:eigenspace heavy)≠0:=sub_ne_zero.mpr hn
  have hC:constant (u-v:eigenspace heavy).1≠0:=by
    intro E
    apply H
    apply Subtype.ext
    apply constant_inj
    rw [E,show ((0:eigenspace heavy):A)=0 from rfl,map_zero]
  have hgrade:=((eigenspace_mem heavy _).mp (u-v).2).1
  have N:=nonzero_three (constant_closed _ hgrade) hC
  have E:angular heavy (u-v)=0:=by rw [map_sub,hu,sub_self]
  exact N E
theorem angular_rank (heavy:Bool):Module.finrank ℂ (LinearMap.range (angular heavy))=35:=by
  rw [LinearMap.finrank_range_of_inj (angular_injective heavy),D4FluxAmbientMiddleFormHelicity.rank]
theorem angular_hodge (heavy:Bool) (T:eigenspace heavy):
    D4FluxActualAmbientHodgeStar.hodge (constant T.1)=helicity heavy • constant T.1:=by
  rw [constant_hodge,((eigenspace_mem heavy _).mp T.2).2,map_smul]
  rfl
theorem angular_curl (heavy:Bool) (T:eigenspace heavy):
    curl (angular heavy T)=frequency 0 heavy • angular heavy T:=by
  rw [angular_apply]
  exact eigen (constant_closed _ ((eigenspace_mem heavy _).mp T.2).1) heavy (angular_hodge heavy T)
theorem angular_mass (heavy:Bool) (T:eigenspace heavy):
    massOperator (angular heavy T)= (dimensionlessMass 0 heavy:ℂ) • angular heavy T:=by
  rw [angular_apply]
  exact physical_mass (constant_closed _ ((eigenspace_mem heavy _).mp T.2).1) heavy (angular_hodge heavy T)
theorem angular_gauge_nonexact (heavy:Bool) (T:eigenspace heavy) (h:T≠0):
    angular heavy T∉LinearMap.range (exterior actual):=by
  rw [angular_apply]
  refine physical_not_exact (constant_closed _ ((eigenspace_mem heavy _).mp T.2).1) ?_ heavy (angular_hodge heavy T)
  · intro E
    apply h
    apply Subtype.ext
    apply constant_inj
    rw [E,show ((0:eigenspace heavy):A)=0 from rfl,map_zero]

def both:eigenspace false×eigenspace true→ₗ[ℂ] Form:=
  (angular false).coprod (angular true)
theorem both_apply (u:eigenspace false) (v:eigenspace true):
    both (u,v)=angular false u+angular true v:=rfl
theorem both_injective:Function.Injective both:=by
  have ker:∀x:(eigenspace false×eigenspace true),both x=0→x=0:=by
    rintro ⟨u,v⟩ H
    rw [both_apply] at H
    have C:=congrArg curl H
    rw [map_add,angular_curl,angular_curl,map_zero] at C
    have N:frequency 0 false=(-4:ℂ):=by norm_num [frequency,helicity]
    have P:frequency 0 true=(4:ℂ):=by norm_num [frequency,helicity]
    rw [N,P] at C
    have H8:(8:ℂ) • angular true v=0:=by
      rw [show (8:ℂ)=4+4 by norm_num,add_smul]
      have D:angular false u= -(angular true v):=by
        calc
          _=angular false u+(angular true v+ -(angular true v)):=by simp
          _=_:=by rw [←add_assoc,H,zero_add]
      simpa only [D,smul_neg,neg_smul,neg_neg] using C
    have E:angular true v=0:=(smul_eq_zero.mp H8).resolve_left (by norm_num)
    rw [E,add_zero] at H
    exact Prod.ext (angular_injective false (H.trans (map_zero _).symm))
      (angular_injective true (E.trans (map_zero _).symm))
  intro x y h
  have E:both (x-y)=0:=by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (ker _ E)
theorem pair_rank:Module.finrank ℂ (LinearMap.range both)=70:=by
  letI:Module.Finite ℂ (eigenspace false):=Module.finite_of_finrank_pos (by rw [D4FluxAmbientMiddleFormHelicity.rank];decide)
  letI:Module.Finite ℂ (eigenspace true):=Module.finite_of_finrank_pos (by rw [D4FluxAmbientMiddleFormHelicity.rank];decide)
  rw [LinearMap.finrank_range_of_inj both_injective,Module.finrank_prod,
    D4FluxAmbientMiddleFormHelicity.rank,D4FluxAmbientMiddleFormHelicity.rank]
theorem pair_mass (u:eigenspace false) (v:eigenspace true):
    massOperator (both (u,v))=(-2:ℂ) • angular false u+(10:ℂ) • angular true v:=by
  rw [both_apply,map_add,angular_mass,angular_mass]
  norm_num [dimensionlessMass]
theorem scalar_dimensions (Δ:ℝ):
    (Δ*(Δ-3)=dimensionlessMass 0 false ↔ Δ=1∨Δ=2) ∧
      (Δ*(Δ-3)=dimensionlessMass 0 true ↔ Δ=5∨Δ= -2):=by
  norm_num [dimensionlessMass]
  constructor
  · rw [←sub_eq_zero,show Δ*(Δ-3)-(-2)=(Δ-1)*(Δ-2) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  · rw [←sub_eq_zero,show Δ*(Δ-3)-10=(Δ-5)*(Δ-(-2)) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]
end AdS4CFT3.D4FluxAmbientGroundPhysicalScalarPair
#print axioms AdS4CFT3.D4FluxAmbientGroundPhysicalScalarPair.pair_rank
#print axioms AdS4CFT3.D4FluxAmbientGroundPhysicalScalarPair.pair_mass
