import AdS4CFT3.D4FluxActualFormHopfGenerator

/-! # Actual independent ambient exterior-form Cartan generators

Before summing the four planes to the Hopf generator, each
literal real base+exterior rotation generator is a genuine
symmetry of the actual ambient de Rham differential,
codifferential, Laplacian, normal contraction/wedge, radius
and degree. The real middle-grade Hodge star also commutes
with each independent generator. Hence full simultaneous
Cartan eigenconditions, rather than merely their summed
Hopf character, are preserved by all actual form harmonic
and transverse lifting operations.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanGenerator
open D4FluxAmbientFormOscillator (Axis End exterior codiff radial wedgeRadial lap degree euler)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormRotationCovariance (totalRot rot_derivative rot_codiff rot_radial rot_wedge rot_lap rot_euler rot_degree rot_radiusSquare)
open D4FluxActualFormHopfGenerator (firstAxis secondAxis generator hodge_plane)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxAmbientMixedHarmonicLift (mixed mixed_apply)
set_option backward.isDefEq.respectTransparency false

def planeGenerator (a:Fin 4):End Form:=totalRot actual (firstAxis a) (secondAxis a)

theorem plane_d (a:Fin 4) (T:Form):planeGenerator a (exterior actual T)=exterior actual (planeGenerator a T):=
  rot_derivative actual _ _ T
theorem plane_c (a:Fin 4) (T:Form):planeGenerator a (codiff actual T)=codiff actual (planeGenerator a T):=
  rot_codiff actual _ _ T
theorem plane_radial (a:Fin 4) (T:Form):planeGenerator a (radial actual T)=radial actual (planeGenerator a T):=
  rot_radial actual _ _ T
theorem plane_wedge (a:Fin 4) (T:Form):planeGenerator a (wedgeRadial actual T)=wedgeRadial actual (planeGenerator a T):=
  rot_wedge actual _ _ T
theorem plane_lap (a:Fin 4) (T:Form):planeGenerator a (lap actual T)=lap actual (planeGenerator a T):=
  rot_lap actual _ _ T
theorem plane_euler (a:Fin 4) (T:Form):planeGenerator a (euler actual T)=euler actual (planeGenerator a T):=
  rot_euler actual _ _ T
theorem plane_degree (a:Fin 4) (T:Form):planeGenerator a (degree actual T)=degree actual (planeGenerator a T):=
  rot_degree actual _ _ T
theorem plane_radius (a:Fin 4) (T:Form):
    planeGenerator a (radiusSquare actual T)=radiusSquare actual (planeGenerator a T):=
  rot_radiusSquare actual _ _ T
theorem plane_mixed (a:Fin 4) (m p:ℂ) (T:Form):
    planeGenerator a (mixed actual m p T)=mixed actual m p (planeGenerator a T):=by
  simp only [mixed_apply,map_sub,map_smul,plane_wedge,plane_radial,plane_radius]
theorem plane_hodge (a:Fin 4) {T:Form} (H:degree actual T=(4:ℂ) • T):
    planeGenerator a (hodge T)=hodge (planeGenerator a T):=(hodge_plane H).symm

def planeCharge (a:Fin 4) (q:ℤ):Submodule ℂ Form:=
  LinearMap.ker (planeGenerator a-(Complex.I*(q:ℂ)) • LinearMap.id)

theorem plane_charge_mem (a:Fin 4) (q:ℤ) (T:Form):
    T∈planeCharge a q↔planeGenerator a T=(Complex.I*(q:ℂ)) • T:=by
  simp [planeCharge,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

def formCartan (q:Fin 4→ℤ):Submodule ℂ Form:=⨅a:Fin 4,planeCharge a (q a)

theorem formCartan_mem (q:Fin 4→ℤ) (T:Form):
    T∈formCartan q↔∀a:Fin 4,planeGenerator a T=(Complex.I*(q a:ℂ)) • T:=by
  simp [formCartan,plane_charge_mem]

theorem true_form_cartan_map {q:Fin 4→ℤ} {L:End Form}
    (H:∀a:Fin 4,∀T:Form,planeGenerator a (L T)=L (planeGenerator a T))
    {T:Form} (E:T∈formCartan q):L T∈formCartan q:=by
  apply (formCartan_mem _ _).mpr
  intro a
  rw [H a,(formCartan_mem _ _).mp E a,map_smul]

theorem formCartan_hodge {q:Fin 4→ℤ} {T:Form} (E:T∈formCartan q) (H:degree actual T=(4:ℂ) • T):
    hodge T∈formCartan q:=by
  apply (formCartan_mem _ _).mpr
  intro a
  rw [plane_hodge a H,(formCartan_mem _ _).mp E a,map_smul]

theorem true_Hopf_generator_sum (T:Form):generator T=∑a:Fin 4,planeGenerator a T:=by
  simp [generator,planeGenerator,LinearMap.sum_apply]

end D4FluxActualFormCartanGenerator
#print axioms AdS4CFT3.D4FluxActualFormCartanGenerator.true_form_cartan_map
#print axioms AdS4CFT3.D4FluxActualFormCartanGenerator.formCartan_hodge
