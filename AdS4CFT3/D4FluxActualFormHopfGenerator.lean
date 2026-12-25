import AdS4CFT3.D4FluxAmbientFormRotationCovariance
import AdS4CFT3.D4FluxActualClosedMiddleFormSplit
import AdS4CFT3.D4FluxAmbientMixedHarmonicLift

/-! # Actual simultaneous Hopf charge generator on polynomial exterior forms

The base Cartesian and exterior coframe parts must rotate together.
Their total simultaneous generator across the four real coordinate
planes commutes with the actual d, δ, Laplace, tangency, degree,
radius-square and Cartan lifting operators. On middle forms
Hodge commutes as well: on grade four the actual Hodge/CAR
intertwiner sends the two exterior creation/contraction products
into their reversed complementary products. Therefore the full
closed/coclosed joint kernel and both genuine curl helicities
possess invariant charge eigenspaces, not merely a charge
assigned to representation labels. Integrating this
infinitesimal generator to the actual lens deck action is a
separate geometric step. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormHopfGenerator
open D4FluxAmbientFormOscillator (Axis End exterior codiff radial wedgeRadial lap degree euler compose_apply)
open D4FluxAmbientFormGradeShift (degree_c)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxAmbientFormRotationCovariance (totalRot coordinateRot exteriorRot coord_apply ext_apply
  rot_derivative rot_codiff rot_radial rot_wedge rot_lap rot_euler rot_degree rot_radiusSquare)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualAmbientHodgeDeRham (parity parity_grade hodge_wedge_tensor hodge_contract_tensor
  hodge_derivative_commute hodge_coordinate_commute)
open D4FluxActualClosedMiddleFormSplit (middle eps signed signed_mem project project_apply star_middle)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxAmbientMixedHarmonicLift (mixed mixed_apply)

def firstAxis (a:Fin 4):Axis:=⟨2*a.1,by omega⟩
def secondAxis (a:Fin 4):Axis:=⟨2*a.1+1,by omega⟩
def generator:End Form:=∑a:Fin 4,totalRot actual (firstAxis a) (secondAxis a)

theorem hopf_d (T:Form):generator (exterior actual T)=exterior actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_derivative,map_sum]
theorem hopf_c (T:Form):generator (codiff actual T)=codiff actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_codiff,map_sum]
theorem hopf_radial (T:Form):generator (radial actual T)=radial actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_radial,map_sum]
theorem hopf_wedge (T:Form):generator (wedgeRadial actual T)=wedgeRadial actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_wedge,map_sum]
theorem hopf_lap (T:Form):generator (lap actual T)=lap actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_lap,map_sum]
theorem hopf_euler (T:Form):generator (euler actual T)=euler actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_euler,map_sum]
theorem hopf_degree (T:Form):generator (degree actual T)=degree actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_degree,map_sum]
theorem hopf_radius (T:Form):generator (radiusSquare actual T)=radiusSquare actual (generator T):=by
  simp only [generator,LinearMap.sum_apply,rot_radiusSquare,map_sum]
theorem hopf_mixed (m p:ℂ) (T:Form):generator (mixed actual m p T)=mixed actual m p (generator T):=by
  simp only [mixed_apply,map_sub,map_smul,hopf_wedge,hopf_radial,hopf_radius]

theorem star_ext_pair (i j:Axis) {T:Form} (h:degree actual T=(4:ℂ) • T):
    hodge (actual.w i (actual.c j T))=actual.c i (actual.w j (hodge T)):=by
  have P:parity T=T:=by
    have E:=parity_grade (n:=4) h
    norm_num at E;exact E
  have H:degree actual (actual.c j T)=(3:ℂ) • actual.c j T:=by
    rw [degree_c,h,map_smul]
    module
  have C:parity (actual.c j T)= -actual.c j T:=by
    have E:=parity_grade (n:=3) H
    norm_num at E
    change parity (actual.c j T)=(-1:ℂ) • actual.c j T at E
    calc
      _=(-1:ℂ) • actual.c j T:=E
      _=_:=by module
  rw [hodge_wedge_tensor,C,map_neg,map_neg,hodge_contract_tensor,P,map_neg,neg_neg]
theorem hodge_plane {i j:Axis} {T:Form} (h:degree actual T=(4:ℂ) • T):
    hodge (totalRot actual i j T)=totalRot actual i j (hodge T):=by
  simp only [totalRot,LinearMap.add_apply,coord_apply,ext_apply,map_add,map_sub,
    hodge_coordinate_commute,hodge_derivative_commute,star_ext_pair _ _ h]
  have E:=actual.cw i j (hodge T)
  have F:=actual.cw j i (hodge T)
  by_cases H:i=j
  · subst j;abel
  · rw [if_neg H] at E
    rw [if_neg (Ne.symm H)] at F
    have E':actual.c i (actual.w j (hodge T))= -actual.w j (actual.c i (hodge T)):=
      eq_neg_iff_add_eq_zero.mpr E
    have F':actual.c j (actual.w i (hodge T))= -actual.w i (actual.c j (hodge T)):=
      eq_neg_iff_add_eq_zero.mpr F
    rw [E',F']
    abel
theorem hopf_hodge {T:Form} (h:degree actual T=(4:ℂ) • T):
    generator (hodge T)=hodge (generator T):=by
  simp only [generator,LinearMap.sum_apply,map_sum,hodge_plane h]
def charge (q:ℤ):Submodule ℂ Form:=
  LinearMap.ker (generator-(Complex.I*(q:ℂ)) • LinearMap.id)
theorem charge_mem (q:ℤ) (T:Form):T∈charge q↔generator T=(Complex.I*(q:ℂ)) • T:=by
  simp [charge,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem charge_hodge {q:ℤ} {T:Form} (h:T∈charge q) (hd:degree actual T=(4:ℂ) • T):
    hodge T∈charge q:=by
  apply (charge_mem _ _).mpr
  rw [hopf_hodge hd,((charge_mem _ _).mp h),map_smul]
theorem charge_project {n:ℕ} {q:ℤ} {T:Form} (h:T∈middle n) (hq:T∈charge q) (heavy:Bool):
    project heavy T∈charge q:=by
  have hd:=((closed_mem actual _ _ _).mp h).1.1.2
  apply (charge_mem _ _).mpr
  rw [project_apply,map_smul,map_add,map_smul,hopf_hodge hd,((charge_mem _ _).mp hq),map_smul,
    smul_comm (eps heavy),←smul_add,smul_comm]
end D4FluxActualFormHopfGenerator
#print axioms AdS4CFT3.D4FluxActualFormHopfGenerator.hopf_d
#print axioms AdS4CFT3.D4FluxActualFormHopfGenerator.hopf_hodge
#print axioms AdS4CFT3.D4FluxActualFormHopfGenerator.charge_project
