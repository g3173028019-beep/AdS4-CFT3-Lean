import AdS4CFT3.D4FluxActualClosedMiddleFormSplit
import AdS4CFT3.D4FluxAmbientMixedHarmonicLift

/-! # Hodge parity of the *actual* differential Fischer maps in degree four

The dδ image reverses Hodge sign on a harmonic middle form,
since δd+dδ is the actual coefficient Laplacian. The radial
mixed lift XR−r²/2 reverses sign for exactly the same reason:
Hodge exchanges XR and RX, whose sum is r². These identities
are essential for determining the true *difference* of the
two fixed-charge curl ranks; the unrefined equality of signs
by reflection alone cannot compute this character. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMiddleHodgeFischerParity
open D4FluxAmbientFormOscillator (Axis degree euler exterior codiff radial wedgeRadial lap compose_apply d_c_lap)
open D4FluxAmbientFormGradeShift (degree_radial)
open D4FluxAmbientDualRadialOscillator (radiusSquare degree_codiff)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualAmbientHodgeDeRham (hodge_d_middle hodge_c_middle hodge_euler hodge_middle_grade
  parity parity_grade hodge_wedge_tensor hodge_contract_tensor hodge_derivative_commute
  hodge_coordinate_commute parity_derivative_commute)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxAmbientMixedHarmonicLift (mixed mixed_apply correction)

theorem parity_even_middle {T:Form} (h:degree actual T=(4:ℂ) • T):parity T=T:=by
  have E:=parity_grade (n:=4) h
  norm_num at E
  exact E
theorem parity_odd_three {T:Form} (h:degree actual T=(3:ℂ) • T):parity T= -T:=by
  have E:=parity_grade (n:=3) h
  norm_num at E
  calc
    _=(-1:ℂ) • T:=E
    _=_:=by module
theorem star_lap (T:Form):hodge (lap actual T)=lap actual (hodge T):=by
  simp only [lap,compose_apply,map_sum,hodge_derivative_commute]
theorem star_harmonic_middle {n:ℂ} {T:Form} (h:T∈harmonic actual n 4):hodge T∈harmonic actual n 4:=by
  have E:=(harmonic_mem actual _ _ _).mp h
  apply (harmonic_mem actual _ _ _).mpr
  refine ⟨⟨?_,hodge_middle_grade E.1.2⟩,?_⟩
  · rw [←hodge_euler,E.1.1,map_smul]
  · rw [←star_lap,E.2,map_zero]
theorem star_d_three {T:Form} (h:degree actual T=(3:ℂ) • T):
    hodge (exterior actual T)= -codiff actual (hodge T):=by
  simp only [exterior,codiff,compose_apply,map_sum,hodge_wedge_tensor,parity_derivative_commute,
    parity_odd_three h,hodge_derivative_commute,map_neg,Finset.sum_neg_distrib]
theorem parity_coordinate_commute (i:Axis) (T:Form):parity (actual.x i T)=actual.x i (parity T):=
  (D4FluxActualAmbientExteriorForms.left_comm_right (D4FluxActualAmbientExteriorForms.xP i)
    D4FluxActualExteriorGradeParity.parityA T).symm
theorem star_radial_middle {T:Form} (h:degree actual T=(4:ℂ) • T):
    hodge (radial actual T)= -wedgeRadial actual (hodge T):=by
  simp only [radial,wedgeRadial,compose_apply,map_sum,hodge_contract_tensor,
    parity_coordinate_commute,parity_even_middle h,hodge_coordinate_commute,map_neg,Finset.sum_neg_distrib]
theorem star_wedge_three {T:Form} (h:degree actual T=(3:ℂ) • T):
    hodge (wedgeRadial actual T)= -radial actual (hodge T):=by
  simp only [radial,wedgeRadial,compose_apply,map_sum,hodge_wedge_tensor,
    parity_coordinate_commute,parity_odd_three h,hodge_coordinate_commute,map_neg,Finset.sum_neg_distrib]
theorem star_dc_neg {T:Form} (hd:degree actual T=(4:ℂ) • T) (hl:lap actual T=0):
    hodge (exterior actual (codiff actual T))= -exterior actual (codiff actual (hodge T)):=by
  have H:degree actual (codiff actual T)=(3:ℂ) • codiff actual T:=by
    rw [degree_codiff,hd,map_smul];module
  rw [star_d_three H,hodge_c_middle hd,map_neg,neg_neg]
  have E:=d_c_lap actual (hodge T)
  rw [←star_lap,hl,map_zero] at E
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using E)
theorem xr_rx (T:Form):wedgeRadial actual (radial actual T)+radial actual (wedgeRadial actual T)=radiusSquare actual T:=by
  have E:wedgeRadial actual (radial actual T)=∑i:Axis,∑j:Axis,actual.w i (actual.c j (actual.x i (actual.x j T))):=by
    simp only [wedgeRadial,radial,compose_apply,map_sum,actual.xc]
    exact Finset.sum_comm
  have C:radial actual (wedgeRadial actual T)=∑i:Axis,∑j:Axis,actual.c j (actual.w i (actual.x i (actual.x j T))):=by
    simp only [wedgeRadial,radial,compose_apply,map_sum,actual.xw]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    rw [actual.xx]
  rw [E,C,radiusSquare,compose_apply]
  simp only [←Finset.sum_add_distrib,add_comm (actual.w _ (actual.c _ _)),actual.cw]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp
theorem star_xr {T:Form} (hd:degree actual T=(4:ℂ) • T):
    hodge (wedgeRadial actual (radial actual T))=radial actual (wedgeRadial actual (hodge T)):=by
  have H:degree actual (radial actual T)=(3:ℂ) • radial actual T:=by
    rw [degree_radial,hd,map_smul];module
  rw [star_wedge_three H,star_radial_middle hd,map_neg,neg_neg]
theorem star_radius (T:Form):hodge (radiusSquare actual T)=radiusSquare actual (hodge T):=by
  simp only [radiusSquare,compose_apply,map_sum,hodge_coordinate_commute]
theorem mixed_middle_half (m:ℂ) (hm:m+4≠0):correction m 4=(1/2:ℂ):=by
  unfold correction
  field_simp
theorem star_mixed_neg {m:ℂ} (hm:m+4≠0) {T:Form} (hd:degree actual T=(4:ℂ) • T):
    hodge (mixed actual m 4 T)= -mixed actual m 4 (hodge T):=by
  rw [mixed_apply,mixed_apply,mixed_middle_half m hm,map_sub,map_smul,star_xr hd,star_radius]
  have E:=xr_rx (hodge T)
  rw [show radial actual (wedgeRadial actual (hodge T))=radiusSquare actual (hodge T)-
      wedgeRadial actual (radial actual (hodge T)) by exact eq_sub_of_add_eq (by simpa [add_comm] using E)]
  module
end D4FluxActualMiddleHodgeFischerParity
#print axioms AdS4CFT3.D4FluxActualMiddleHodgeFischerParity.star_dc_neg
#print axioms AdS4CFT3.D4FluxActualMiddleHodgeFischerParity.star_mixed_neg
