import AdS4CFT3.HydroNonlinearRNJumpGeometry

/-!
# The downstream horizon selected by a finite pressure jump

The charge-density/pressure composition on the black-brane family is
strictly increasing up to extremality. This turns the jump balance,
which would otherwise specify only boundary fluxes, into existence
and uniqueness of a genuine nonextremal downstream horizon.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def horizonComposition (Q : ℝ) := 64*Q^6/(1+Q^2)^4

theorem eos_composition {r : ℝ} (rp : 0<r) (Q : ℝ) :
    RN.numberDensity Q r^6/(RN.pressure Q r)^4=horizonComposition Q := by
  unfold RN.numberDensity RN.pressure horizonComposition
  field_simp [rp.ne',show 1+Q^2≠0 by positivity]; ring

theorem composition_deriv (Q : ℝ) :
    HasDerivAt horizonComposition (128*Q^5*(3-Q^2)/(1+Q^2)^5) Q := by
  have X:=hasDerivAt_id' Q
  apply (((X.fun_pow 6).const_mul 64).fun_div (((X.fun_pow 2).const_add 1).fun_pow 4)
    (by positivity)).congr_deriv
  field_simp [show 1+Q^2≠0 by positivity]; ring

theorem composition_strict : StrictMonoOn horizonComposition (Ioo 0 (Real.sqrt 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    ((continuous_iff_continuousAt.mpr (fun Q=>(composition_deriv Q).continuousAt)).continuousOn)
  intro Q h; obtain ⟨p,s⟩:=interior_subset h
  have sq:Q^2<3 := (Real.lt_sqrt p.le).mp s
  rw [(composition_deriv Q).deriv]; have :=sub_pos.mpr sq; positivity

theorem hot_mem {Q : ℝ} (qp : 0<Q) (hot : Q^2<3) : Q∈Ioo 0 (Real.sqrt 3) := by
  exact ⟨qp,Real.lt_sqrt_of_sq_lt hot⟩

theorem select_downstream_charge {Q z : ℝ} (qp : 0<Q) (hot : Q^2<3) (p : 1<z) :
    ∃! P:ℝ,(0<P ∧ P<Q) ∧ horizonComposition P=horizonComposition Q*compositionLoss z := by
  let D:=horizonComposition Q*compositionLoss z
  have qq:0<horizonComposition Q := by unfold horizonComposition; positivity
  obtain ⟨lp,lt⟩:=composition_bounds p
  have dp:0<D := mul_pos qq lp
  have dl:D<horizonComposition Q := mul_lt_of_lt_one_right qq lt
  have h0:horizonComposition 0=0 := by norm_num [horizonComposition]
  have C:Continuous horizonComposition := continuous_iff_continuousAt.mpr (fun x=>(composition_deriv x).continuousAt)
  obtain ⟨P,m,e⟩:=intermediate_value_Icc qp.le C.continuousOn (show D∈Icc (horizonComposition 0) (horizonComposition Q)
    from ⟨by rw [h0]; exact dp.le,dl.le⟩)
  have lo:0<P := lt_of_le_of_ne m.1 (fun n=>by subst P; rw [h0] at e; linarith)
  have hi:P<Q := lt_of_le_of_ne m.2 (fun n=>by subst P; linarith)
  refine ⟨P,⟨⟨lo,hi⟩,e⟩,?_⟩
  intro t th
  have M:=hot_mem qp hot
  exact composition_strict.injOn ⟨th.1.1,th.1.2.trans M.2⟩ ⟨lo,hi.trans M.2⟩ (th.2.trans e.symm)

def pressureRadius (Q P : ℝ) := (P/(1+Q^2))^((3:ℝ)⁻¹)

theorem pressure_radius {P : ℝ} (pp : 0<P) (Q : ℝ) :
    0<pressureRadius Q P ∧ RN.pressure Q (pressureRadius Q P)=P := by
  have d:0<P/(1+Q^2) := div_pos pp (by positivity)
  refine ⟨Real.rpow_pos_of_pos d _,?_⟩
  unfold pressureRadius RN.pressure
  have c:=Real.rpow_inv_natCast_pow (n:=3) d.le (by decide)
  norm_num only [Nat.cast_ofNat] at c; simp only [one_div] at c; rw [c]
  field_simp [show 1+Q^2≠0 by positivity]

theorem radius_from_pressure {P r : ℝ} (rp : 0<r) (pp : 0<P) (Q : ℝ) (h : RN.pressure Q r=P) :
    r=pressureRadius Q P := by
  obtain ⟨R,e⟩:=pressure_radius pp Q
  have e':RN.pressure Q (pressureRadius Q P)=RN.pressure Q r := e.trans h.symm
  unfold RN.pressure at e'
  exact ((pow_left_inj₀ R.le rp.le (by decide : 3≠0)).mp
    (mul_left_cancel₀ (by positivity : 1+Q^2≠0) e')).symm

/-- Both primitive horizon parameters are fixed by the pressure jump
and the incoming composition. No free downstream chemical potential
is left after the charge-flux condition. -/
theorem unique_downstream_state {Q r z : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (p : 1<z) :
    ∃! S:ℝ × ℝ, 0<S.1 ∧ S.1<Q ∧ 0<S.2 ∧
      RN.pressure S.1 S.2=z*RN.pressure Q r ∧
      horizonComposition S.1=horizonComposition Q*compositionLoss z := by
  obtain ⟨P,⟨b,E⟩,unique⟩:=select_downstream_charge qp hot p
  have pressure:0<z*RN.pressure Q r := by unfold RN.pressure; have :=zero_lt_one.trans p; positivity
  obtain ⟨R,h⟩:=pressure_radius pressure P
  refine ⟨(P,pressureRadius P (z*RN.pressure Q r)),⟨b.1,b.2,R,h,E⟩,?_⟩
  rintro ⟨t,u⟩ ⟨t0,tq,u0,ph,ch⟩
  have eq:t=P := unique t ⟨⟨t0,tq⟩,ch⟩
  apply Prod.ext eq
  change u=pressureRadius P _; rw [←eq]; exact radius_from_pressure u0 pressure t ph

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
