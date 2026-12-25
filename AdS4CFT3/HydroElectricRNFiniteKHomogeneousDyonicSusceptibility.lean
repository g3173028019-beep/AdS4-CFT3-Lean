import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicThermodynamicHessian
/-!
# True inverse thermodynamic susceptibility with arbitrary magnetic charge

Invert the symmetric physical area-energy Hessian. Arbitrary
independent variations of the three intensive conjugates
are represented by a unique actual horizon-area and two-charge
parameter tangent. All diagonal and off-diagonal susceptibility
entries are explicit; the mixed Maxwell relations and the
strictly positive quadratic form follow from the true inverse,
not an assumed thermodynamic reciprocity ansatz.
-/
noncomputable section
set_option maxHeartbeats 250000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic

def thermalSchur (A q p H:ℝ):ℝ:=3*H/4+effCharge A q p*H^5/4
def areaSuscept (A q p H T U V:ℝ):ℝ:=
  (T+q*H^2*U/2+p*H^2*V/2)/thermalSchur A q p H
def electricSuscept (A q p H T U V:ℝ):ℝ:=
  A*U/(2*H)+q*H^2*areaSuscept A q p H T U V/2
def magneticSuscept (A q p H T U V:ℝ):ℝ:=
  A*V/(2*H)+p*H^2*areaSuscept A q p H T U V/2

lemma thermalSchur_pos {A H:ℝ} (AP:0<A) (HP:0<H) (q p:ℝ):
    0<thermalSchur A q p H:=by
  unfold thermalSchur effCharge
  positivity

theorem exact_thermodynamic_inverse {A H:ℝ} (AP:0<A) (HP:0<H) (q p T U V:ℝ):
    let X:=areaSuscept A q p H T U V
    let Y:=electricSuscept A q p H T U V
    let Z:=magneticSuscept A q p H T U V
    HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z=T ∧
    HessSQ A q H*X+HessQQ A H*Y=U ∧ HessSQ A p H*X+HessQQ A H*Z=V:=by
  let X:=areaSuscept A q p H T U V
  let Y:=electricSuscept A q p H T U V
  let Z:=magneticSuscept A q p H T U V
  have S:=thermalSchur_pos AP HP q p
  have E:thermalSchur A q p H*X=T+q*H^2*U/2+p*H^2*V/2:=by
    unfold X areaSuscept
    field_simp [S.ne']
  have Y0:Y=A*U/(2*H)+q*H^2*X/2:=rfl
  have Z0:Z=A*V/(2*H)+p*H^2*X/2:=rfl
  change HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z=T ∧
    HessSQ A q H*X+HessQQ A H*Y=U ∧ HessSQ A p H*X+HessQQ A H*Z=V
  rw [Y0,Z0]
  constructor
  · have D:HessSS A q p H*X+HessSQ A q H*(A*U/(2*H)+q*H^2*X/2)+
      HessSQ A p H*(A*V/(2*H)+p*H^2*X/2)=thermalSchur A q p H*X-q*H^2*U/2-p*H^2*V/2:=by
      unfold HessSS HessSQ thermalSchur effCharge
      field_simp [AP.ne',HP.ne']
      ring
    rw [D,E]
    ring
  · constructor <;>unfold HessSQ HessQQ <;>field_simp [AP.ne',HP.ne'] <;>ring

theorem actual_intensive_source_tangent {A H:ℝ} (AP:0<A) (HP:0<H) (q p T U V:ℝ):
    ∃X Y Z:ℝ,
      HasDerivAt (fun t=>horizonArea (entropyRay H X t)) X 0∧
      HasDerivAt (fun t=>areaConjugate A (q+t*Y) (p+t*Z) (entropyRay H X t)) T 0∧
      HasDerivAt (fun t=>chargeConjugate A (entropyRay H X t) (q+t*Y)) U 0∧
      HasDerivAt (fun t=>chargeConjugate A (entropyRay H X t) (p+t*Z)) V 0∧
      ∀X' Y' Z':ℝ,
        HasDerivAt (fun t=>areaConjugate A (q+t*Y') (p+t*Z') (entropyRay H X' t)) T 0→
        HasDerivAt (fun t=>chargeConjugate A (entropyRay H X' t) (q+t*Y')) U 0→
        HasDerivAt (fun t=>chargeConjugate A (entropyRay H X' t) (p+t*Z')) V 0→
        X'=X∧Y'=Y∧Z'=Z:=by
  let X:=areaSuscept A q p H T U V
  let Y:=electricSuscept A q p H T U V
  let Z:=magneticSuscept A q p H T U V
  obtain ⟨TX,UY,VZ⟩:=exact_thermodynamic_inverse AP HP q p T U V
  refine ⟨X,Y,Z,actual_area_coordinate_ray HP.ne' X,
    (actual_area_conjugate_Hessian HP.ne' A q p X Y Z).congr_deriv TX,
    (actual_charge_conjugate_Hessian A H q X Y).congr_deriv UY,
    (actual_charge_conjugate_Hessian A H p X Z).congr_deriv VZ,?_⟩
  intro X' Y' Z' T' U' V'
  have t:=T'.unique (actual_area_conjugate_Hessian HP.ne' A q p X' Y' Z')
  have u:=U'.unique (actual_charge_conjugate_Hessian A H q X' Y')
  have v:=V'.unique (actual_charge_conjugate_Hessian A H p X' Z')
  have eT:HessSS A q p H*(X'-X)+HessSQ A q H*(Y'-Y)+HessSQ A p H*(Z'-Z)=0:=by linear_combination -t-TX
  have eU:HessSQ A q H*(X'-X)+HessQQ A H*(Y'-Y)=0:=by linear_combination -u-UY
  have eV:HessSQ A p H*(X'-X)+HessQQ A H*(Z'-Z)=0:=by linear_combination -v-VZ
  by_contra E
  push_neg at E
  have nonzero:(X'-X)≠0∨(Y'-Y)≠0∨(Z'-Z)≠0:=by
    by_contra! N
    exact E (sub_eq_zero.mp N.1) (sub_eq_zero.mp N.2.1) (sub_eq_zero.mp N.2.2)
  have F:=strict_dyonic_energy_hessian AP HP q p (X'-X) (Y'-Y) (Z'-Z) nonzero
  unfold energyHessianForm at F
  rw [eT,eU,eV] at F
  simp at F

theorem inverse_thermodynamic_reciprocity (A q p H:ℝ):
    areaSuscept A q p H 0 1 0=electricSuscept A q p H 1 0 0∧
    areaSuscept A q p H 0 0 1=magneticSuscept A q p H 1 0 0∧
    electricSuscept A q p H 0 0 1=magneticSuscept A q p H 0 1 0:=by
  unfold electricSuscept magneticSuscept areaSuscept
  constructor
  · ring
  constructor <;>ring

theorem inverse_thermodynamic_strict_form {A H:ℝ} (AP:0<A) (HP:0<H)
    (q p T U V:ℝ) (nz:T≠0∨U≠0∨V≠0):
    0<T*areaSuscept A q p H T U V+U*electricSuscept A q p H T U V+V*magneticSuscept A q p H T U V:=by
  let X:=areaSuscept A q p H T U V
  let Y:=electricSuscept A q p H T U V
  let Z:=magneticSuscept A q p H T U V
  obtain ⟨E,F,G⟩:=exact_thermodynamic_inverse AP HP q p T U V
  have n:X≠0∨Y≠0∨Z≠0:=by
    by_contra! C
    change HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z=T at E
    change HessSQ A q H*X+HessQQ A H*Y=U at F
    change HessSQ A p H*X+HessQQ A H*Z=V at G
    simp only [C.1,C.2.1,C.2.2] at E F G
    simp only [mul_zero,add_zero] at E F G
    exact nz.elim (fun n=>n E.symm) (fun e=>e.elim (fun n=>n F.symm) (fun n=>n G.symm))
  have P:=strict_dyonic_energy_hessian AP HP q p X Y Z n
  unfold energyHessianForm at P
  change HessSS A q p H*X+HessSQ A q H*Y+HessSQ A p H*Z=T at E
  change HessSQ A q H*X+HessQQ A H*Y=U at F
  change HessSQ A p H*X+HessQQ A H*Z=V at G
  rw [E,F,G] at P
  change 0<T*X+U*Y+V*Z
  linarith only [P, mul_comm T X,mul_comm U Y,mul_comm V Z]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic
