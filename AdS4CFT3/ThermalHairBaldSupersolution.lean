import AdS4CFT3.ThermalHairBaldNegativeDirection

/-!
# Explicit positive supersolution on the bald homogeneous BF background

For f=r^(-3/2)(log r+b+c/r²) we compute the **unintegrated** Jacobi
residual. Setting c=3/32 and b=8/3−(log(35/16))/2 makes the residual a
positive multiple of x−1−log x, x=35/(16 r²). Hence this is a nodeless
supersolution on the whole exterior, by a global inequality rather than
sampling the radial coordinate.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFRitzResidual (b c r : ℝ) : ℝ :=
  3*b/4-4*c-2+(3/4)*Real.log r+(35*c/4)*qBFRitzI r

def qBFSuperRobin : ℝ := 8/3-Real.log (35/16)/2

def qBFSuperSubPotential (b c r : ℝ) : ℝ :=
  qBFBaldV r-qBFRitzResidual b c r/qBFRitzX b c r

private lemma qBFsource_power_jet {r : ℝ} (P : 0<r) :
    HasDerivAt (fun t : ℝ => t^(3/2:ℝ)) ((3/2:ℝ)*r^(3/2:ℝ)/r) r := by
  apply (Real.hasDerivAt_rpow_const (p:=(3/2:ℝ)) (Or.inl P.ne')).congr_deriv
  have H : r^(3/2-1:ℝ)*r=r^(3/2:ℝ) := by rw [←Real.rpow_add_one P.ne']; norm_num
  apply (eq_div_iff P.ne').mpr
  rw [←H]; ring

lemma qBFRitzMomentum_value (b c : ℝ) {r : ℝ} (P : 0<r) :
    qBFRadialMomentum (fun _ => 1) qBFBaldF (qBFRitzTrial b c) r =
      r^(3/2:ℝ)*(1-qBFRitzI r)*(qBFRitzY c r-(3/2)*qBFRitzX b c r) := by
  unfold qBFRadialMomentum
  rw [qBFRitzTrial_derivative b c P,qBFBald_ident]
  let v := r^(3/2:ℝ)
  have NP : v≠0 := (Real.rpow_pos_of_pos P _).ne'
  have S : v^2=r^3 := qBFPowerSquare P
  have C : 1*r^2*(r^2-1)/(r*v)=v*(1-qBFRitzI r) := by
    unfold qBFRitzI
    field_simp [P.ne',NP]
    linear_combination (norm := ring_nf) -(r^2-1)*S
  change 1*r^2*(r^2-1)*((qBFRitzY c r-3*qBFRitzX b c r/2)/(r*v))= _
  rw [←C]; ring

/-- The Ricci-derived bald blackening function is used inside the
physical derivative. No residual estimate is an assumption. -/
theorem qBFRitzResidual_equation (b c : ℝ) {r : ℝ} (P : 0<r) :
    HasDerivAt (qBFRadialMomentum (fun _ => 1) qBFBaldF (qBFRitzTrial b c))
      (qBFBaldV r*qBFRitzTrial b c r-qBFRitzResidual b c r/r^(3/2:ℝ)) r := by
  have I := qBFRitzI_jet P
  have Y : HasDerivAt (qBFRitzY c) (4*c*qBFRitzI r/r) r := by
    apply ((I.const_mul (2*c)).const_sub 1).congr_deriv
    ring
  let p := r^(3/2:ℝ)
  let X := qBFRitzX b c r
  let Z := qBFRitzY c r
  let s := qBFRitzI r
  let C := (3/2*(1-s)+2*s)*(Z-(3/2)*X)+(1-s)*(4*c*s-3*Z/2)
  have J : HasDerivAt (qBFRadialMomentum (fun _ => 1) qBFBaldF (qBFRitzTrial b c)) (p/r*C) r := by
    have T := ((qBFsource_power_jet P).fun_mul (I.const_sub 1)).fun_mul
      (Y.fun_sub ((qBFRitzX_jet b c P).const_mul (3/2:ℝ)))
    apply (T.congr_of_eventuallyEq (show qBFRadialMomentum (fun _ => 1) qBFBaldF (qBFRitzTrial b c)
      =ᶠ[𝓝 r] _ from by filter_upwards [Ioi_mem_nhds P] with t H using qBFRitzMomentum_value b c H)).congr_deriv
    dsimp only [p,C,X,Z,s]; ring
  have N : p≠0 := (Real.rpow_pos_of_pos P _).ne'
  have S : p^2=r^3 := qBFPowerSquare P
  have Q : p/r=r^2/p := by
    field_simp [P.ne',N]; linear_combination (norm:=ring_nf) S
  apply J.congr_deriv
  rw [Q]
  change (r^2/p)*C=(-(9/4)*r^2)*(X/p)-qBFRitzResidual b c r/p
  dsimp only [C,X,Z,s]
  unfold qBFRitzY qBFRitzX qBFRitzResidual qBFRitzI
  field_simp [N,P.ne'] <;> ring

lemma qBFSuperRobin_positive : 0<qBFSuperRobin := by
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<35/16)
  unfold qBFSuperRobin
  linarith

lemma qBFSuperX_positive {r : ℝ} (P : 1≤r) : 0<qBFRitzX qBFSuperRobin (3/32) r := by
  have A := Real.log_nonneg P
  have Q := qBFSuperRobin_positive
  unfold qBFRitzX qBFRitzI
  positivity

lemma qBFSuper_field_positive {r : ℝ} (P : 1≤r) : 0<qBFRitzTrial qBFSuperRobin (3/32) r := by
  exact div_pos (qBFSuperX_positive P) (Real.rpow_pos_of_pos (zero_lt_one.trans_le P) _)

/-- The exact residual is globally nonnegative. It can vanish at an
interior point; the proof only needs a weak supersolution inequality. -/
lemma qBFSuper_residual_nonnegative {r : ℝ} (P : 0<r) :
    0≤qBFRitzResidual qBFSuperRobin (3/32) r := by
  have N : (0:ℝ)<35/16 := by norm_num
  have I : 0<(35/16:ℝ)/r^2 := div_pos N (sq_pos_of_pos P)
  have H := Real.log_le_sub_one_of_pos I
  rw [Real.log_div N.ne' (pow_ne_zero 2 P.ne'),Real.log_pow] at H
  unfold qBFRitzResidual qBFRitzI qBFSuperRobin
  push_cast at H
  linear_combination (norm:=ring_nf) (3/8)*H <;> positivity

lemma qBFSuper_subpot_le {r : ℝ} (P : 1≤r) :
    qBFSuperSubPotential qBFSuperRobin (3/32) r≤qBFBaldV r := by
  apply sub_le_self
  exact div_nonneg (qBFSuper_residual_nonnegative (zero_lt_one.trans_le P)) (qBFSuperX_positive P).le

/-- Turn the explicit supersolution into an exact nodeless reference
for a smaller potential. The comparison to the physical potential is
then an energy inequality, not an assumed spectral ordering. -/
theorem qBFSuper_subpotential_mode :
    QBFLoadedMode 1 (fun _ => 1) qBFBaldF (fun r =>
      qBFSuperSubPotential qBFSuperRobin (3/32) r*qBFRitzTrial qBFSuperRobin (3/32) r)
      (qBFRitzTrial qBFSuperRobin (3/32)) := by
  refine ⟨fun r p => qBFRitzTrial_diff _ _ (zero_lt_one.trans p),?_⟩
  intro r P
  have R := zero_lt_one.trans P
  apply (qBFRitzResidual_equation _ _ R).congr_deriv
  unfold qBFSuperSubPotential qBFRitzTrial
  field_simp [(qBFSuperX_positive P.le).ne',(Real.rpow_pos_of_pos R (3/2:ℝ)).ne'] <;> ring

#print axioms qBFRitzResidual_equation
#print axioms qBFSuper_residual_nonnegative
#print axioms qBFSuper_subpotential_mode
end
end AdS4CFT3.Scalar.Thermal
