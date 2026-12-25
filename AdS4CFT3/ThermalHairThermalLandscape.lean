import AdS4CFT3.ThermalHairFixedRadiusControl

/-!
# A local scalar equation of state with a vertical control

A constant-temperature path is an actual local level set, not the
vector orthogonal to a gradient by fiat. The following real two-control
implicit lemma constructs the level, proves local uniqueness, and gives
its slope in observed coordinates. It is used at nonzero amplitude;
the temperature gradient vanishes vertically at the bifurcation itself.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qGradS (F : QControl → ℝ) (x : QControl) := fderiv ℝ F x ((1,0):QControl)
def qGradC (F : QControl → ℝ) (x : QControl) := fderiv ℝ F x ((0,1):QControl)

lemma qGrad_apply (F : QControl→ℝ) (x : QControl) (s c : ℝ) :
    fderiv ℝ F x (s,c)=s*qGradS F x+c*qGradC F x := by
  have J : (s,c)=s • ((1,0):QControl)+c • ((0,1):QControl) := by ext <;> simp
  rw [J,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; rfl

lemma qGrad_cont {F : QControl→ℝ} {x : QControl} (C : ContDiffAt ℝ 1 F x) :
    ContinuousAt (qGradS F) x ∧ ContinuousAt (qGradC F) x :=
  ⟨(C.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const,
   (C.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const⟩

lemma qGrad_vertical_slice {F : QControl→ℝ} {s c u : ℝ} (D : DifferentiableAt ℝ F (s,c))
    (J : HasDerivAt (fun v => F (s,v)) u c) : qGradC F (s,c)=u := by
  exact (D.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c s).prodMk (hasDerivAt_id' c))).unique J

lemma qGrad_horizontal_slice {F : QControl→ℝ} {s c u : ℝ} (D : DifferentiableAt ℝ F (s,c))
    (J : HasDerivAt (fun v => F (v,c)) u s) : qGradS F (s,c)=u := by
  exact (D.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s c))).unique J

def qGradAut (p : ℝ) (P : p≠0) : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 p P)

lemma qGradC_invertible {F : QControl→ℝ} {x : QControl} (N : qGradC F x≠0) :
    (fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine ⟨qGradAut (qGradC F x) N,?_⟩
  apply ContinuousLinearMap.ext; intro t
  change qGradAut (qGradC F x) N t=fderiv ℝ F x (0,t)
  rw [qGrad_apply]; simp [qGradAut,ContinuousLinearEquiv.unitsEquivAut_apply,mul_comm]

/-- Every sufficiently nearby solution on the same contour is uniquely
selected by the horizontal control. Both existence and uniqueness
concern a neighborhood, not a linearized saddle alone. -/
theorem qPhysicalLevel_ift {F : QControl→ℝ} {s c : ℝ}
    (D : ContDiffAt ℝ 1 F (s,c)) (N : qGradC F (s,c)≠0) :
    ∃ C : ℝ→ℝ, C s=c ∧ HasStrictDerivAt C (-(qGradS F (s,c))/qGradC F (s,c)) s ∧
      (∀ᶠ z : ℝ in 𝓝 s, F (z,C z)=F (s,c)) ∧
      (∀ᶠ x : QControl in 𝓝 (s,c), F x=F (s,c) ↔ C x.1=x.2) ∧ ContDiffAt ℝ 1 C s := by
  let J := D.hasStrictFDerivAt_fderiv one_ne_zero
  let I := qGradC_invertible N
  let C := J.implicitFunctionOfProdDomain I
  have U : ∀ᶠ x : QControl in 𝓝 (s,c), F x=F (s,c) ↔ C x.1=x.2 :=
    J.eventually_apply_eq_iff_implicitFunctionOfProdDomain I
  have A : C s=c := U.self_of_nhds.mp rfl
  have L : ∀ᶠ t : ℝ in 𝓝 s, F (t,C t)=F (s,c) := J.eventually_apply_implicitFunctionOfProdDomain I
  have Hs := (J.hasStrictFDerivAt_implicitFunctionOfProdDomain I).hasStrictDerivAt
  have H : DifferentiableAt ℝ C s := Hs.hasDerivAt.differentiableAt
  have Z := J.hasFDerivAt
  rw [←A] at Z
  have P := Z.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk H.hasDerivAt)
  have T := (hasDerivAt_const s (F (s,c))).congr_of_eventuallyEq L
  have S := P.unique T
  rw [A,qGrad_apply,one_mul] at S
  refine ⟨C,A,Hs.congr_deriv ?_,L,U,D.contDiffAt_implicitFunction one_ne_zero I⟩
  rw [←Hs.hasDerivAt.deriv]
  apply (eq_div_iff N).2; linarith

/-- If τ=2+sK, the physical gradient is determined by that of the
regular desingularized readout K. The vertical derivative is s K_c,
hence inversion must be performed at s≠0. -/
lemma qDesing_grad {K : QControl→ℝ} {s c : ℝ} (D : DifferentiableAt ℝ K (s,c)) :
    let T := fun x : QControl => 2+x.1*K x
    qGradS T (s,c)=K (s,c)+s*qGradS K (s,c) ∧ qGradC T (s,c)=s*qGradC K (s,c) := by
  let T := fun x : QControl => 2+x.1*K x
  have J : DifferentiableAt ℝ T (s,c) := (differentiableAt_const _).add (differentiableAt_fst.mul D)
  have S := D.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s c))
  have C := D.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c s).prodMk (hasDerivAt_id' c))
  refine ⟨qGrad_horizontal_slice J (((hasDerivAt_id' s).fun_mul S).const_add 2 |>.congr_deriv ?_),
    qGrad_vertical_slice J ((C.const_mul s).const_add 2 |>.congr_deriv ?_)⟩ <;>
    simp [qGradS,qGradC,Function.comp_apply] <;> ring

def qThermalLevelVector (K : QControl→ℝ) (x : QControl) : QControl :=
  (x.1,-(K x+x.1*qGradS K x)/qGradC K x)

lemma qThermalLevelVector_cont {K : QControl→ℝ} {x : QControl}
    (D : ContDiffAt ℝ 1 K x) (N : qGradC K x≠0) :
    ContinuousAt (qThermalLevelVector K) x :=
  continuousAt_fst.prodMk (((D.continuousAt.add (continuousAt_fst.mul (qGrad_cont D).1)).neg).div (qGrad_cont D).2 N)

theorem qDesing_isothermal_path {K : QControl→ℝ} {a c : ℝ} (A : a≠0)
    (D : ContDiffAt ℝ 1 K (a^2,c)) (N : qGradC K (a^2,c)≠0) :
    ∃ C : ℝ→ℝ, C a=c ∧
      HasStrictDerivAt (fun t => (t^2,C t)) ((2/a) • qThermalLevelVector K (a^2,c)) a ∧
      (∀ᶠ t : ℝ in 𝓝 a, t^2*K (t^2,C t)=a^2*K (a^2,c)) ∧ ContDiffAt ℝ 1 C a := by
  let T := fun x : QControl => 2+x.1*K x
  have Z : ContDiffAt ℝ 1 T (a^2,c) := contDiffAt_const.add (contDiffAt_fst.mul D)
  have H := qDesing_grad (D.differentiableAt one_ne_zero)
  change qGradS T (a^2,c)=_ ∧ qGradC T (a^2,c)=_ at H
  obtain ⟨C,E,J,L,_,F⟩ := qPhysicalLevel_ift Z (H.2 ▸ mul_ne_zero (pow_ne_zero 2 A) N)
  let P := (hasStrictDerivAt_id (𝕜:=ℝ) a).fun_pow 2
  have B := J.comp a P
  refine ⟨fun t => C (t^2),E,(P.prodMk B).congr_deriv ?_,?_,F.comp a (contDiffAt_id.pow 2)⟩
  · rw [H.1,H.2]; ext <;> simp [qThermalLevelVector] <;> field_simp [A,N] <;> ring
  · filter_upwards [P.hasDerivAt.continuousAt.tendsto.eventually L] with t h
    exact add_left_cancel (show 2+t^2*K (t^2,C (t^2))=2+a^2*K (a^2,c) from h)

#print axioms qPhysicalLevel_ift
#print axioms qDesing_isothermal_path
end
end AdS4CFT3.Scalar.Thermal
