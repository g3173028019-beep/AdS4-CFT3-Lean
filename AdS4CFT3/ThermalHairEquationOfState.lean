import AdS4CFT3.ThermalHairIsothermalSusceptibility

/-!
# The physical (temperature, source) chart of nonlinear hairy saddles

At a small ordered saddle there are two independent regular variations:
changing the radius at fixed supplied amplitude changes T, and the
genuine isotherm changes j with nonzero differential. These give a
coordinate-free proof that the complete two-by-two physical Jacobian
is invertible. An inverse in each one-dimensional ensemble separately
would not suffice for mixed thermodynamic derivatives.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qEOSX (z : QControl) : QControl := (z.1^2,z.2)
def qEOSR (z : QControl) := qThRad (qEOSX z)
def qEOSY (g γ b : ℝ) (z : QControl) := qFreeState g γ b (qEOSX z)
def qEOST (g γ b : ℝ) (z : QControl) := qThTau g γ b (qEOSX z)/(4*Real.pi)
def qEOSJ (g γ b : ℝ) (z : QControl) := z.1^3*qThDrive g γ b (qEOSX z)
def qEOSA (z : QControl) := z.1*qThLead (qEOSX z)
def qEOSS (γ : ℝ) (z : QControl) := Real.pi*(qEOSR z)^2/γ
def qEOSReadouts (g γ b : ℝ) (z : QControl) : QControl := (qEOST g γ b z,qEOSJ g γ b z)
def qEOSBase (g γ a : ℝ) : QControl := (a,qTC g γ a)

lemma qEOSX_smooth : ContDiff ℝ 1 qEOSX := (contDiff_fst.pow 2).prodMk contDiff_snd

lemma qEOSX_base (g γ a : ℝ) : qEOSX (qEOSBase g γ a)=qFixedX g γ (a^2) := rfl

lemma qEOS_C1 {g γ b : ℝ} {z : QControl} (P : QThChartPoint g γ b (qEOSX z)) :
    ContDiffAt ℝ 1 (qEOSReadouts g γ b) z ∧ ContDiffAt ℝ 1 qEOSA z ∧
      ContDiffAt ℝ 1 (qEOSS γ) z ∧ ContDiffAt ℝ 1 (qEOSY g γ b) z ∧ ContDiffAt ℝ 1 qEOSR z := by
  have X:=qEOSX_smooth.contDiffAt (x:=z)
  have T:ContDiffAt ℝ 1 (qThTau g γ b) (qEOSX z) := contDiffAt_const.add (contDiffAt_fst.mul P.thermal)
  have R:=P.radial.comp z X
  exact ⟨((T.comp z X).div_const _).prodMk ((contDiffAt_fst.pow 3).mul (P.drive.comp z X)),
    contDiffAt_fst.mul (P.leading.comp z X),(contDiffAt_const.mul (R.pow 2)).div_const γ,P.chart.state.comp z X,R⟩

lemma qEOS_readout_id {μ : ℝ} (M : 0<μ) (g γ b : ℝ) (z : QControl) :
    qBFAlpha (qEOSR z) z.1=qEOSA z ∧
      qCritical μ*qEOSA z-qBFBeta (qEOSR z) μ z.1 (qEOSY g γ b z).1=qEOSJ g γ b z := by
  obtain ⟨A,B⟩:=qTh_readouts M g γ b z.1 z.2
  refine ⟨A,?_⟩
  change qCritical μ*qBFAlpha (qEOSR z) z.1-qBFBeta (qEOSR z) μ z.1 (qEOSY g γ b z).1=qEOSJ g γ b z at B
  rw [show qBFAlpha (qEOSR z) z.1=qEOSA z from A] at B; exact B

lemma qEOS_geometry_temperature {g γ b : ℝ} {z : QControl} (P : QThChartPoint g γ b (qEOSX z)) :
    qAreaTemperature g γ (qEOSR z) (qHairField z.1 (qEOSY g γ b z).1)/(4*Real.pi)=qEOST g γ b z := by
  have J:=actual_areal_temperature g γ (R:=qEOSR z) (Real.exp_pos _)
    (qFromRatio_seed (qHairH_reg z.1 (qEOSY g γ b z).1))
  have K:=qThCone (g:=g) (γ:=γ) (b:=b) (c:=z.2) P.domain
  exact congrArg (·/(4*Real.pi)) (tendsto_nhds_unique J K)

lemma qEOS_temperature_vertical {g γ b a c : ℝ} (P : QThChartPoint g γ b (a^2,c)) :
    qGradC (qEOST g γ b) (a,c)=a^2*qGradC (qThK g γ b) (a^2,c)/(4*Real.pi) := by
  have F:=(qEOS_C1 (z:=(a,c)) P).1.fst
  apply qGrad_vertical_slice (F.differentiableAt one_ne_zero)
  let x:QControl:=(a^2,c)
  have D:=P.thermal.differentiableAt one_ne_zero
  have K:=D.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c (a^2)).prodMk (hasDerivAt_id' c))
  exact ((K.const_mul (a^2)).const_add 2).div_const _

/-- Linear algebra in a physical tangent basis. No numerical
determinant sign or conditioning assumption is used. -/
lemma qEOS_invertible_from_transverse {L : QControl→L[ℝ]QControl} {v j : ℝ}
    (I : L (1,v)=(0,j)) (J : j≠0) (N : (L (0,1)).1≠0) : L.IsInvertible := by
  have ker : ∀ z : QControl, L z=0 → z=0 := by
    rintro ⟨s,c⟩ Z
    have e : ((s,c):QControl)=s • ((1,v):QControl)+(c-s*v) • ((0,1):QControl) := by ext <;> simp
    rw [e,map_add,map_smul,map_smul,I] at Z
    have h1:=congrArg Prod.fst Z
    change s*0+(c-s*v)*(L (0,1)).1=0 at h1
    have C : c-s*v=0 := (mul_eq_zero.mp (by simpa only [mul_zero,zero_add] using h1)).resolve_right N
    have h2:=congrArg Prod.snd Z
    change s*j+(c-s*v)*(L (0,1)).2=0 at h2
    rw [C,zero_mul,add_zero] at h2; have S := (mul_eq_zero.mp h2).resolve_right J
    subst s; simp at C; subst c; rfl
  have inj : Function.Injective L := fun u v E=>sub_eq_zero.mp (ker (u-v) (by rw [map_sub,E,sub_self]))
  have sur : Function.Surjective L := (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur),rfl⟩

lemma qEOS_at_ordered {g γ a : ℝ} {C : ℝ→ℝ} (A : a≠0) (H : QNonlinearIsotherm g γ a C) :
    qEOSReadouts g γ (qFixBase g γ) (qEOSBase g γ a)=(qFixedTau g γ (a^2)/(4*Real.pi),0) := by
  let b:=qFixBase g γ; let x:=qFixedX g γ (a^2)
  have R : qThRad x=qTR g γ a := by change qThRad (qFixedX g γ (a^2))=_; rw [←H.centerControl]; exact H.radius
  have P:=qThRad_unique (x:=x) (R:=qThRad x) (Real.exp_pos _) (by
    have E:=H.path.eqn.self_of_nhds.2
    change qShapeShift (qIsoR C a)=a^2*C a at E
    rw [H.radius,H.center,←R] at E; exact E)
  have J:= (qTh_readouts (μ:=1) zero_lt_one g γ b a (C a)).2
  change qIsoDrive 1 g γ C a=a^3*qThDrive g γ b (qIsoX C a) at J
  rw [H.zeroDrive zero_lt_one A,H.centerControl] at J
  apply Prod.ext
  · change qThTau g γ b x/(4*Real.pi)=_
    rw [qThTau_geometric _ _ _ P.1,R]; rfl
  · exact J.symm

theorem actual_thermal_coordinate_inverse {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, let b:=qFixBase g γ; let z:=qEOSBase g γ a
      let θ : QControl := (qFixedTau g γ (a^2)/(4*Real.pi),0)
      ∃ h : QControl→QControl, ContDiffAt ℝ 1 h θ ∧ h θ=z ∧
        (∀ᶠ p : QControl in 𝓝 θ, qEOSReadouts g γ b (h p)=p) ∧
        (∀ᶠ u : QControl in 𝓝 z, h (qEOSReadouts g γ b u)=u) := by
  let b:=qFixBase g γ
  have P:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ b)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds P,actual_nonlinear_isothermal_contour g γ,
    actual_isotherm_observed_jets M g γ,eventually_nhdsWithin_of_eventually_nhds (qIso_slope_positive G Y),
    self_mem_nhdsWithin] with a X U J V n
  have A : a≠0 := n; obtain ⟨C,H⟩:=U
  let z:=qEOSBase g γ a; let m:=qEOSReadouts g γ b; let L:=fderiv ℝ m z
  have W : ContDiffAt ℝ 1 m z := (qEOS_C1 (z:=z) X).1
  have D : HasFDerivAt m L z := (W.differentiableAt one_ne_zero).hasFDerivAt
  have E : (a,C a)=z := by change (a,C a)=(a,qTC g γ a); rw [H.center]
  have Q:=D.comp_hasDerivAt_of_eq a ((hasDerivAt_id' a).prodMk (H.smooth.differentiableAt one_ne_zero).hasDerivAt) E.symm
  have N : ∀ᶠ t : ℝ in 𝓝 a, qEOST g γ b (t,C t)=qFixedTau g γ (a^2)/(4*Real.pi) := by
    filter_upwards [H.physicalTemperature,H.path.eqn] with t h eq
    have P0 : 0<1-t^2*C t := (qThRad_unique (R:=qIsoR C t) (x:=qIsoX C t) (Real.exp_pos _) eq.2).1
    exact congrArg (·/(4*Real.pi)) (tendsto_nhds_unique (qThCone (g:=g) (γ:=γ) (b:=b) P0) h)
  have B : HasDerivAt (fun t=>qEOST g γ b (t,C t)) 0 a :=
    (hasDerivAt_const a (qFixedTau g γ (a^2)/(4*Real.pi))).congr_of_eventuallyEq N
  have O : (fun t=>qEOSJ g γ b (t,C t))=qIsoDrive μ g γ C := funext fun t=>(qTh_readouts M g γ b t (C t)).2.symm
  have S:=(J C H).2.hasDerivAt; rw [←O] at S
  have Lw : L (1,deriv C a)=(0,a^2*qIsoDriveCoeff g γ a) := Q.unique (B.prodMk S)
  have Nc : (L (0,1)).1≠0 := by
    have Y := (D.fst.comp_hasDerivAt (qTC g γ a) ((hasDerivAt_const (qTC g γ a) a).prodMk (hasDerivAt_id' _)))
    have Z : (L (0,1)).1=qGradC (qEOST g γ b) z := by
      exact Y.unique (((qEOS_C1 (z:=z) X).1.fst.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ a).prodMk (hasDerivAt_id' _)))
    rw [Z]; change qGradC (qEOST g γ b) (a,qTC g γ a)≠0
    rw [qEOS_temperature_vertical (c:=qTC g γ a) X]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 A) X.invert) (by positivity)
  obtain ⟨e,he⟩:=qEOS_invertible_from_transverse Lw (mul_ne_zero (pow_ne_zero 2 A) V.2.ne') Nc
  change (e:QControl→L[ℝ]QControl)=L at he
  rw [←he] at D
  let F:=W.hasStrictFDerivAt D one_ne_zero
  let h:=F.localInverse m e z
  have F0 := qEOS_at_ordered A H
  change m z=_ at F0
  rw [←F0]
  exact ⟨h,W.to_localInverse D one_ne_zero,F.localInverse_apply_image,F.eventually_right_inverse,F.eventually_left_inverse⟩

#print axioms actual_thermal_coordinate_inverse
end
end AdS4CFT3.Scalar.Thermal
