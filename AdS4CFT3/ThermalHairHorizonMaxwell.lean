import AdS4CFT3.ThermalHairHorizonEquation

/-!
# The horizon two-form is dT∧dS

For each physical variation the temperature has one term proportional
to δR and a second term −T(δχ+2γrφ′δφ). The former term is **common to
both variations** and cancels in the alternating product. This converts
the horizon reading of the conserved static two-current into the actual
Hawking temperature and entropy derivatives, not a postulated free-energy
Hessian. We never divide by surface gravity. Material variations along
the moving horizon are distinguished from fixed-areal variations.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFHawkingReading (γ : ℝ) (V R χ φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(χ s))*qBFHorizonGradient γ (R s) (V (φ s))/(4*Real.pi)

def qBFAreaReading (γ : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.pi*(R s)^2/γ

/-- Definition of a horizon field jet. The radius, redshift, scalar, and
mass are values along the *moving* horizon. The quantities h.lapse,
h.field and dm, by contrast, are variations at fixed areal radius; the
material derivatives include their actual radial transport. -/
structure QBFHorizonDeformation (γ R χ φ p : ℝ) (V : ℝ → ℝ) (h : QBFHorizonTangent) where
  base : ℝ
  radii : ℝ → ℝ
  lapses : ℝ → ℝ
  fields : ℝ → ℝ
  masses : ℝ → ℝ
  dR : ℝ
  dm : ℝ
  radius_read : radii base=R
  lapse_read : lapses base=χ
  field_read : fields base=φ
  radius_jet : HasDerivAt radii dR base
  lapse_jet : HasDerivAt lapses (h.lapse-γ*R*p^2*dR) base
  field_jet : HasDerivAt fields (h.field+p*dR) base
  mass_jet : HasDerivAt masses (dm+γ*R^2*V φ*dR) base
  horizon_mass : ∀ᶠ s in 𝓝 base, masses s=qBFHorizonMass (radii s)

variable {γ R χ φ p : ℝ} {V : ℝ → ℝ} {h k : QBFHorizonTangent}

def QBFHorizonDeformation.temp (H : QBFHorizonDeformation γ R χ φ p V h) : ℝ → ℝ :=
  qBFHawkingReading γ V H.radii H.lapses H.fields

def QBFHorizonDeformation.entropy (H : QBFHorizonDeformation γ R χ φ p V h) : ℝ → ℝ :=
  qBFAreaReading γ H.radii

def qBFCommonTemperature (γ R χ vh : ℝ) : ℝ :=
  Real.exp (-χ)*qBFHorizonGradient γ R vh/(4*Real.pi)

def qBFCommonDrift (γ R χ p vh : ℝ) : ℝ :=
  Real.exp (-χ)/(4*Real.pi)*
    ((3-2*γ*vh)+1/R^2-γ*R*p^2*qBFHorizonGradient γ R vh)

/-- Differentiation of the horizon mass datum forces the geometric charge
normalization; in particular it is not the derivative of a fixed mass. -/
lemma QBFHorizonDeformation.mass_readout (H : QBFHorizonDeformation γ R χ φ p V h) :
    H.dm=((3*R^2-1)/2-γ*R^2*V φ)*H.dR := by
  have Q : HasDerivAt qBFHorizonMass ((3*R^2-1)/2) R := by
    apply ((((hasDerivAt_id' R).fun_pow 3).fun_sub (hasDerivAt_id' R)).div_const 2).congr_deriv
    norm_num
  have E := H.mass_jet.unique (((H.radius_read ▸ Q).comp H.base H.radius_jet).congr_of_eventuallyEq H.horizon_mass)
  rw [H.radius_read] at E
  linear_combination E

lemma QBFHorizonDeformation.charge_readout (H : QBFHorizonDeformation γ R χ φ p V h)
    (P : 0<R) :
    Real.exp (-χ)*H.dm=2*Real.pi*R*qBFCommonTemperature γ R χ (V φ)*H.dR := by
  rw [H.mass_readout]
  unfold qBFCommonTemperature qBFHorizonGradient
  field_simp [P.ne',Real.pi_ne_zero]; ring

lemma QBFHorizonDeformation.entropy_jet (H : QBFHorizonDeformation γ R χ φ p V h) :
    HasDerivAt H.entropy (2*Real.pi*R*H.dR/γ) H.base := by
  apply (((H.radius_jet.fun_pow 2).const_mul Real.pi).div_const γ).congr_deriv
  rw [H.radius_read]; norm_num; ring

/-- The varied Hawking reading is an ordinary derivative along the
material horizon. At a nonzero charge we retain the full lapse work.
At an extremal background the formula is still regular. -/
lemma QBFHorizonDeformation.temperature_jet (H : QBFHorizonDeformation γ R χ φ p V h)
    (P : 0<R) {vp : ℝ} (V1 : HasDerivAt V vp φ)
    (KG : qBFHorizonGradient γ R (V φ)*p=vp) :
    HasDerivAt H.temp
      (qBFCommonDrift γ R χ p (V φ)*H.dR -
        qBFCommonTemperature γ R χ (V φ)*qBFHorizonWork γ R p h) H.base := by
  have Z := (H.field_read ▸ V1).comp H.base H.field_jet
  have N : H.radii H.base ≠ 0 := by rw [H.radius_read]; exact P.ne'
  have C := (((Z.const_mul (2*γ)).const_sub 3).fun_mul H.radius_jet).fun_sub
    ((hasDerivAt_const H.base (1:ℝ)).fun_div H.radius_jet N)
  have T := ((H.lapse_jet.neg.exp).fun_mul C).div_const (4*Real.pi)
  apply T.congr_deriv
  simp only [Function.comp_apply,Pi.neg_apply,H.lapse_read,H.field_read,H.radius_read]
  rw [←KG]
  unfold qBFCommonDrift qBFCommonTemperature qBFHorizonWork qBFHorizonGradient
  field_simp [P.ne',Real.pi_ne_zero]; ring

/-- Eliminate the auxiliary horizon data in the alternating readout.
Although each temperature derivative has a metric and scalar drift,
neither remains in this two-form. -/
theorem bf_horizon_work_is_thermal_area_wedge
    (H : QBFHorizonDeformation γ R χ φ p V h) (K : QBFHorizonDeformation γ R χ φ p V k)
    (P : 0<R) (G : γ≠0) {vp : ℝ} (V1 : HasDerivAt V vp φ)
    (KG : qBFHorizonGradient γ R (V φ)*p=vp) :
    (Real.exp (-χ)*H.dm)*qBFHorizonWork γ R p k -
      (Real.exp (-χ)*K.dm)*qBFHorizonWork γ R p h =
      γ*(deriv H.temp H.base*deriv K.entropy K.base -
        deriv K.temp K.base*deriv H.entropy H.base) := by
  rw [H.charge_readout P,K.charge_readout P,(H.temperature_jet P V1 KG).deriv,
    (K.temperature_jet P V1 KG).deriv,H.entropy_jet.deriv,K.entropy_jet.deriv]
  field_simp [G]; ring

/-- Static Maxwell relation for fixed boundary lapse. Its input 'Ward'
is exactly the already proved two-boundary field equation, not
integrability of an alleged thermodynamic potential. The horizon
regularity EOM derives the KG force balance; the entropy and temperature
jets are not fitted from a response curve. -/
theorem bf_two_variation_maxwell
    {D M f pot force : ℝ → ℝ} {vp : ℝ} {a b : QBFTrace}
    (E : QBFHorizonExterior R γ (Real.exp (-χ)) p (V φ) vp D M f pot force)
    (H : QBFHorizonDeformation γ R χ φ p V h) (K : QBFHorizonDeformation γ R χ φ p V k)
    (G : γ≠0) (V1 : HasDerivAt V vp φ)
    (Ward : γ*(1*a.pair b)-(Real.exp (-χ)*K.dm)*0+(Real.exp (-χ)*H.dm)*0 =
      (Real.exp (-χ)*H.dm)*qBFHorizonWork γ R p k-(Real.exp (-χ)*K.dm)*qBFHorizonWork γ R p h) :
    a.pair b=deriv H.temp H.base*deriv K.entropy K.base -
      deriv K.temp K.base*deriv H.entropy H.base := by
  rw [bf_horizon_work_is_thermal_area_wedge H K E.radius G V1 E.force_balance] at Ward
  simp only [one_mul,mul_zero,sub_zero,add_zero] at Ward
  exact (mul_right_inj' G).mp Ward

#print axioms QBFHorizonDeformation.temperature_jet
#print axioms bf_horizon_work_is_thermal_area_wedge
#print axioms bf_two_variation_maxwell
end
end AdS4CFT3.Scalar.Thermal
