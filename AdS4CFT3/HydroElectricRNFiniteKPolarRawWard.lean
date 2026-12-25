import AdS4CFT3.HydroElectricRNFiniteKPolarFullWard
/-!
# Raw versus chemical-potential-normalized longitudinal Ward rows

EJL's literal component equations (3.17),(3.24) use μ and
ν=a/μ, while the printed asymptotic rows (4.9),(4.10) have
the form obtained after rescaling the gauge source and its
normal coefficient by μ. We exhibit these two exactly
equivalent conventions, rather than silently treating
their numerical coefficients as identical for arbitrary μ.

The two metric Ward rows do not change. In particular,
the energy and density master traces can be kept in the
raw component convention while the remaining normal
coefficients are reconstructed consistently.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

structure RawUVWard (a μ q w:ℂ) (M:MetricSources) (A:ElectricSources)
    (P:NormalCoefficients):Prop where
  electric:q*P.a_x+w*P.a_t=μ*(q*M.tx+w/2*(M.xx+M.yy-M.tt))
  momentum:q*P.yy+q*P.tt-w*P.tx=(1+a)/2*q*M.tt-4*(a/μ)/3*(q*A.atSource+w*A.axSource)
  energy:q*P.tx+w*P.xx+w*P.yy= -(1+a)/2*(2*q*M.tx+w*M.xx+w*M.yy)
  trace:P.tt+P.xx+P.yy=0

def normalizedElectric (μ:ℂ) (A:ElectricSources):ElectricSources:=
  ⟨A.atSource/μ,A.axSource/μ⟩
def normalizedNormal (μ:ℂ) (P:NormalCoefficients):NormalCoefficients:=
  {P with a_t:=P.a_t/μ,a_x:=P.a_x/μ}

theorem raw_normalized_ward_iff {a μ q w:ℂ} (μ0:μ≠0)
    (M:MetricSources) (A:ElectricSources) (P:NormalCoefficients):
    RawUVWard a μ q w M A P ↔ UVWard a q w M (normalizedElectric μ A) (normalizedNormal μ P):=by
  constructor
  · intro H
    refine ⟨?_,?_,H.energy,H.trace⟩
    · dsimp [normalizedNormal]
      field_simp [μ0]
      linear_combination 2*H.electric
    · dsimp [normalizedNormal,normalizedElectric]
      rw [H.momentum]
      ring
  · intro H
    refine ⟨?_,?_,H.energy,H.trace⟩
    · have e:=H.electric
      dsimp [normalizedNormal] at e
      field_simp [μ0] at e
      linear_combination e/2
    · have e:=H.momentum
      dsimp [normalizedNormal,normalizedElectric] at e
      rw [e]
      ring

def rawSpatialCurrent (μ q w:ℂ) (M:MetricSources) (J:ℂ):ℂ:=
  μ*(M.tx+w/(2*q)*(M.xx+M.yy-M.tt))-w/q*J
def rawTransversePressure (a μ q w:ℂ) (M:MetricSources) (A:ElectricSources) (E:ℂ):ℂ:=
  (1+a)/2*M.tt-4*(a/μ)/(3*q)*(q*A.atSource+w*A.axSource)-E+
    w/q*wardMomentumFlux a q w M E

def rawWardReadout (a μ q w:ℂ) (M:MetricSources) (A:ElectricSources) (E J:ℂ):NormalCoefficients:=
  ⟨E,wardMomentumFlux a q w M E,-E-rawTransversePressure a μ q w M A E,
    rawTransversePressure a μ q w M A E,J,rawSpatialCurrent μ q w M J⟩

theorem raw_ward_readout_spec {a μ q w:ℂ} (μ0:μ≠0) (q0:q≠0)
    (M:MetricSources) (A:ElectricSources) (E J:ℂ):
    RawUVWard a μ q w M A (rawWardReadout a μ q w M A E J):=by
  constructor <;>simp only [rawWardReadout,rawSpatialCurrent,rawTransversePressure,wardMomentumFlux]
  all_goals field_simp [μ0,q0] <;>ring

theorem raw_ward_readout_unique {a μ q w:ℂ} (μ0:μ≠0) (q0:q≠0)
    (M:MetricSources) (A:ElectricSources) (P:NormalCoefficients) (H:RawUVWard a μ q w M A P):
    P=rawWardReadout a μ q w M A P.tt P.a_t:=by
  have X:P.a_x=rawSpatialCurrent μ q w M P.a_t:=by
    unfold rawSpatialCurrent
    apply (mul_left_cancel₀ q0)
    field_simp [q0]
    linear_combination (norm:=ring) 2*H.electric
  have T:P.tx=wardMomentumFlux a q w M P.tt:=by
    unfold wardMomentumFlux
    apply (mul_left_cancel₀ q0)
    field_simp [q0]
    linear_combination (norm:=ring) 2*H.energy-2*w*H.trace
  have Y:P.yy=rawTransversePressure a μ q w M A P.tt:=by
    unfold rawTransversePressure
    rw [←T]
    apply (mul_left_cancel₀ q0)
    field_simp [q0,μ0]
    linear_combination (norm:=skip) 6*μ*H.momentum
    field_simp [μ0] <;> ring
  have XX:P.xx= -P.tt-rawTransversePressure a μ q w M A P.tt:=by
    rw [←Y]
    linear_combination H.trace
  cases P
  simp_all [rawWardReadout]

/-- The raw and printed readouts differ only in local source
contacts when fed identical numerical, unscaled gauge inputs.
Their nonlocal master energy/density coefficients are the same. -/
theorem raw_printed_contact (a μ q w:ℂ) (M:MetricSources) (A:ElectricSources) (E J:ℂ):
    let P:=rawWardReadout a μ q w M A E J
    let R:=wardReadout a q w M A E J
    P.tt=R.tt ∧ P.a_t=R.a_t ∧ P.tx=R.tx ∧
    P.a_x-R.a_x=(μ-1)*(M.tx+w/(2*q)*(M.xx+M.yy-M.tt)) ∧
    P.yy-R.yy=4*(a-a/μ)/(3*q)*(q*A.atSource+w*A.axSource) ∧
    P.xx-R.xx= -(P.yy-R.yy):=by
  dsimp [rawWardReadout,wardReadout,rawSpatialCurrent,wardSpatialCurrent,rawTransversePressure,wardTransversePressure]
  exact ⟨rfl,rfl,rfl,by ring,by ring,by ring⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
