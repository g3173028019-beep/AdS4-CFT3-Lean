import AdS4CFT3.ThermalHairPolarScalarVariation
import AdS4CFT3.ThermalHairShearWarpedConnection

/-!
# Gauge-invariant longitudinal momentum constraints in (t,r)

After the nonexceptional angular equation imposes tr A=0, write
A_tt=DS H, A_rr=D H/S and A_tr=D J. Direct summation of the two
Lorentzian Christoffel slots reproduces
  (DS J)' = D z (H+2C),
  (DS H)' = D[zJ+2S C′+4γS φ′u].
These are constraints on the metric amplitudes, not independently
propagating scalar waves. The actual hairy scalar enters the radial
constraint even where all odd-sector sources vanish.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry Set Filter
open scoped Topology

def orbitGamma (d s dp sp : ℝ) (up lo1 lo2 : I) : ℝ :=
  let t:=(dp*s+d*sp)/(2*d*s); let b:=(dp*s-d*sp)/(2*d*s)
  if up=0 then (if lo1=lo2 then 0 else t)
  else if lo1=0 ∧ lo2=0 then s^2*t else if lo1=1 ∧ lo2=1 then b else 0

def mixedOrbit (s : ℝ) (H J : ℂ) : I→I→ℂ := ![![-H,-J/(s:ℂ)],![(s:ℂ)*J,H]]

def coordinateDiv (d s dp sp : ℝ) (z H J Hp Jp : ℂ) (a : I) :=
  z*mixedOrbit s H J 0 a+(if a=0 then (sp:ℂ)*J+(s:ℂ)*Jp else Hp)+
    ∑ b:I,∑ c:I,((orbitGamma d s dp sp b b c:ℂ)*mixedOrbit s H J c a-
      (orbitGamma d s dp sp c b a:ℂ)*mixedOrbit s H J b c)

def densitySlope (d s dp sp : ℝ) (H Hp : ℂ) :=
  ((dp:ℂ)*(s:ℂ)+(d:ℂ)*(sp:ℂ))*H+(d:ℂ)*(s:ℂ)*Hp

theorem signed_divergence {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp : ℝ)
    (z H J Hp Jp : ℂ) :
    coordinateDiv d s dp sp z H J Hp Jp 0= -z*H+densitySlope d s dp sp J Jp/(d:ℂ) ∧
    coordinateDiv d s dp sp z H J Hp Jp 1=
       (densitySlope d s dp sp H Hp/(d:ℂ)-z*J)/(s:ℂ) := by
  constructor <;> simp [coordinateDiv,mixedOrbit,orbitGamma,Fin.sum_univ_two,densitySlope] <;>
    push_cast <;> field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn] <;> ring

theorem amplitudes_trace_free {d s : ℝ} (dn : d≠0) (sn : s≠0) (H J : ℂ) :
    polarTrace d s ((d:ℂ)*(s:ℂ)*H) ((d:ℂ)/(s:ℂ)*H) J=2*J := by
  unfold polarTrace; field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn]; ring

theorem tracefree_metric_parameterization {d s : ℝ} (dn : d≠0) (sn : s≠0) (Att Atr Arr : ℂ)
    (t : -(Att/((d:ℂ)*(s:ℂ)))+(s:ℂ)/(d:ℂ)*Arr=0) :
    let H:=(s:ℂ)/(d:ℂ)*Arr; let J:=Atr/(d:ℂ)
    Att=(d:ℂ)*(s:ℂ)*H ∧ Atr=(d:ℂ)*J ∧ Arr=(d:ℂ)/(s:ℂ)*H := by
  dsimp only
  have d0:=Complex.ofReal_ne_zero.mpr dn; have s0:=Complex.ofReal_ne_zero.mpr sn
  have eq:Att=(s:ℂ)^2*Arr:=by
    field_simp [d0,s0] at t
    linear_combination -t
  rw [eq]; refine ⟨?_,?_,?_⟩ <;> field_simp [d0,s0] <;> ring

/-- Both projected mixed Einstein equations, fiber gradient divided out.
Their equivalence uses D,S≠0 in the open exterior and no assumption on z. -/
theorem longitudinal_constraint_iff {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp coupling p : ℝ)
    (z H J C0 u Hp Jp Cp : ℂ) :
    (coordinateDiv d s dp sp z H J Hp Jp 0=2*z*C0 ∧
     coordinateDiv d s dp sp z H J Hp Jp 1=2*Cp+4*(coupling:ℂ)*(p:ℂ)*u) ↔
    (densitySlope d s dp sp J Jp=(d:ℂ)*z*(H+2*C0) ∧
     densitySlope d s dp sp H Hp=(d:ℂ)*(z*J+2*(s:ℂ)*Cp+4*(coupling:ℂ)*(s:ℂ)*(p:ℂ)*u)) := by
  rw [(signed_divergence dn sn dp sp z H J Hp Jp).1,(signed_divergence dn sn dp sp z H J Hp Jp).2]
  have d0:=Complex.ofReal_ne_zero.mpr dn; have s0:=Complex.ofReal_ne_zero.mpr sn
  constructor
  · rintro ⟨a,b⟩
    field_simp [d0,s0] at a b
    exact ⟨by linear_combination a,by linear_combination b⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    constructor <;> field_simp [d0,s0] <;> ring

def densityAmplitude (D S : ℝ→ℝ) (H : ℝ→ℂ) (r : ℝ) := (D r:ℂ)*(S r:ℂ)*H r

structure MomentumConstraints (R coupling : ℝ) (D S P : ℝ→ℝ) (z : ℂ) (H J C0 u : ℝ→ℂ) : Prop where
  time : ∀ r,R<r → HasDerivAt (densityAmplitude D S J) ((D r:ℂ)*z*(H r+2*C0 r)) r
  radial : ∀ r,R<r → HasDerivAt (densityAmplitude D S H)
    ((D r:ℂ)*(z*J r+2*(S r:ℂ)*deriv C0 r+4*(coupling:ℂ)*(S r:ℂ)*(P r:ℂ)*u r)) r

lemma density_amplitude_jet {D S : ℝ→ℝ} {H : ℝ→ℂ} {r dp sp : ℝ} {hp : ℂ}
    (d : HasDerivAt D dp r) (s : HasDerivAt S sp r) (h : HasDerivAt H hp r) :
    HasDerivAt (densityAmplitude D S H) (densitySlope (D r) (S r) dp sp (H r) hp) r := by
  have a:HasDerivAt (fun t : ℝ=>(D t:ℂ)) (dp:ℂ) r:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r d
  have b:HasDerivAt (fun t : ℝ=>(S t:ℂ)) (sp:ℂ) r:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r s
  exact ((a.fun_mul b).fun_mul h).congr_deriv (by simp [densitySlope] <;> ring)

#print axioms longitudinal_constraint_iff
end AdS4CFT3.Scalar.Thermal.Polar
