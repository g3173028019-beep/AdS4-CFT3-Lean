import AdS4CFT3.ThermalHairPassiveResolvent

/-!
# Passive disks and a nonperturbative bound on finite-hair susceptibility

Write χ=α/j for the mixed boundary drive j=κα−β. For any driven
ingoing solution with z=s+iω, s>0, the actual susceptibility obeys
Re(zχ) ≥ s(κ−κ*) |χ|². When κ>κ*, this is an explicit closed disk,
and gives a uniform resolvent estimate in every Stolz cone. These
are bounds on the response wherever it is defined: analytic-family
existence and a unitary boundary theory are not presupposed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ κ s ω a b : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}

def qDrivenResponseNorm (κ : ℝ) (x y : QBFTrace) :=
  (qMixedSusceptReal κ x y)^2+(qMixedSusceptImag κ x y)^2

lemma qDriven_modulus {κ : ℝ} {x y : QBFTrace} (J : qMixedDriveSquare κ x y≠0) :
    qDrivenResponseNorm κ x y=qBFSourceSquare x y/qMixedDriveSquare κ x y := by
  unfold qDrivenResponseNorm qMixedSusceptReal qMixedSusceptImag
  field_simp [J]
  unfold qMixedDriveSquare qBFSourceSquare; ring

lemma qDriven_power_transfer (κ s ω : ℝ) (x y : QBFTrace) :
    s*qMixedSusceptReal κ x y-ω*qMixedSusceptImag κ x y=qResolvedDrivePower κ s ω x y/qMixedDriveSquare κ x y := by
  rw [qMixedSusceptImag_pair]
  unfold qMixedSusceptReal qResolvedDrivePower; ring

theorem qDriven_positive_real (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (Q : QArealWavePair R s ω D F U u v) (I : QArealIngoingPair R s ω D F u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) (B : 0<qMixedDriveSquare κ x y) :
    s*(κ-z.response/z.source)*qDrivenResponseNorm κ x y≤s*qMixedSusceptReal κ x y-ω*qMixedSusceptImag κ x y := by
  rw [qDriven_modulus B.ne',qDriven_power_transfer,←mul_div_assoc]
  exact (div_le_div_iff_of_pos_right B).mpr (qResolved_sharp_passivity N A S Q I X Y).1

theorem qDriven_positive_real_strict (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (Q : QArealWavePair R s ω D F U u v) (I : QArealIngoingPair R s ω D F u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) (B : 0<qMixedDriveSquare κ x y)
    (live : ∃ r,R<r ∧ (u r≠0 ∨ v r≠0)) :
    s*(κ-z.response/z.source)*qDrivenResponseNorm κ x y<s*qMixedSusceptReal κ x y-ω*qMixedSusceptImag κ x y := by
  apply lt_of_le_of_ne (qDriven_positive_real N A S Q I X Y B)
  intro eq
  rw [qDriven_modulus B.ne',qDriven_power_transfer,←mul_div_assoc] at eq
  have e:= (div_left_inj' B.ne').mp eq
  obtain ⟨r,p,n⟩:=live
  have Z:=(qResolved_sharp_passivity N A S Q I X Y).2 e.symm r p
  rcases n with n|n
  · exact n Z.1
  · exact n Z.2

lemma qPassive_disk_algebra {G s ω x y : ℝ} (A : 0<G) (S : 0<s) (B : s*G*(x^2+y^2)≤s*x-ω*y) :
    (2*s*G*x-s)^2+(2*s*G*y+ω)^2≤s^2+ω^2 ∧ (s*G)^2*(x^2+y^2)≤s^2+ω^2 := by
  have L:=mul_pos S A
  have n:=add_nonneg (sq_nonneg x) (sq_nonneg y)
  constructor
  · nlinarith only [mul_nonneg (mul_nonneg (show (0:ℝ)≤4 by norm_num) L.le) (sub_nonneg.mpr B)]
  · by_cases z:x^2+y^2=0
    · rw [z,mul_zero]; positivity
    · have pos:=lt_of_le_of_ne n (Ne.symm z)
      have v:0≤s*G*(x^2+y^2):=mul_nonneg L.le n
      have q:=pow_le_pow_left₀ v B 2
      apply le_of_mul_le_mul_right (a:=x^2+y^2) _ pos
      nlinarith only [q,sq_nonneg (ω*x+s*y)]

structure QDrivenResponseBound (G s ω κ : ℝ) (x y : QBFTrace) : Prop where
  power : s*G*qDrivenResponseNorm κ x y≤s*qMixedSusceptReal κ x y-ω*qMixedSusceptImag κ x y
  disk : (2*s*G*qMixedSusceptReal κ x y-s)^2+(2*s*G*qMixedSusceptImag κ x y+ω)^2≤s^2+ω^2
  gain : (s*G)^2*qDrivenResponseNorm κ x y≤s^2+ω^2

theorem qDriven_response_disk (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (K : z.response/z.source<κ) (S : 0<s) (Q : QArealWavePair R s ω D F U u v)
    (I : QArealIngoingPair R s ω D F u v a b) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (B : 0<qMixedDriveSquare κ x y) : QDrivenResponseBound (κ-z.response/z.source) s ω κ x y := by
  have p:=qDriven_positive_real N A S Q I X Y B
  have d:=qPassive_disk_algebra (x:=qMixedSusceptReal κ x y) (y:=qMixedSusceptImag κ x y) (sub_pos.mpr K) S p
  exact ⟨p,d.1,d.2⟩

theorem actual_ordered_dynamical_response_disk {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {s ω ah bh : ℝ} {mx my zx zy u v : ℝ→ℝ} {x y : QBFTrace},0<s →
      QOrderedLorentzMode g γ a s ω mx my zx zy u v →
      QArealIngoingPair (qTR g γ a) s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) u v ah bh →
      QBFScalarTraceAt μ u x → QBFScalarTraceAt μ v y → 0<qMixedDriveSquare (qCritical μ) x y →
      QDrivenResponseBound (a^2*qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2))) s ω (qCritical μ) x y := by
  filter_upwards [actual_thermal_jacobi_reference M Y.ne' g,fixed_boundary_above_transverse M G Y,
    fixed_boundary_transverse_gap M g γ,eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_wave_master (g:=g) (γ:=γ))] with a A K gap N master
  intro s ω ah bh mx my zx zy u v x y S Q I X V B
  rw [←gap]
  exact qDriven_response_disk N A K S (master (add_pos_of_pos_of_nonneg (sq_pos_of_pos S) (sq_nonneg ω)).ne' Q) I X V B

#print axioms actual_ordered_dynamical_response_disk
end
end AdS4CFT3.Scalar.Thermal
