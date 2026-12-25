import AdS4CFT3.ThermalHairHomogeneousCompactRawBFProfileConstruction
import AdS4CFT3.ThermalHairHomogeneousLegacyBFEnergyDecomposition

/-! # Physical mass subtraction from the original dimensionless compact BF data

For u=(R/r)² and Y=−A log u/2+C, the physical X=S Y
and α=S A with S=R√R. If the genuine finite
dimensionless mass-subtracted expression is
 m/(γ S²)+3Y²/4+(A²/4)log u = M_raw,
then the actual physical M_sub is
 S² M_raw−(S² A²/2)log(R/μ).
The moving radius and logarithmic subtraction terms
are therefore exact ordinary profile operations. This
constructs the physical finite mass-subtracted UV path
from the dimensionless compact expression rather than
requiring an independent physical energy subtraction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

def compactRawBFValue (A:ℝ→ℝ) (C:ℝ→C(PhysicalCompactInterval,ℂ)) (s u:ℝ):ℂ:=
  -(A s:ℂ)*(Real.log u:ℂ)/2+C s (clampedPhysicalCompactCoordinate u)

def compactRawBFMassSubtraction (γ:ℝ) (R A:ℝ→ℝ) (m:ℝ→ℝ→ℝ)
    (C:ℝ→C(PhysicalCompactInterval,ℂ)) (s u:ℝ):ℂ:=
  (m s u:ℂ)/((γ:ℂ)*(backgroundBFWeight (R s):ℂ)^2)+
    (3/4:ℂ)*(compactRawBFValue A C s u)^2+(A s:ℂ)^2*(Real.log u:ℂ)/4

structure OriginalCompactRawMassBFExpansion (t γ:ℝ) (R A:ℝ→ℝ) (m φ:ℝ→ℝ→ℝ)
    (B:OriginalCompactRawBFExpansion t φ A) where
  threshold : ℝ
  positive : 0<threshold
  below_one : threshold≤1
  remainder : PhysicalMovingProfilePath t
  represents : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) threshold,
    compactRawBFMassSubtraction γ R A m B.remainder.path s u=
      remainder.path s (clampedPhysicalCompactCoordinate u)

theorem physical_BF_massSubtraction_from_raw
    {R μ r γ A M:ℝ} {Y Mraw:ℂ} (Rp:0<R) (mp:0<μ) (rp:0<r) (gp:0<γ)
    (H:(M:ℂ)/((γ:ℂ)*(backgroundBFWeight R:ℂ)^2)+(3/4:ℂ)*Y^2+
      (A:ℂ)^2*(Real.log (physicalArealCompactCoordinate R r):ℂ)/4=Mraw):
    (M:ℂ)/(γ:ℂ)+(3/4:ℂ)*((backgroundBFWeight R:ℂ)*Y)^2-
      (backgroundBFWeight R*A:ℝ)^2*dynBFLog μ r/2=
      (backgroundBFWeight R:ℂ)^2*Mraw-
        ((backgroundBFWeight R)^2*A^2*Real.log (R/μ)/2:ℝ):=by
  rw [←H]
  unfold dynBFLog
  rw [physical_compact_BF_log_split Rp mp rp]
  have sp:0<backgroundBFWeight R:=mul_pos Rp (Real.sqrt_pos.2 Rp)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr gp.ne',Complex.ofReal_ne_zero.mpr sp.ne'] <;> ring

theorem OriginalCompactRawMassBFExpansion.actual_physical_mass_subtracted_profile
    {γ t μ:ℝ} {R A:ℝ→ℝ} {m φ:ℝ→ℝ→ℝ}
    (B:OriginalCompactRawBFExpansion t φ A) (M:OriginalCompactRawMassBFExpansion t γ R A m φ B)
    {δR δA:ℝ} (DR:HasDerivAt R δR t) (DA:HasDerivAt A δA t) (Rp:0<R t) (mp:0<μ) (gp:0<γ):
    ∃P:MovingUVProfile t R
      (legacyBFMassLogSubtracted μ γ (legacyCompactChart R m)
        (legacyCompactChart R φ) (compactPhysicalBFSource R A)),
      ∀ᶠ s in 𝓝 t,P.data.terminal s=
        (backgroundBFWeight (R s):ℂ)^2*M.remainder.terminal s-
          ((backgroundBFWeight (R s))^2*(A s)^2*Real.log (R s/μ)/2:ℝ):=by
  let S:=fun s=>backgroundBFWeight (R s)
  have SD:HasDerivAt S ((3/2)*Real.sqrt (R t)*δR) t:=(backgroundBFWeight_radial_jet Rp).comp t DR
  have LD:HasDerivAt (Real.log ∘ (fun s=>R s/μ)) ((R t/μ)⁻¹*(δR/μ)) t:=
    (Real.hasDerivAt_log (div_pos Rp mp).ne').comp t (DR.div_const μ)
  let c:=fun s=>S s^2*A s^2*Real.log (R s/μ)/2
  have CD:DifferentiableAt ℝ c t:=
    (((SD.fun_pow 2).fun_mul (DA.fun_pow 2)).fun_mul LD).div_const 2 |>.differentiableAt
  let P:=(M.remainder.scalar (fun s=>S s^2) (SD.fun_pow 2)).sub (PhysicalMovingProfilePath.constReal c CD.hasDerivAt)
  let ε:=min B.threshold M.threshold
  have ep:0<ε:=lt_min B.positive M.positive
  have e1:ε≤1:=(min_le_left _ _).trans B.below_one
  have H:∀ᶠ s in 𝓝 t,∀r>R s,physicalArealCompactCoordinate (R s) r∈Ioo (0:ℝ) ε→
      legacyBFMassLogSubtracted μ γ (legacyCompactChart R m) (legacyCompactChart R φ)
        (compactPhysicalBFSource R A) s r=P.path s (movingPhysicalCompactCoordinate R s r):=by
    filter_upwards [DR.continuousAt.eventually (Ioi_mem_nhds Rp),B.scalarExpansion,M.represents] with s rs BS MS
    intro r hr U
    let u:=physicalArealCompactCoordinate (R s) r
    let x:=clampedPhysicalCompactCoordinate u
    have UB:u∈Ioo (0:ℝ) B.threshold:=⟨U.1,U.2.trans_le (min_le_left _ _)⟩
    have UM:u∈Ioo (0:ℝ) M.threshold:=⟨U.1,U.2.trans_le (min_le_right _ _)⟩
    have rr:=rs.trans hr
    have X:legacyOriginalBFValue (legacyCompactChart R φ) s r=(S s:ℂ)*compactRawBFValue A B.remainder.path s u:=by
      have K0:legacyOriginalBFValue (legacyCompactChart R φ) s r=(backgroundBFWeight r:ℂ)*(φ s u:ℂ):=by
        unfold legacyOriginalBFValue backgroundBFWeight dynBFWeight legacyCompactChart legacyCompactArealPull
        push_cast <;> rfl
      rw [K0]
      rw [BS u UB,←mul_assoc,←Complex.ofReal_mul,compactBFWeight_pullback rs rr]
      rfl
    unfold legacyBFMassLogSubtracted
    rw [X]
    have E:=physical_BF_massSubtraction_from_raw rs mp rr gp (MS u UM)
    change _=P.path s x
    change _=(S s^2:ℝ) • M.remainder.path s x-c s • (1:ℂ)
    rw [show (compactPhysicalBFSource R A s:ℂ)=((S s*A s:ℝ):ℂ) from rfl]
    change _=_ at E
    simp only [Complex.real_smul,mul_one]
    unfold c S
    rw [Complex.ofReal_pow]
    exact E
  refine ⟨⟨ε,ep,e1,P,H⟩,?_⟩
  exact Eventually.of_forall fun s=>by
    change (S s^2:ℝ) • M.remainder.terminal s-c s • (1:ℂ)=_
    unfold c
    simp only [Complex.real_smul,mul_one,Complex.ofReal_pow]
    rfl

#print axioms physical_BF_massSubtraction_from_raw
#print axioms OriginalCompactRawMassBFExpansion.actual_physical_mass_subtracted_profile
end AdS4CFT3.Scalar.Thermal.Homogeneous
