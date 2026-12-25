import AdS4CFT3.ThermalHairHomogeneousCompactRawBFConversion
import AdS4CFT3.ThermalHairHomogeneousCompactBFNormalProfile

/-! # Physical BF profile data from the original dimensionless compact expansion

The nonlinear compact scalar has an actual UV expansion
with dimensionless log amplitude A and continuous finite
remainder C. Its first-order profile and weighted radial
derivative profiles give precisely the physical BF
remainder and weighted normal profiles after the exact
radius and log-scale transformation. The ordinary physical
source α(s)=R(s)√R(s)A(s) and its derivative are constructed;
they are not an independently assigned scalar source path.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

def compactPhysicalBFSource (R A:ℝ→ℝ) (s:ℝ):ℝ:=backgroundBFWeight (R s)*A s

structure OriginalCompactRawBFExpansion (t:ℝ) (φ:ℝ→ℝ→ℝ) (A:ℝ→ℝ) where
  threshold : ℝ
  positive : 0<threshold
  below_one : threshold≤1
  remainder : PhysicalMovingProfilePath t
  normal : PhysicalMovingProfilePath t
  logNormal : PhysicalMovingProfilePath t
  scalarExpansion : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) threshold,
    (φ s u:ℂ)=(compactBFWeight u:ℂ)*
      (-(A s:ℂ)*(Real.log u:ℂ)/2+remainder.path s (clampedPhysicalCompactCoordinate u))
  zeroNormal : ∀ᶠ s in 𝓝 t,normal.terminal s=0
  zeroLogNormal : ∀ᶠ s in 𝓝 t,logNormal.terminal s=0
  normalExpansion : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) threshold,∃b:ℂ,
    HasDerivAt (frozenPhysicalCompactProfile (remainder.path s)) b u∧
      normal.path s (clampedPhysicalCompactCoordinate u)=u • b∧
      logNormal.path s (clampedPhysicalCompactCoordinate u)=(u*Real.log u) • b

theorem OriginalCompactRawBFExpansion.actual_physical_BF_data
    {t μ:ℝ} {φ:ℝ→ℝ→ℝ} {A R:ℝ→ℝ} (Q:OriginalCompactRawBFExpansion t φ A)
    {δR δA:ℝ} (DR:HasDerivAt R δR t) (DA:HasDerivAt A δA t) (Rp:0<R t) (mp:0<μ):
    ∃B:MovingUVProfile t R
      (fun s r=>legacyOriginalBFValue (legacyCompactChart R φ) s r-
        (compactPhysicalBFSource R A s:ℂ)*dynBFLog μ r),
    ∃N:CompactBFValueWeightedNormalData B,
      HasDerivAt (compactPhysicalBFSource R A)
        ((3/2)*Real.sqrt (R t)*δR*A t+backgroundBFWeight (R t)*δA) t:=by
  let S:=fun s=>backgroundBFWeight (R s)
  let c:=fun s=>A s*Real.log (R s/μ)
  have SD:HasDerivAt S ((3/2)*Real.sqrt (R t)*δR) t:=
    (backgroundBFWeight_radial_jet Rp).comp t DR
  have LD:HasDerivAt (Real.log ∘ (fun s=>R s/μ)) ((R t/μ)⁻¹*(δR/μ)) t:=
    (Real.hasDerivAt_log (div_pos Rp mp).ne').comp t (DR.div_const μ)
  have CD:DifferentiableAt ℝ c t:=DA.differentiableAt.mul LD.differentiableAt
  let C0:=PhysicalMovingProfilePath.constReal c CD.hasDerivAt
  let B0:=(Q.remainder.sub C0).scalar S SD
  let N0:=Q.normal.scalar S SD
  let N1:=Q.logNormal.scalar S SD
  have H:∀ᶠ s in 𝓝 t,∀r>R s,physicalArealCompactCoordinate (R s) r∈Ioo (0:ℝ) Q.threshold→
      legacyOriginalBFValue (legacyCompactChart R φ) s r-
        (compactPhysicalBFSource R A s:ℂ)*dynBFLog μ r=
          B0.path s (movingPhysicalCompactCoordinate R s r):=by
    filter_upwards [DR.continuousAt.eventually (Ioi_mem_nhds Rp),Q.scalarExpansion] with s rs E
    intro r hr U
    let u:=physicalArealCompactCoordinate (R s) r
    let x:=clampedPhysicalCompactCoordinate u
    have rr:=rs.trans hr
    have L:=actual_compact_BF_value_decomposition (A:=A s) (C:=Q.remainder.path s x) rs mp rr
    have K0:legacyOriginalBFValue (legacyCompactChart R φ) s r=(backgroundBFWeight r:ℂ)*(φ s u:ℂ):=by
      unfold legacyOriginalBFValue backgroundBFWeight dynBFWeight legacyCompactChart legacyCompactArealPull
      push_cast <;> rfl
    rw [K0]
    change (backgroundBFWeight r:ℂ)*(φ s u:ℂ)-
      (S s*A s:ℝ)*dynBFLog μ r=
        S s • (Q.remainder.path s x-c s • (1:ℂ))
    rw [E u U,←mul_assoc,L]
    simp only [Complex.real_smul]
    unfold c
    push_cast
    ring
  let B:MovingUVProfile t R _:=⟨Q.threshold,Q.positive,Q.below_one,B0,H⟩
  refine ⟨B,⟨N0,N1,?_,?_,?_⟩,actual_compact_BF_source_derivative DR DA Rp⟩
  · filter_upwards [Q.zeroNormal] with s E
    change S s • Q.normal.terminal s=0
    rw [E,smul_zero]
  · filter_upwards [Q.zeroLogNormal] with s E
    change S s • Q.logNormal.terminal s=0
    rw [E,smul_zero]
  · filter_upwards [Q.normalExpansion] with s H u U
    obtain ⟨b,D,D0,D1⟩:=H u U
    refine ⟨S s • b,?_,?_,?_⟩
    · have Cc:HasDerivAt (fun _ :ℝ=>c s • (1:ℂ)) 0 u:=hasDerivAt_const u _
      have J:=((D.fun_sub Cc).const_smul (S s))
      change HasDerivAt (S s • (fun x=>frozenPhysicalCompactProfile (Q.remainder.path s) x-c s • (1:ℂ))) (S s • b) u
      exact J.congr_deriv (by rw [sub_zero])
    · change S s • Q.normal.path s (clampedPhysicalCompactCoordinate u)=u • (S s • b)
      rw [D0,smul_comm]
    · change S s • Q.logNormal.path s (clampedPhysicalCompactCoordinate u)=(u*Real.log u) • (S s • b)
      rw [D1,smul_comm]

#print axioms OriginalCompactRawBFExpansion.actual_physical_BF_data
end AdS4CFT3.Scalar.Thermal.Homogeneous
