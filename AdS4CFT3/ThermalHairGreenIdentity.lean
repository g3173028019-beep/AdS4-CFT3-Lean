import AdS4CFT3.ThermalHairSymplecticFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regulator-independent Green identity for radial BF modes

We keep the physical divergence-form momentum. The local identity is
valid for unequal real spectral parameters as well as arbitrary forcing;
it uses one derivative of the momentum and no division by the blackening
factor. This matters because that factor vanishes at a horizon.

The integrated statements are exhaustion statements, *not* claims of
absolute convergence or of self-adjointness of a Lorentzian ingoing
problem. Vanishing flux from a regular horizon is proved separately.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qBFRadialMomentum (D F v : ℝ → ℝ) (r : ℝ) : ℝ :=
  D r*r^2*F r*deriv v r

/-- This is the radial equation (D r² F v′)′=h, imposed only on the open
exterior. Neither horizon regularity nor a UV boundary condition is built in. -/
structure QBFLoadedMode (R : ℝ) (D F h v : ℝ → ℝ) : Prop where
  scalar : ∀ r, R<r → DifferentiableAt ℝ v r
  equation : ∀ r, R<r → HasDerivAt (qBFRadialMomentum D F v) (h r) r

/-- The real Liouville operator −(p v′)′+U v=λW v. When used for probe
KG on a static metric, p=D r² F and the frequency weight is r²/(D F). -/
def qBFModeLoad (U W : ℝ → ℝ) (lam : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  (U r-lam*W r)*v r

def qBFModeOverlap (W v w : ℝ → ℝ) (r : ℝ) : ℝ := W r*v r*w r

lemma qBFPhysicalPairFlux_momenta (D F v w : ℝ → ℝ) (r : ℝ) :
    qBFPhysicalPairFlux D F v w r =
      v r*qBFRadialMomentum D F w r - w r*qBFRadialMomentum D F v r := by
  unfold qBFPhysicalPairFlux qBFRadialMomentum
  ring

/-- Local Green identity for genuine physical radial derivatives, with
arbitrary forcing in either slot. -/
theorem bf_loaded_green_jet {R r : ℝ} {D F v w h k : ℝ → ℝ} (P : R<r)
    (A : QBFLoadedMode R D F h v) (B : QBFLoadedMode R D F k w) :
    HasDerivAt (qBFPhysicalPairFlux D F v w) (v r*k r-w r*h r) r := by
  have C := (((A.scalar r P).hasDerivAt.fun_mul (B.equation r P)).fun_sub
    ((B.scalar r P).hasDerivAt.fun_mul (A.equation r P)))
  rw [show qBFPhysicalPairFlux D F v w=(fun t =>
    v t*qBFRadialMomentum D F w t-w t*qBFRadialMomentum D F v t) from
      funext (qBFPhysicalPairFlux_momenta D F v w)]
  apply C.congr_deriv
  unfold qBFRadialMomentum
  ring

theorem bf_spectral_green_jet {R r lam theta : ℝ} {D F U W v w : ℝ → ℝ} (P : R<r)
    (A : QBFLoadedMode R D F (qBFModeLoad U W lam v) v)
    (B : QBFLoadedMode R D F (qBFModeLoad U W theta w) w) :
    HasDerivAt (qBFPhysicalPairFlux D F v w)
      ((lam-theta)*qBFModeOverlap W v w r) r := by
  apply (bf_loaded_green_jet P A B).congr_deriv
  unfold qBFModeLoad qBFModeOverlap
  ring

lemma QBFLoadedMode.continuousOn {R : ℝ} {D F h v : ℝ → ℝ}
    (A : QBFLoadedMode R D F h v) : ContinuousOn v (Ioi R) :=
  fun r H => (A.scalar r H).continuousAt.continuousWithinAt

/-- Exact signed integral on any physical slab of the open exterior. -/
theorem bf_spectral_green_slab {R a b lam theta : ℝ} {D F U W v w : ℝ → ℝ}
    (Ha : R<a) (Hab : a≤b) (CW : ContinuousOn W (Ioi R))
    (A : QBFLoadedMode R D F (qBFModeLoad U W lam v) v)
    (B : QBFLoadedMode R D F (qBFModeLoad U W theta w) w) :
    (lam-theta)*(∫ r in a..b, qBFModeOverlap W v w r) =
      qBFPhysicalPairFlux D F v w b-qBFPhysicalPairFlux D F v w a := by
  have S : [[a,b]] ⊆ Ioi R := by
    rw [uIcc_of_le Hab]; exact fun _ h => Ha.trans_le h.1
  have C : ContinuousOn (qBFModeOverlap W v w) (Ioi R) :=
    (CW.mul A.continuousOn).mul B.continuousOn
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r H; exact bf_spectral_green_jet (S H) A B
  · exact ((continuousOn_const.mul C).mono S).intervalIntegrable

/-- A regular static horizon kills the scalar Wronskian even if the
endpoint values of the two variations differ. The hypothesis is given
in one-sided physical quantities; no differentiability across R is used. -/
theorem bf_pair_flux_regular_horizon {R d x y dx dy : ℝ} {D F v w : ℝ → ℝ}
    (HD : Tendsto D (𝓝[>] R) (𝓝 d)) (HF : Tendsto F (𝓝[>] R) (𝓝 0))
    (X : Tendsto v (𝓝[>] R) (𝓝 x)) (Y : Tendsto w (𝓝[>] R) (𝓝 y))
    (DX : Tendsto (deriv v) (𝓝[>] R) (𝓝 dx))
    (DY : Tendsto (deriv w) (𝓝[>] R) (𝓝 dy)) :
    Tendsto (qBFPhysicalPairFlux D F v w) (𝓝[>] R) (𝓝 0) := by
  have RI : Tendsto id (𝓝[>] R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun r => D r*r^2*F r*(v r*deriv w r-w r*deriv v r)) _ _
  simpa only [id_eq,mul_zero,zero_mul] using
    (((HD.mul (RI.pow 2)).mul HF).mul ((X.mul DY).sub (Y.mul DX)))

/-- The difference of the UV and horizon Wronskians determines the limit
of the regulated radial overlap. A separate integrability hypothesis at
either singular endpoint is not used. -/
theorem bf_spectral_green_endpoints {ι : Type*} {l : Filter ι}
    {R μ dInf jH lam theta : ℝ} {D F U W v w : ℝ → ℝ} {t z : QBFTrace}
    (M : 0<μ) (CW : ContinuousOn W (Ioi R))
    (A : QBFLoadedMode R D F (qBFModeLoad U W lam v) v)
    (B : QBFLoadedMode R D F (qBFModeLoad U W theta w) w)
    (DH : Tendsto D atTop (𝓝 dInf)) (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (V : QBFScalarTraceAt μ v t) (Z : QBFScalarTraceAt μ w z)
    (J : Tendsto (qBFPhysicalPairFlux D F v w) (𝓝[>] R) (𝓝 jH))
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) :
    Tendsto (fun i => (lam-theta)*(∫ r in lo i..hi i, qBFModeOverlap W v w r)) l
      (𝓝 (dInf*t.pair z-jH)) := by
  have K := ((bf_physical_pair_flux_limit M DH FH V Z).comp H).sub (J.comp L)
  apply K.congr'
  have P : ∀ᶠ i in l, R<lo i := L.eventually self_mem_nhdsWithin
  have E : ∀ᶠ i in l, lo i<R+1 := (tendsto_nhdsWithin_iff.mp L).1.eventually
    (Iio_mem_nhds (by linarith : R<R+1))
  filter_upwards [P,E,H.eventually (eventually_ge_atTop (R+1))] with i p e q
  exact (bf_spectral_green_slab p (e.le.trans q) CW A B).symm

/-- Same-frequency modes have exactly constant radial Wronskian, without
any assumption on the sign or integrability of the frequency weight. -/
theorem bf_equal_spectral_current {R lam : ℝ} {D F U W v w : ℝ → ℝ}
    (A : QBFLoadedMode R D F (qBFModeLoad U W lam v) v)
    (B : QBFLoadedMode R D F (qBFModeLoad U W lam w) w) :
    ∃ J : ℝ, ∀ r, R<r → qBFPhysicalPairFlux D F v w r=J := by
  have E : ∀ r, R<r → HasDerivAt (qBFPhysicalPairFlux D F v w) 0 r := by
    intro r P; simpa using bf_spectral_green_jet P A B
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r P => (E r P).differentiableAt.differentiableWithinAt) (fun r P => (E r P).deriv)

/-- At a fixed frequency the horizon reading is the boundary response
pairing. In particular, horizon-regular solutions of nonzero source
have a common physical Robin ratio; it is not an independently chosen
parameter of each solution. -/
theorem bf_equal_spectral_horizon_boundary {R μ jH dInf lam : ℝ}
    {D F U W v w : ℝ → ℝ} {t z : QBFTrace} (M : 0<μ)
    (A : QBFLoadedMode R D F (qBFModeLoad U W lam v) v)
    (B : QBFLoadedMode R D F (qBFModeLoad U W lam w) w)
    (DH : Tendsto D atTop (𝓝 dInf)) (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (V : QBFScalarTraceAt μ v t) (Z : QBFScalarTraceAt μ w z)
    (J : Tendsto (qBFPhysicalPairFlux D F v w) (𝓝[>] R) (𝓝 jH)) :
    dInf*t.pair z = jH := by
  obtain ⟨c,h⟩ := bf_equal_spectral_current A B
  have H := bf_physical_pair_flux_limit M DH FH V Z
  have F1 : Tendsto (qBFPhysicalPairFlux D F v w) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with r p using (h r p).symm
  have F2 : Tendsto (qBFPhysicalPairFlux D F v w) (𝓝[>] R) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r p using (h r p).symm
  exact (tendsto_nhds_unique H F1).trans (tendsto_nhds_unique F2 J)

/-- Orthogonality for distinct real spectral parameters in one common
vanishing-flux boundary condition and with zero horizon flux. "Orthogonal"
here means the physical cutoff overlap tends to zero, not Hilbert-space
spectral completeness. -/
theorem bf_equal_robin_orthogonality {ι : Type*} {l : Filter ι}
    {R μ dInf lam theta κ : ℝ} {D F U W v w : ℝ → ℝ} {t z : QBFTrace}
    (M : 0<μ) (T : lam≠theta) (CW : ContinuousOn W (Ioi R))
    (A : QBFLoadedMode R D F (qBFModeLoad U W lam v) v)
    (B : QBFLoadedMode R D F (qBFModeLoad U W theta w) w)
    (DH : Tendsto D atTop (𝓝 dInf)) (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (V : QBFScalarTraceAt μ v t) (Z : QBFScalarTraceAt μ w z)
    (Rt : t.response=κ*t.source) (Rz : z.response=κ*z.source)
    (J : Tendsto (qBFPhysicalPairFlux D F v w) (𝓝[>] R) (𝓝 0))
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) :
    Tendsto (fun i => ∫ r in lo i..hi i, qBFModeOverlap W v w r) l (𝓝 0) := by
  have E := (bf_spectral_green_endpoints M CW A B DH FH V Z J L H).div_const (lam-theta)
  have P : t.pair z=0 := by unfold QBFTrace.pair; rw [Rt,Rz]; ring
  have Q := sub_ne_zero.mpr T
  simpa only [P,mul_zero,sub_zero,zero_div,mul_div_cancel_left₀ _ Q] using E

#print axioms bf_spectral_green_endpoints
#print axioms bf_equal_spectral_horizon_boundary
#print axioms bf_equal_robin_orthogonality
end
end AdS4CFT3.Scalar.Thermal
