import AdS4CFT3.BulkScalarPacketEnergyFubini
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Removing the absolute-integrability hypothesis for smooth packets

For Δ>3/2 the normalized signed bare KG current behaves as
z^(2Δ−4) times a continuous function on the compact disk cap. That
power is integrable. At Δ=3/2 its leading prefactor Δ(2Δ−3)
vanishes exactly, so the bare current extends continuously rather
than giving a fictitious z⁻¹ divergence. The physical endpoint
correction at the BF root is nonetheless nonzero in general.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket
open BulkBallGravity

def spatial (U : CauchyData) (p : Point) := horizontalTerms U p+(U.direction eZ p)^2
def smoothBare (U : CauchyData) (d a b R : ℝ) (p : Point) :=
  ((capHeight a b R p.1)^2-p.2^2)*(d*(2*d-3)*(U.amp p)^2+
    2*d*p.2*U.amp p*U.direction eZ p+p.2^2*spatial U p)
def criticalBare (U : CauchyData) (a b R : ℝ) (p : Point) :=
  ((capHeight a b R p.1)^2-p.2^2)*(3*U.amp p*U.direction eZ p+p.2*spatial U p)

theorem smooth_factors (U : CauchyData) (d a b R : ℝ) :
    Continuous (smoothBare U d a b R) ∧ Continuous (criticalBare U a b R) := by
  have h : Continuous (fun p:Point=>capHeight a b R p.1) := (height_cont a b R).comp continuous_fst
  have A:=U.ampC.continuous; have v:=U.velC
  have X:=direction_cont U eX; have Y:=direction_cont U eY; have Z:=direction_cont U eZ
  unfold smoothBare criticalBare spatial horizontalTerms; constructor <;> fun_prop

theorem exact_bare_power (U : CauchyData) (d a b R : ℝ) (p : Point) (Z : 0<p.2) :
    rawDensity U d (capHeight a b R p.1) p.1 p.2=p.2^(2*d-4)*smoothBare U d a b R p := by
  have pow : p.2^(2*d-4)=(p.2^d)^2/p.2^4 := by
    rw [rpow_sub Z,show 2*d=d*2 by ring,rpow_mul Z.le,rpow_two,show p.2^(4:ℝ)=p.2^4 from rpow_natCast _ 4]
  rw [pow]; unfold rawDensity massEnergy field depthSlope smoothBare spatial
  field_simp [Z.ne']; ring

theorem critical_bare_value (U : CauchyData) (a b R : ℝ) (p : Point) (Z : 0<p.2) :
    rawDensity U (3/2) (capHeight a b R p.1) p.1 p.2=criticalBare U a b R p := by
  rw [exact_bare_power U (3/2) a b R p Z,show 2*(3/2:ℝ)-4=(-1:ℝ) by norm_num,rpow_neg_one]
  unfold smoothBare criticalBare; field_simp [Z.ne']; ring

def compactCap (a b R : ℝ) := (span a b R) ×ˢ Icc (0:ℝ) R
theorem compact_cap (a b R : ℝ) : IsCompact (compactCap a b R) :=
  (show IsCompact (span a b R) from isCompact_Icc).prod isCompact_Icc

theorem wedge_in_cap {R : ℝ} (rp : 0<R) (a b : ℝ) : openWedge a b R⊆compactCap a b R := by
  intro p h; refine ⟨inside_square rp h,h.1.le,h.2.le.trans ?_⟩
  unfold capHeight; apply sqrt_le_iff.mpr ⟨rp.le,?_⟩
  unfold baseGap; nlinarith only [sq_nonneg (p.1.1-a),sq_nonneg (p.1.2-b)]

theorem stress_factor_window (U : CauchyData) (L d a b : ℝ) {R : ℝ} (lp : 0<L) (rp : 0<R)
    (p : Point) (h : p∈openWedge a b R) :
    actualCurrent U L R d a b p.1 p.2=normalization L R*(p.2^(2*d-4)*smoothBare U d a b R p) := by
  have ins:=sqrt_pos.mp (h.1.trans h.2)
  rw [true_stress U lp rp h.1 d a b p.1 ins.le,exact_bare_power U d a b R p h.1]; rfl

theorem power_integrable_on_rectangle {s R a b : ℝ} (sp : -1<s) (rp : 0<R) :
    IntegrableOn (fun p:Point=>p.2^s) (compactCap a b R) := by
  let Q:=span a b R
  have qc : IsCompact Q := isCompact_Icc
  have qf : Integrable (Q.indicator (fun _:Plane=>(1:ℝ))) :=
    (integrableOn_const qc.measure_lt_top.ne).integrable_indicator qc.measurableSet
  have tz : IntervalIntegrable (fun z:ℝ=>z^s) volume 0 R := intervalIntegral.intervalIntegrable_rpow' sp
  have zf : Integrable ((Icc (0:ℝ) R).indicator (fun z=>z^s)) :=
    (tz.1.congr_set_ae Ioc_ae_eq_Icc.symm).integrable_indicator measurableSet_Icc
  have prod:=qf.mul_prod zf
  rw [←integrable_indicator_iff (compact_cap a b R).measurableSet]
  apply prod.congr; apply ae_of_all; rintro ⟨q,z⟩
  classical
  change Q.indicator (fun _=>(1:ℝ)) q*(Icc (0:ℝ) R).indicator (fun t=>t^s) z=
    (Q ×ˢ Icc (0:ℝ) R).indicator (fun p:Point=>p.2^s) (q,z)
  have mem : (q,z)∈Q ×ˢ Icc (0:ℝ) R ↔ q∈Q ∧ z∈Icc (0:ℝ) R := Iff.rfl
  by_cases hq : q∈Q <;> by_cases hz : z∈Icc (0:ℝ) R <;>
    simp only [Set.indicator_apply,mem,hq,hz,and_true,true_and,false_and,and_false,
      ite_true,ite_false,one_mul,zero_mul,mul_zero]

theorem above_absolute (U : CauchyData) (L d a b : ℝ) {R : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2<d) :
    IntegrableOn (fun p:Point=>actualCurrent U L R d a b p.1 p.2) (openWedge a b R) := by
  have K:=compact_cap a b R
  have I:=power_integrable_on_rectangle (a:=a) (b:=b) (by linarith only [D] : -1<2*d-4) rp
  have M : IntegrableOn (fun p:Point=>p.2^(2*d-4)*smoothBare U d a b R p) (compactCap a b R) :=
    I.mul_continuousOn (smooth_factors U d a b R).1.continuousOn K
  have S : IntegrableOn (fun p:Point=>normalization L R*(p.2^(2*d-4)*smoothBare U d a b R p)) (compactCap a b R) := M.const_mul _
  have A:=S.mono_set (wedge_in_cap rp a b)
  apply A.congr_fun _ (wedge_open a b R).measurableSet
  intro p h; exact (stress_factor_window U L d a b lp rp p h).symm

theorem threshold_absolute (U : CauchyData) (L a b : ℝ) {R : ℝ} (lp : 0<L) (rp : 0<R) :
    IntegrableOn (fun p:Point=>actualCurrent U L R (3/2) a b p.1 p.2) (openWedge a b R) := by
  have M : IntegrableOn (fun p:Point=>normalization L R*criticalBare U a b R p) (compactCap a b R) :=
    ((smooth_factors U (3/2) a b R).2.const_mul (normalization L R)).continuousOn.integrableOn_compact
    (compact_cap a b R)
  apply (M.mono_set (wedge_in_cap rp a b)).congr_fun _ (wedge_open a b R).measurableSet
  intro p h; have ins:=sqrt_pos.mp (h.1.trans h.2)
  change normalization L R*criticalBare U a b R p=actualCurrent U L R (3/2) a b p.1 p.2
  rw [true_stress U lp rp h.1 (3/2) a b p.1 ins.le,critical_bare_value U a b R p h.1]; rfl

theorem true_matter_energy (U : CauchyData) (L d a b : ℝ) {R : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2<d) :
    fullStressIntegral U L R d a b=squareEnergy U L R d a b := by
  rw [stress_equals_completed U lp rp D.le a b (above_absolute U L d a b lp rp D),no_boundary_term U D,sub_zero]

theorem true_bf_matter_energy (U : CauchyData) (L a b : ℝ) {R : ℝ} (lp : 0<L) (rp : 0<R) :
    fullStressIntegral U L R (3/2) a b+bfterm U L R a b=squareEnergy U L R (3/2) a b := by
  rw [stress_equals_completed U lp rp (le_refl _) a b (threshold_absolute U L a b lp rp),bf_boundary_term]; ring

#print axioms true_matter_energy
#print axioms true_bf_matter_energy
end AdS4CFT3.ScalarPacket
