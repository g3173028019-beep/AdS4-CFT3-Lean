import AdS4CFT3.TwistedABJMActualComplementarySelectedGap
import AdS4CFT3.TwistedABJMActualTripledSelectedMixedPositive
import AdS4CFT3.TwistedABJMActualUniversalNegativeCompetition

/-! # A concrete physical complementary mixed competitor and signed cancellation.

Here the source angles have genuinely split doublets and belong to
the exact complementary transverse-control family. The actual
all-rank canonical physical root is used, not a trial pair. The
cyclic mixed candidate is active and positive without a transverse
pressure hypothesis. Once the true selected base handle coefficient
is identified, its pressure strictly exceeds the conventional
native selected coefficient. If the total signed index follows
that smaller coefficient, another actual eigenvalue with negative
real part MUST compete at that larger extensive scale.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def actualComplementaryGapBase:Fin 4→ℝ:=
  actualComplementaryAngles actualComplementaryGapA actualComplementaryGapC

def actualComplementaryGapTarget:Fin 4→ℝ:=actualTripledMixedAngles actualComplementaryGapBase

theorem actual_complementary_gap_base_physical:actualSplitPhysicalAngles actualComplementaryGapBase:=by
  rw [actualComplementaryGapBase,actual_complementary_gap_angles]
  refine ⟨?_,(selected_physical_chemical_angle_principal actual_complementary_gap_physical.1).2⟩
  intro i
  unfold selectedPhysicalChemicalAngle
  constructor
  · positivity [(actual_complementary_gap_physical.2 i).1]
  · linarith [mul_lt_mul_of_pos_left (actual_complementary_gap_physical.2 i).2
      (show 0<2*Real.pi by positivity)]

theorem actual_complementary_gap_target_balanced:
    balanced (actualPhysicalAngleFugacity actualComplementaryGapTarget):=
  actual_angle_fugacity_balance _ (actual_tripled_mixed_angles_physical _
    actual_complementary_gap_base_physical.1 actual_complementary_gap_base_physical.2).2

def actualComplementaryGapLog {κ:ℕ}(hκ:0<κ)(m:ℕ):CoeffPoint m:=
  if hm:0<m then actualSplitSelectedLog hκ hm actualComplementaryGapBase else 0

def actualComplementaryGapBaseWeight {κ:ℕ}(hκ:0<κ)(m:ℕ):ℂ:=
  let z:=actualExpCartanLogPoint (actualComplementaryGapLog hκ m)
  handleElement κ 1 (actualPhysicalAngleFugacity actualComplementaryGapBase)
    (lowerTuple z) (upperTuple z)

theorem actual_complementary_gap_selected_paired {κ:ℕ}(hκ:0<κ)(m:ℕ):
    ∃x δ:ActualPairedRealPoint m,
      δ∈actualSplitPairedAllowed m (actualSplitLowerAngle actualComplementaryGapBase)
        (actualSplitUpperAngle actualComplementaryGapBase)∧
      actualSplitPairedCartan κ (actualSplitAngleCenter actualComplementaryGapBase) x δ=
        actualComplementaryGapLog hκ m∧
      ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity actualComplementaryGapBase)
        (actualExpCartanLogPoint (actualComplementaryGapLog hκ m)):=by
  let φ:=actualComplementaryGapBase
  have P:=actual_complementary_gap_base_physical
  by_cases hm:0<m
  · obtain ⟨x,δ,OK,Mean,L,V⟩:=actual_split_all_rank_active_bethe hκ hm φ P.1 P.2
    obtain ⟨S,M,H⟩:=actual_split_selected_log_spec hκ hm φ P
    have E:=actual_split_cartan_rows_injective φ P.1 P.2 hκ 0
      (actual_split_paired_cartan_in_strip κ φ x δ OK) S (funext fun i=>(L i).trans (M i).symm)
    refine ⟨x,δ,OK,?_,?_⟩
    · simpa only [actualComplementaryGapLog,dif_pos hm,φ] using E
    · simpa only [actualComplementaryGapLog,dif_pos hm,φ] using H
  · have E:m=0:=by omega
    subst m
    refine ⟨0,0,?_,Subsingleton.elim _ _,?_⟩
    · intro i
      exact Fin.elim0 i
    · simp [ActiveOriginalVacuum,OriginalRegularVacuum,configurationRegular,solutions,
        Function.Injective,handleElement,chiralNumerator,fullDenominator,cartanWeight,vectorWeyl]

theorem actual_complementary_gap_mixed_positive_pressure
    {κ:ℕ}(hκ:0<κ)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (L:Tendsto (fun m:ℕ=>Real.log ‖actualComplementaryGapBaseWeight hκ m‖/physicalExtensiveScale m)
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample)))
    (H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity actualComplementaryGapTarget) H)
    (γ:ℝ)(G:γ<selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample/Real.sqrt 3):
    ∀ᶠm:ℕ in atTop,∃o:Quotient (activeWeylSetoid (m*3) (3*κ) 1
        (actualPhysicalAngleFugacity actualComplementaryGapTarget)),
      actualNaturalArcSector (actualSplitAngleCenter actualComplementaryGapTarget)
        (actualSplitLowerAngle actualComplementaryGapTarget) (actualSplitUpperAngle actualComplementaryGapTarget) o=2∧
      Real.exp (γ*physicalExtensiveScale (m*3))<
        (actualUniversalHandleEigenvalue (unit_chemical_ne_zero (actual_angle_fugacity_unit actualComplementaryGapTarget))
          actual_complementary_gap_target_balanced H o).re:=by
  let φ:=actualComplementaryGapBase
  let θ:=actualComplementaryGapTarget
  let z(m:ℕ):CoeffPoint m:=actualComplementaryGapLog hκ m
  let u(m:ℕ):Fin m→ℂ:=actualTripledLogLower (z m)
  let v(m:ℕ):Fin m→ℂ:=actualTripledLogUpper (z m)
  choose x δ OK E V using (actual_complementary_gap_selected_paired hκ)
  have X(m:ℕ):quotientPoint 3 (u m)=lowerTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter φ) (x m) (δ m))):=by
    rw [E m];exact actual_tripled_log_lower_power (z m)
  have Y(m:ℕ):quotientPoint 3 (v m)=upperTuple (actualExpCartanLogPoint
      (actualSplitPairedCartan κ (actualSplitAngleCenter φ) (x m) (δ m))):=by
    rw [E m];exact actual_tripled_log_upper_power (z m)
  have W(m:ℕ):ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ)
      (actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter φ) (x m) (δ m))):=by
    rw [E m];exact V m
  have L':Tendsto (fun m:ℕ=>Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity φ)
      (lowerTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter φ) (x m) (δ m))))
      (upperTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter φ) (x m) (δ m))))‖/
      physicalExtensiveScale m) atTop (𝓝 (selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample)):=by
    apply L.congr
    intro m
    rw [E m]
    rfl
  obtain ⟨A,A',C,C',AC⟩:=actual_complementary_gap_parameters
  have P:=actual_complementary_mixed_pressure_lower ω hω hκ actualComplementaryGapA actualComplementaryGapC
    A A' C C' AC x δ OK u v W X Y _ L' γ G
  filter_upwards [P,eventually_gt_atTop (0:ℕ)] with m J hm
  have T:actualTripledTransverseDet ω κ φ (u m) (v m)≠0:=
    (actual_complementary_total_transverse_loss ω hω hκ actualComplementaryGapA actualComplementaryGapC
      A A' C C' AC (x m) (δ m) (OK m) (u m) (v m) (W m) (X m) (Y m)).1
  have Z:z m=actualSplitSelectedLog hκ hm φ:=by simp [z,φ,actualComplementaryGapLog,hm]
  have T':actualTripledTransverseDet ω κ φ (actualTripledLogLower (actualSplitSelectedLog hκ hm φ))
      (actualTripledLogUpper (actualSplitSelectedLog hκ hm φ))≠0:=by simpa only [u,v,Z] using T
  obtain ⟨VV,F,R⟩:=actual_tripled_selected_active_mixed hκ hm ω hω φ actual_complementary_gap_base_physical T'
  obtain ⟨p,hp,PE⟩:=actual_tripled_selected_mixed_positive hκ hm ω hω φ actual_complementary_gap_base_physical T'
  let zz:=actualTripledMixedPoint ω (u m) (v m)
  have Eq:zz=actualTripledMixedPoint ω (actualTripledLogLower (actualSplitSelectedLog hκ hm φ))
      (actualTripledLogUpper (actualSplitSelectedLog hκ hm φ)):=by simp only [zz,u,v,Z]
  have AV:ActiveOriginalVacuum (3*κ) 1 (actualPhysicalAngleFugacity θ) zz:=by rw [Eq];exact VV
  let o:Quotient (activeWeylSetoid (m*3) (3*κ) 1 (actualPhysicalAngleFugacity θ)):=Quotient.mk _ ⟨zz,AV⟩
  refine ⟨o,?_,?_⟩
  · have NF:¬actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) zz:=by rw [Eq];exact F
    have NR:¬actualReversePointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) zz:=by rw [Eq];exact R
    change (if actualForwardPointArc _ _ _ zz then 0 else if actualReversePointArc _ _ _ zz then 1 else 2)=2
    rw [if_neg NF,if_neg NR]
  · have PE':handleElement (3*κ) 1 (actualPhysicalAngleFugacity θ) (lowerTuple zz) (upperTuple zz)=(p:ℂ):=by
      rw [Eq];exact PE
    rw [actual_universal_handle_eigenvalue_original
      (unit_chemical_ne_zero (actual_angle_fugacity_unit θ)) actual_complementary_gap_target_balanced HL ⟨zz,AV⟩,
      PE',Complex.ofReal_re]
    change γ<Real.log ‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity θ) (lowerTuple zz) (upperTuple zz)‖/
      physicalExtensiveScale (m*3) at J
    rw [PE',Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at J
    have sp:0<physicalExtensiveScale (m*3):=by unfold physicalExtensiveScale;positivity
    rw [←Real.exp_log hp]
    exact Real.exp_lt_exp.mpr ((lt_div_iff₀ sp).mp J)

#print axioms actual_complementary_gap_selected_paired
#print axioms actual_complementary_gap_mixed_positive_pressure
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
