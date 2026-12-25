import AdS4CFT3.TwistedFlavorGenuineHandleCoefficient
import AdS4CFT3.TwistedFlavorSplitRamond
import AdS4CFT3.TwistedABJMPhysicalJointMagneticClosure
import AdS4CFT3.TwistedABJMSortedMagneticLabelBridge
/-! # Specialization of the independent split transfer to the selected
physical four-flavor Bethe vacuum
All analytic inputs here come from the existing CP45 physical saddle
theorems: the Weyl uniform-integrability and exterior pressure budgets,
the genuine marked annulus law and linear-growth CS law. The new split
transfer consumes these theorems without a diagonal strong-law
hypothesis. The actual finite-state inputs retain the original physical
row and same-node regularity.

Integration status CP53: this original-name historical-chain bridge
requires the old marked-annulus closure; new independent components
are checked separately. No whole-repository build is implied. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate RadialBethe
open AdS4CFT3.Twisted
open AdS4CFT3.Twisted.RadialPinning
open AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.CyclicSector.MagneticLattice

theorem original_pressure_is_split_pressure {n:ℕ}(p:Region)(w:Point n)(i j:Fin n):
    pressurePair p.α p.β (rpart w) (apart w) i j=genuineDiskPair p w i j:=by
  unfold pressurePair fourPressure diskLog genuineDiskPair pairDiskKernel chiralLog radialDistance
    lowLeft lowRight highLeft highRight aMinus aPlus cPlus cMinus
  ring

theorem original_signed_disk_is_row {n:ℕ}(p:Region)(w:Point n)(i:Fin n):
    signedOffRow p.α p.β (rpart w) (apart w) i=diskForceRow p w i:=by
  unfold signedOffRow diskForceRow
  apply sum_congr rfl;intro j _
  unfold signedRadialDisk diskLog signedDisk realLog channels
    lowLeft lowRight highLeft highRight aMinus aPlus cPlus cMinus
  ring

theorem original_split_diag_force {p:Region}{q:ℝ}(H:Independent.allowed p q):
    diagonalForce p.α p.β q=diagForce p q:=by
  rw [diagForce,diagonal_rad H]
  rfl

theorem original_split_clearance_selector (p:Region)(q:ℝ):
    clearanceSelector p.α p.β q=wallSelector p q:=by
  rw [selector_formula]
  rfl

theorem original_split_pressure_near_far {k:ℕ}(hk:0<k){p:Region}{η:ℝ}
    (A:0<p.α)(B:0<p.β)(h:Independent.allowed p η)
    (w:∀n,Point n)(S:∀n,State p (levelTime k hk) η (w n)):
    (∀ε>0,∃δ>0,∀ᶠ n in atTop,pressureNear p.α p.β δ (rpart (w n)) (apart (w n))<ε) ∧
    (∀ε>0,∃T:ℝ,∀ᶠ n in atTop,pressureFar p.α p.β T (rpart (w n)) (apart (w n))<ε):=by
  constructor
  · intro ε ep
    obtain ⟨δ,dp,_,near⟩:=true_chiral_uv_integrable hk A B h ep
    refine ⟨δ,dp,?_⟩
    filter_upwards [near] with n H
    apply lt_of_le_of_lt _ (H (w n) (S n))
    unfold pressureNear nearMass pairScale RadialPinning.sizeScale radialDistance
    simp_rw [original_pressure_is_split_pressure]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
    split_ifs <;>linarith only [abs_nonneg (signedPairAt p (w n) i j)]
  · intro ε ep
    obtain ⟨T,_,far⟩:=genuine_far_rows_negligible hk h w S ep
    refine ⟨T,?_⟩
    filter_upwards [far] with n H
    apply lt_of_le_of_lt _ H
    unfold pressureFar removedDiskMass removeAt pairScale RadialPinning.sizeScale radialDistance
    simp_rw [original_pressure_is_split_pressure]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
    split_ifs <;>linarith only [abs_nonneg (signedDisk p (apart (w n) i+apart (w n) j)
      |rpart (w n) j-rpart (w n) i|)]

theorem actual_pair_observable_annulus {n:ℕ}(w:Point n)(η u v:ℝ)(up:0<u)
    (F:(ℝ×ℝ)×ℝ→ℝ)(f:Fin n→Fin n→ℝ)
    (E:∀i j,f i j=F ((voltage η w i,voltage η w j),diskDist w i j)):
    annulusObservable (rpart w) u v f=markedBand η u v w F:=by
  unfold annulusObservable offObservable markedBand
  change _/RadialPinning.sizeScale n=_/RadialPinning.sizeScale n
  congr 1
  apply sum_congr rfl;intro i _
  simp_rw [E,radialDistance,diskDist,abs_sub_comm (rpart w _) (rpart w i)]
  let G j:=if u<|rpart w i-rpart w j| ∧ |rpart w i-rpart w j|≤v
    then F ((voltage η w i,voltage η w j),|rpart w i-rpart w j|) else 0
  change (∑j∈univ.erase i,G j)=∑j,G j
  have z:G i=0:=by simp [G,not_lt.mpr up.le]
  simpa only [z,add_zero] using sum_erase_add univ G (mem_univ i)

theorem original_independent_weighted_work {k:ℕ}(hk:0<k){p:Region}{η:ℝ}
    (h:Independent.allowed p η)(w:∀n,Point n)(S:∀n,State p (levelTime k hk) η (w n))(b:Bool):
    let D:=sortedD p η
    let q:=fun t=>η-phaseLevel D k t
    Tendsto (fun n=>(∑i,signedSelector b p.α p.β (2*apart (w n) i)*(-(k:ℝ)*rpart (w n) i))/canonicalScale n)
      atTop (𝓝 (splitProfileWork b p.α p.β k (rhoLevel D k) q)):=by
  intro D q
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have work:=true_selected_work_limit hk h w S
  have linear:=genuine_radial_linear_growth hk h w S
    (f:=fun t:ℝ=>(k:ℝ)*t) (continuous_const.mul continuous_id) (A:=0) (B:=(k:ℝ)) kp.le
    (by intro t;rw [abs_mul,abs_of_pos kp,zero_add])
  let U:=fun n=>(∑i,signedSelector b p.α p.β (2*apart (w n) i)*(-(k:ℝ)*rpart (w n) i))/canonicalScale n
  have same(n:ℕ):U n=if b then (selectedWork p k (w n)+empirical (position (w n)) (fun t=>(k:ℝ)*t))/2
    else (selectedWork p k (w n)-empirical (position (w n)) (fun t=>(k:ℝ)*t))/2:=by
    have normalized:U n=(∑i,signedSelector b p.α p.β (2*apart (w n) i)*((k:ℝ)*position (w n) i))/(n:ℝ):=by
      unfold U canonicalScale position
      rw [mul_comm (n:ℝ),div_mul_eq_div_div,sum_div]
      congr 1;apply sum_congr rfl;intro i _;ring
    rw [normalized]
    unfold selectedWork empirical
    cases b
    · simp only [Bool.false_eq_true,if_false,signedSelector,original_split_clearance_selector]
      have Q(i:Fin n):(wallSelector p (2*apart (w n) i)-1)/2*((k:ℝ)*position (w n) i)=
        ((k:ℝ)*position (w n) i*wallSelector p (2*apart (w n) i)-(k:ℝ)*position (w n) i)/2:=by ring
      simp_rw [Q,sum_div,sum_sub_distrib];ring
    · simp only [if_true,signedSelector,original_split_clearance_selector]
      have Q(i:Fin n):(wallSelector p (2*apart (w n) i)+1)/2*((k:ℝ)*position (w n) i)=
        ((k:ℝ)*position (w n) i*wallSelector p (2*apart (w n) i)+(k:ℝ)*position (w n) i)/2:=by ring
      simp_rw [Q,sum_div,sum_add_distrib];ring
  let R:=chartRadius D k
  let g:=rhoLevel D k
  let chi:=fun t:ℝ=>wallSelector p (q t)
  have contchi:Continuous chi:=(wall_selector_cont p).comp (continuous_const.sub (voltage_cont (sorted_pos h) (sorted_order p η)))
  obtain ⟨M,Mp,Mb⟩:=selector_global_cap p
  have bounded(t:ℝ):|(k:ℝ)*chartClamp R t|≤(k:ℝ)*R:=by
    rw [abs_mul,abs_of_pos kp]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (chart_clamp_mem (chart_pos D k).le t)) kp.le
  have linearI:Integrable (fun t:ℝ=>(k:ℝ)*t*g t):=by
    apply ((level_rho_int (sorted_pos h) (sorted_order p η) kp).bdd_mul
      (continuous_const.mul (chart_clamp_cont R)).aestronglyMeasurable (ae_of_all _ bounded)).congr
    filter_upwards with t
    exact clip_and_radial_weight (sorted_pos h) (sorted_order p η) kp (fun t=>(k:ℝ)*t) t
  have selectedI:Integrable (fun t:ℝ=>(k:ℝ)*t*chi t*g t):=by
    apply ((level_rho_int (sorted_pos h) (sorted_order p η) kp).bdd_mul
      ((continuous_const.mul (chart_clamp_cont R)).mul contchi).aestronglyMeasurable
      (ae_of_all _ (fun t=>show |(k:ℝ)*chartClamp R t*chi t|≤(k:ℝ)*R*M by
        rw [abs_mul];exact mul_le_mul (bounded t) (Mb _) (abs_nonneg _) (mul_nonneg kp.le (chart_pos D k).le)))).congr
    filter_upwards with t
    by_cases ht:t∈Icc (-R) R
    · rw [chart_clamp_id ht]
    · have out:t<start D k ∨ stop D k≤t:=by
        by_contra! hold;apply ht
        obtain ⟨l,r⟩:=clipping_extremes D k;exact ⟨l.le.trans hold.1,hold.2.le.trans r.le⟩
      change _*rhoLevel D k t=_;rw [outside_zero (sorted_pos h) (sorted_order p η) kp out];ring
  have target:splitProfileWork b p.α p.β k (rhoLevel D k) q=
    if b then (continuumSelectedWork p η k+average D k (fun t=>(k:ℝ)*t))/2
    else (continuumSelectedWork p η k-average D k (fun t=>(k:ℝ)*t))/2:=by
    unfold splitProfileWork continuumSelectedWork average
    cases b
    · simp only [Bool.false_eq_true,if_false,signedSelector,original_split_clearance_selector]
      change (∫t:ℝ,(chi t-1)/2*(k:ℝ)*t*g t)=((∫t:ℝ,(k:ℝ)*t*chi t*g t)-(∫t:ℝ,(k:ℝ)*t*g t))/2
      rw [←integral_sub selectedI linearI,←integral_div]
      apply integral_congr_ae;filter_upwards with t;ring
    · simp only [if_true,signedSelector,original_split_clearance_selector]
      change (∫t:ℝ,(chi t+1)/2*(k:ℝ)*t*g t)=((∫t:ℝ,(k:ℝ)*t*chi t*g t)+(∫t:ℝ,(k:ℝ)*t*g t))/2
      rw [←integral_add selectedI linearI,←integral_div]
      apply integral_congr_ae;filter_upwards with t;ring
  change Tendsto U atTop _
  rw [target]
  cases b
  · simp only [Bool.false_eq_true,if_false]
    exact ((work.sub linear).div_const 2).congr (fun n=>by simpa only [Bool.false_eq_true,if_false] using (same n).symm)
  · simp only [if_true]
    exact ((work.add linear).div_const 2).congr (fun n=>by simpa only [if_true] using (same n).symm)

theorem original_physical_joint_laws {k:ℕ}(hk:0<k){p:Region}{η:ℝ}
    (A:0<p.α)(B:0<p.β)(h:Independent.allowed p η)
    (w:∀n,Point n)(S:∀n,State p (levelTime k hk) η (w n)):
    PhysicalJointLaws p.α p.β η k (fun n=>rpart (w n)) (fun n=>apart (w n)):=by
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  let D:=sortedD p η
  have X(n:ℕ)(i:Fin n):2*apart (w n) i∈openChamber p.α p.β:=by
    simpa [openChamber,Independent.allowed,lower,upper,two_mul] using halfOk (S n) i i
  have NZ(n:ℕ)(i j:Fin n)(ij:i≠j):node (apart (w n) j-apart (w n) i) (-radialDistance (rpart (w n)) i j)≠0:=
    short_vector_nz hk (S n) ij
  have Eq(n:ℕ)(i:Fin n):diagonalForce p.α p.β (2*apart (w n) i)=(k:ℝ)*rpart (w n) i-
      signedOffRow p.α p.β (rpart (w n)) (apart (w n)) i:=by
    have H:Independent.allowed p (2*apart (w n) i):=by simpa [two_mul] using halfOk (S n) i i
    rw [original_split_diag_force H,original_signed_disk_is_row,original_self_row hk (S n) i]
  obtain ⟨near,far⟩:=original_split_pressure_near_far hk A B h w S
  have joint(F:(ℝ×ℝ)×ℝ→ℝ)(cont:ContinuousOn F {z|0<z.2})(m:ℕ):
      Tendsto (fun n=>colorAnnulus (rpart (w n)) (apart (w n)) η (cutoffLow m) (cutoffHigh m) F) atTop
        (𝓝 (2*(∫t:ℝ,(∫s in cutoffSet m,F ((trueProfileVoltage p.α p.β η k t,trueProfileVoltage p.α p.β η k t),s))*(trueProfileDensity p.α p.β η k t)^2))) :=by
    have C:ContinuousOn F (windowBox D (cutoffLow m) (cutoffHigh m)):=
      cont.mono (fun _ hz=>(cutoff_low_pos m).trans_le hz.2.1)
    have T:=genuine_marked_annulus_law hk A B h (cutoff_low_pos m) (cutoff_order m) w S C
    change Tendsto (fun n=>markedBand η (cutoffLow m) (cutoffHigh m) (w n) F) atTop
      (𝓝 (2*weightedSquareProfile D k (diagPrimitive D k (cutoffLow m) (cutoffHigh m) F))) at T
    have E(t:ℝ):diagPrimitive D k (cutoffLow m) (cutoffHigh m) F t=
      ∫s in cutoffSet m,F ((trueProfileVoltage p.α p.β η k t,trueProfileVoltage p.α p.β η k t),s):=by
      unfold diagPrimitive diagSlice
      rw [intervalIntegral.integral_of_le (cutoff_order m)]
      rfl
    unfold weightedSquareProfile at T
    simp_rw [E] at T
    apply T.congr;intro n;symm
    unfold colorAnnulus
    apply actual_pair_observable_annulus (w n) η _ _ (cutoff_low_pos m) F
    intro i j
    unfold voltage radialDistance diskDist
    rw [abs_sub_comm (rpart (w n) j) (rpart (w n) i)]
  refine ⟨X,NZ,Eq,near,far,?_,?_,?_⟩
  · intro b m
    have T:=joint (markedSplitKernel b p.α p.β η) (marked_split_cont_on_positive b p.α p.β η) m
    simp_rw [marked_split_coincident] at T
    apply T.congr;intro n
    unfold colorAnnulus annulusObservable offObservable splitBand
    congr 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    rw [actual_marked_split_on_pair]
  · intro b m
    have T:=joint (markedSignedKernel b p.α p.β η) (marked_signed_cont_on_positive b p.α p.β η) m
    simp_rw [marked_signed_coincident] at T
    apply T.congr;intro n
    unfold colorAnnulus annulusObservable offObservable
    congr 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    rw [actual_marked_signed_on_pair]
    simp only [radialDistance,abs_sub_comm (rpart (w n) j) (rpart (w n) i)]
  · intro b
    exact original_independent_weighted_work hk h w S b

theorem original_unrestricted_microscopic_split_coefficients {k:ℕ}(hk:0<k){p:Region}{η:ℝ}
    (A:0<p.α)(B:0<p.β)(h:Independent.allowed p η)
    (w:∀n,Point n)(S:∀n,State p (levelTime k hk) η (w n))(b:Bool):
    let D:=sortedD p η
    let V:=fun n=>actualPairWeights p.α p.β η (rpart (w n)) (apart (w n))
    Tendsto (scaledLog (fun n=>fluxResponse (V n) (magneticSplitDir b))) atTop
      (𝓝 (predictedLinear (Real.sqrt (2*(k:ℝ)*D.prod)) (physicalChemical p.α p.β η) (magneticSplitDir b))) :=by
  intro D V
  exact two_actual_microscopic_split_coefficients A B p.total (sorted_pos h) (by exact_mod_cast hk) _ _
    (original_physical_joint_laws hk A B h w S) b

/-- The holonomies used in the sorted response are exactly the additive
original gauge differences; no independent trial array is introduced. -/
theorem physical_pair_holonomy_is_original {n k:ℕ}{p:Region}{η:ℝ}{w:Point n}
    (hk:0<k)(S:State p (levelTime k hk) η w)(i j:Fin n):
    physicalPairHolonomy η (apart w i+apart w j) (rpart w j-rpart w i)=
      gaugeDif (physicalPoint k η w) i j:=by
  have H:=gauge_parts S k i j
  apply Complex.ext <;>simp [physicalPairHolonomy,H.1,H.2]

#print axioms original_unrestricted_microscopic_split_coefficients

end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

