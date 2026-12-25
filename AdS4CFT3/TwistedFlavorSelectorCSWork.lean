import AdS4CFT3.TwistedFlavorHandleFiniteBand
import AdS4CFT3.TwistedFlavorHandleWallSelector
import AdS4CFT3.TwistedFlavorJointLaw
/-!
# The selected Chern--Simons work has its unconditional continuum value
The mark-weighted first moment is not a bounded weak test. Clamping only
the radial coordinate and using the proven original exterior work closes
that gap. The leading handle can then depend on just one linear two-color
disk statistic, with no implicit rowwise absolute values.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter MeasureTheory Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def selectedWork {N:ℕ} (p:Region) (k:ℕ) (w:Point N) : ℝ :=
  (∑i,(k:ℝ)*position w i*wallSelector p (2*apart w i))/(N:ℝ)

def continuumSelectedWork (p:Region) (η k:ℝ) : ℝ :=
  let D:=sortedD p η
  ∫t:ℝ,(k*t*wallSelector p (η-phaseLevel D k t))*rhoLevel D k t

def selectedPair {N:ℕ} (p:Region) (w:Point N) (i j:Fin N) : ℝ :=
  genuineDiskPair p w i j+wallSelector p (2*apart w i)*signedPairAt p w i j

def selectedDiskSum {N:ℕ} (p:Region) (w:Point N) :=
  (∑i,∑j∈univ.erase i,selectedPair p w i j)/sizeScale N

theorem selector_global_cap (p:Region) : ∃B:ℝ,0<B ∧ ∀q,|wallSelector p q|≤B:=by
  let B:=(|b p-a p|+2)/(a p+b p)
  have dp:=sumpos p
  refine ⟨B,div_pos (by positivity) dp,?_⟩
  intro q
  unfold wallSelector
  rw [abs_div,abs_of_pos dp];apply div_le_div_of_nonneg_right _ dp.le
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
  linarith only [Real.abs_sin_le_one q]

theorem true_selected_work_limit {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η)
    (w:∀N,Point N) (S:∀N,State p (levelTime k hk) η (w N)) :
    Tendsto (fun N=>selectedWork p k (w N)) atTop (𝓝 (continuumSelectedWork p η k)) := by
  let D:=sortedD p η;let R:=chartRadius D k
  let f:=fun z:ℝ×ℝ=>(k:ℝ)*chartClamp R z.1*wallSelector p (η-z.2)
  obtain ⟨B,bp,bd⟩:=selector_global_cap p
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have fc:Continuous f:=((continuous_const.mul ((chart_clamp_cont R).comp continuous_fst)).mul
    ((wall_selector_cont p).comp (continuous_const.sub continuous_snd)))
  have bound(z:ℝ×ℝ):|f z|≤(k:ℝ)*R*B:=by
    dsimp [f];rw [abs_mul,abs_mul,abs_of_pos kp]
    have mc:=abs_le.mpr (chart_clamp_mem (chart_pos D k).le z.1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left mc kp.le) (bd _) (abs_nonneg _)
      (mul_nonneg kp.le (chart_pos D k).le)
  have core:=genuine_marked_law hk h w S fc bound
  let coreWork:=fun N:ℕ=>(∑i,f (position (w N) i,voltage η (w N) i))/(N:ℝ)
  have eq:(∫t:ℝ,f (t,phaseLevel D k t)*rhoLevel D k t)=continuumSelectedWork p η k:=by
    apply integral_congr_ae;filter_upwards with t
    dsimp [f,continuumSelectedWork]
    by_cases inside:t∈Set.Icc (-R) R
    · rw [chart_clamp_id inside]
    · have out:t<start D k ∨ stop D k≤t:=by
        by_contra! hold;apply inside
        obtain ⟨l,r⟩:=clipping_extremes D k;exact ⟨l.le.trans hold.1,hold.2.le.trans r.le⟩
      rw [outside_zero (sorted_pos h) (sorted_order p η) kp out];ring
  change Tendsto coreWork atTop (𝓝 (∫t:ℝ,f (t,phaseLevel D k t)*rhoLevel D k t)) at core
  rw [eq] at core
  have diff(N:ℕ):|selectedWork p k (w N)-coreWork N|≤((k:ℝ)*B)*overshoot D k (position (w N)):=by
    let x:=position (w N);let t:=fun i:Fin N=>wallSelector p (2*apart (w N) i)
    have row(i:Fin N):|(k:ℝ)*x i*t i-f (x i,voltage η (w N) i)|≤((k:ℝ)*B)*|x i-chartClamp R (x i)|:=by
      have id:(k:ℝ)*x i*t i-f (x i,voltage η (w N) i)=(k:ℝ)*(x i-chartClamp R (x i))*t i:=by
        dsimp [f,t,voltage];rw [sub_sub_cancel];ring
      rw [id,abs_mul,abs_mul,abs_of_pos kp]
      have v:=mul_le_mul_of_nonneg_left (bd (2*apart (w N) i)) (mul_nonneg kp.le (abs_nonneg (x i-chartClamp R (x i))))
      change _≤(k:ℝ)*B*_;dsimp only [t];linarith
    change |(∑i,(k:ℝ)*x i*t i)/(N:ℝ)-(∑i,f (x i,voltage η (w N) i))/(N:ℝ)|≤_
    rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N (α:=ℝ)),←sum_sub_distrib]
    apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun i _=>row i))) (Nat.cast_nonneg N)).trans_eq
    rw [←mul_sum];dsimp [overshoot,R,x,D];ring
  have lu:Tendsto (fun N=>((k:ℝ)*B)*overshoot D k (position (w N))) atTop (𝓝 0):=by
    simpa using (genuine_overshoot_vanish hk h w S).const_mul ((k:ℝ)*B)
  have ld:Tendsto (fun N=>selectedWork p k (w N)-coreWork N) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ lu
    exact Filter.Eventually.of_forall (fun N=>by simpa only [Real.norm_eq_abs] using diff N)
  simpa only [sub_add_cancel,zero_add] using ld.add core

theorem selected_finite_row_identity {N:ℕ} (k:ℕ) (p:Region) (w:Point N) :
    (∑i,linearizedRow p k w i)/(N:ℝ)=selectedWork p k w+selectedDiskSum p w := by
  have one(i:Fin N):linearizedRow p k w i=(k:ℝ)*position w i*wallSelector p (2*apart w i)+
      (∑j∈univ.erase i,selectedPair p w i j)/sqrt N:=by
    unfold linearizedRow diskPressureRow diskForceRow selectedPair
    simp only [sum_add_distrib,←mul_sum,signedPairAt]
    simp_rw [abs_sub_comm (rpart w i) _]
    ring
  simp_rw [one];rw [sum_add_distrib,add_div,←sum_div]
  unfold selectedWork selectedDiskSum sizeScale;ring

#print axioms true_selected_work_limit
#print axioms selected_finite_row_identity
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
