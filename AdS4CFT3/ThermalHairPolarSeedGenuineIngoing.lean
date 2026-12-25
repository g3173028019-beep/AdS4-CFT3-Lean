import AdS4CFT3.ThermalHairPolarSeedADMConstraints

/-!
# The canonical holomorphic seed really obeys the physical ingoing condition

Lift the six continuous advanced paths and retain their actual regular
horizon values. The ADM constraint just recovered at every strictly
exterior point yields the physical size derivative. Thus the resulting
wave satisfies the same uneliminated ingoing packet used in the
horizon flux and source-matrix theorems, on an actual interval rather
than just at a finite test radius. Its two horizon amplitudes are
the prescribed C,V, not arbitrary analytic extensions of center data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

def smoothAdvanced {R t : ℝ} (rt : R≤t) (P : Seed R t) (r : ℝ) : Advanced :=
  ⟨extendPath rt P.area r,extendPath rt P.scalar r,extendPath rt P.shift r,
   extendPath rt P.scalarNormal r,extendPath rt P.metric r,extendPath rt P.areaNormal r⟩

theorem advanced_value {R t : ℝ} (rt : R≤t) (P : Seed R t) {r : ℝ} (b : r∈Icc R t) :
  smoothAdvanced rt P r=advancedAt P ⟨r,b⟩:=by
  dsimp only [smoothAdvanced,advancedAt];simp only [extend_at _ b]

theorem smooth_fields {R t : ℝ} (rt : R≤t) (P : Seed R t) :
    Continuous (fun r=>asFields (smoothAdvanced rt P r)) :=by
  apply continuous_pi;intro i;fin_cases i
  · exact extend_continuous P.area
  · exact extend_continuous P.scalar
  · exact extend_continuous P.shift
  · exact extend_continuous P.scalarNormal
  · exact extend_continuous P.metric
  · exact extend_continuous P.areaNormal

def seedWave {R t : ℝ} (rt : R≤t) (s τ : ℝ→ℝ) (z : ℂ) (P : Seed R t) (r : ℝ) : Cell :=
  stationary r (s r) z (exp (z*(τ r:ℂ))) (smoothAdvanced rt P r)

theorem sample_inside {R t : ℝ} (rt : R≤t) (s τ : ℝ→ℝ) (S : ℂ→Seed R t) (z : ℂ) (x : Domain R t) :
    seedWave rt s τ z (S z) x=spectralJet S x s τ z:=by
  unfold seedWave spectralJet;rw [advanced_value rt _ x.property]

theorem actual_horizon_packet {R t k : ℝ} {H : SlabChart R t} {d s Z p b τ : ℝ→ℝ} {γ lam z C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam z C V P)
    (rp : 0<R) (sp : ∀r,R<r → s r≠0) (zn : z≠0)
    (rows : ∀x : Domain R t,R<x.val → PhysicalCoeffs H x (d x) (s x) (Z x) (p x) (b x)) :
    let a:=smoothAdvanced rt.le P;let tip:=advancedAt P (horizonPoint rt.le)
    tip.size=C ∧ tip.matter=V ∧
    Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam z (seedWave rt.le s τ z P)
      (fun r=>exp (z*(τ r:ℂ))) a tip ∧
    ∀r∈Ioo R t,diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (seedWave rt.le s τ z P r)=0 :=by
  let a:=smoothAdvanced rt.le P;let tip:=advancedAt P (horizonPoint rt.le)
  have val {r : ℝ} (er : r∈Ioo R t):=
    seed_satisfies_ADM S (rows ⟨r,Ioo_subset_Icc_self er⟩ er.1)
      (ofReal_ne_zero.mpr (rp.trans er.1).ne') (ofReal_ne_zero.mpr (sp r er.1)) (Complex.exp_ne_zero (z*(τ r:ℂ))) zn
  refine ⟨S.areaPrimitive.1,S.scalarPrimitive.1,⟨?_,Eventually.of_forall (fun _=>Complex.exp_ne_zero _),Eventually.of_forall (fun _=>rfl),?_⟩,?_⟩
  · have q:smoothAdvanced rt.le P R=tip:=advanced_value rt.le P ⟨le_rfl,rt.le⟩
    change Tendsto (fun r=>asFields (smoothAdvanced rt.le P r)) (𝓝[>]R) (𝓝 (asFields tip))
    rw [←q]
    exact (smooth_fields rt.le P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT rt] with r er
    dsimp only [seedWave,reField,a];rw [advanced_value rt.le P (Ioo_subset_Icc_self er)]
    exact (val er).1
  · intro r er;dsimp only [seedWave];rw [advanced_value rt.le P (Ioo_subset_Icc_self er)]
    exact (val er).2

#print axioms actual_horizon_packet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
