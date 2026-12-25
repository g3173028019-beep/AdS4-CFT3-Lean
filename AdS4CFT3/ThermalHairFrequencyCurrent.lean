import AdS4CFT3.ThermalHairFrequencyPencil

/-!
# Bulk norm from the physical BF current away from the frequency axes

For z=s+iω the derivative of the scalar current is 2sω times the
positive optical density (r²/F)|u+iv|². With a regular future horizon
for s>0 the UV trace therefore measures the *entire cutoff-independent*
radial norm, not merely the rotation of the asymptotic phase. We prove
its positivity/rigidity directly, without first assuming the global
mode norm exists or a spectral-resolution theorem.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qSchwOpticalDensity (R : ℝ) (u v : ℝ→ℝ) (r : ℝ) := qSchwTimeWeight R r*((u r)^2+(v r)^2)

lemma qSchw_metric_conformal (R : ℝ) : Tendsto (fun r=>qSchwF R r/r^2) atTop (𝓝 1) := by
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have L:=((tendsto_const_nhds (x:=(1:ℝ))).sub (I.pow 2)).sub ((I.pow 3).const_mul (2*qVacMass R))
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),sub_zero,mul_zero] at L
  apply L.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n
  unfold qSchwF qBlack; field_simp [n]

lemma qSchw_boundary_pair {μ R : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (M : 0<μ) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    Tendsto (qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v) atTop (𝓝 (x.pair y)) := by
  simpa only [one_mul] using bf_physical_pair_flux_limit M (tendsto_const_nhds (x:=(1:ℝ))) (qSchw_metric_conformal R) X Y

lemma qSchwOpticalDensity_cont {R lam s ω : ℝ} {u v : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2)
    (Q : QSchwFrequencyPair R lam s ω u v) : ContinuousOn (qSchwOpticalDensity R u v) (Ioi R) :=
  (qSchwTimeWeight_cont P N).mul ((Q.realPart.continuousOn.pow 2).add (Q.imagPart.continuousOn.pow 2))

lemma qSchwOpticalDensity_nonneg {R r : ℝ} (u v : ℝ→ℝ) (P : 0<R) (N : 1<3*R^2) (U : R<r) :
    0≤qSchwOpticalDensity R u v r :=
  mul_nonneg (qSchwTimeWeight_pos P N U).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma qSchwOpticalDensity_zero {R r : ℝ} (u v : ℝ→ℝ) (P : 0<R) (N : 1<3*R^2) (U : R<r) :
    qSchwOpticalDensity R u v r=0 ↔ u r=0 ∧ v r=0 := by
  unfold qSchwOpticalDensity
  rw [mul_eq_zero,or_iff_right (qSchwTimeWeight_pos P N U).ne']
  constructor
  · intro E; constructor <;> nlinarith [sq_nonneg (u r),sq_nonneg (v r)]
  · rintro ⟨x,y⟩; simp [x,y]

theorem qSchw_frequency_current_jet {R lam s ω r : ℝ} {u v : ℝ→ℝ}
    (U : R<r) (Q : QSchwFrequencyPair R lam s ω u v) :
    HasDerivAt (qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v) (2*s*ω*qSchwOpticalDensity R u v r) r := by
  apply (bf_loaded_green_jet U Q.realPart Q.imagPart).congr_deriv
  unfold qSchwFrequencyLoadX qSchwFrequencyLoadY qKGSecondX qKGSecondY qSchwOpticalDensity; ring

theorem qSchw_frequency_current_slab {R lam s ω l h : ℝ} {u v : ℝ→ℝ}
    (P : 0<R) (N : 1<3*R^2) (A : R<l) (B : l≤h) (Q : QSchwFrequencyPair R lam s ω u v) :
    (2*s*ω)*(∫ r in l..h, qSchwOpticalDensity R u v r)=
      qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v h-qBFPhysicalPairFlux (fun _=>1) (qSchwF R) u v l := by
  have I : [[l,h]]⊆Ioi R := by rw [uIcc_of_le B]; exact fun _ h=>A.trans_le h.1
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ p=>qSchw_frequency_current_jet (I p) Q)
  exact ((continuousOn_const.mul (qSchwOpticalDensity_cont P N Q)).mono I).intervalIntegrable

/-- A finite optical norm is *derived* for a mode off both axes with a
strong BF trace. No separately regulated infrared/ultraviolet mass. -/
theorem qSchw_frequency_norm_from_boundary {R μ lam s ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (S : 0<s) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam s ω u v) (I : QSchwIngoingPair R s ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    Tendsto (fun c : ℝ×ℝ=>∫ r in c.1..c.2, qSchwOpticalDensity R u v r)
      (qBFPhysicalExhaustion R) (𝓝 (x.pair y/(2*s*ω))) := by
  have h:Tendsto Prod.snd (qBFPhysicalExhaustion R) atTop:=tendsto_snd
  have l:Tendsto Prod.fst (qBFPhysicalExhaustion R) (𝓝[>]R):=tendsto_fst
  have E:=(((qSchw_boundary_pair (R:=R) M X Y).comp h).sub ((qEF_growing_current_zero P N S I).comp l)).div_const (2*s*ω)
  rw [sub_zero] at E
  apply E.congr'
  filter_upwards [qBF_cutoff_exterior R] with c k
  dsimp; rw [←qSchw_frequency_current_slab P N k.1 k.2 Q,mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) S.ne') W)]

theorem qSchw_frequency_norm_sign {R μ lam s ω a b : ℝ} {u v : ℝ→ℝ} {x y : QBFTrace}
    (P : 0<R) (N : 1<3*R^2) (M : 0<μ) (S : 0<s) (W : ω≠0)
    (Q : QSchwFrequencyPair R lam s ω u v) (I : QSchwIngoingPair R s ω u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    0≤x.pair y/(2*s*ω) ∧ (x.pair y=0 → ∀ r, R<r → u r=0 ∧ v r=0) := by
  have J:=qSchw_frequency_norm_from_boundary P N M S W Q I X Y
  constructor
  · apply ge_of_tendsto J
    filter_upwards [qBF_cutoff_exterior R] with c k
    exact intervalIntegral.integral_nonneg k.2 (fun _ p=>qSchwOpticalDensity_nonneg u v P N (k.1.trans_le p.1))
  · intro B r p
    rw [B,zero_div] at J
    exact (qSchwOpticalDensity_zero u v P N p).mp (bf_zero_exhaustion_pointwise (qSchwOpticalDensity_cont P N Q)
      (fun _ t=>qSchwOpticalDensity_nonneg u v P N t) (lo:=Prod.fst) (hi:=Prod.snd)
      (l:=qBFPhysicalExhaustion R) tendsto_fst tendsto_snd J r p)

#print axioms qSchw_frequency_norm_from_boundary
#print axioms qSchw_frequency_norm_sign
end
end AdS4CFT3.Scalar.Thermal
