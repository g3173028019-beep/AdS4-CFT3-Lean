import AdS4CFT3.DiskQESCovariantRoughCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Physical radial cutoff from the weaker uniform t^(3/2) trace
The actual cutoff need not have a unique crossing. A
bounded positive inverse-radius ray with O(t sqrt(t))
boundary trace gives a cutoff band of O(p^(5/2)).
The renormalized vacuum radial finite part differs from
−1 by O(√p), sufficient for the direct physical-z limit.
This weaker exponent is the sharp energy Hardy trace
available for a strongly angular-regular weak QES graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.RoughCutoff

def halfTraceBand (C p M : ℝ) := C*(p*M)*sqrt (p*M)

structure ThreeHalvesTrace (f : ℝ→ℝ) (m M C : ℝ) : Prop where
  lower_pos : 0<m
  rim : (1:ℝ)∈Icc m M
  curvature : 0≤C
  val : ∀t∈Ioc (0:ℝ) 1,f t∈Icc m M
  error : ∀t∈Ioc (0:ℝ) 1,|f t-1|≤C*t*sqrt t

theorem half_trace_exact_sandwich {p m M C : ℝ} (P : 0<p) {f : ℝ→ℝ}
    (H : ThreeHalvesTrace f m M C) (small : halfTraceBand C p M<m):
    Ioc (p*(1+halfTraceBand C p M)) 1⊆retained p f ∧
      retained p f⊆Icc (p*(1-halfTraceBand C p M)) 1 := by
  let E:=halfTraceBand C p M
  have M0:=zero_lt_one.trans_le H.rim.2
  have E0:0≤E:=by unfold E halfTraceBand;exact mul_nonneg (mul_nonneg H.curvature (mul_nonneg P.le M0.le)) (sqrt_nonneg _)
  have cap (t : ℝ) (T : t∈Ioc (0:ℝ) 1) (U : t≤p*M) : |f t-1|≤E := by
    apply (H.error t T).trans
    unfold E halfTraceBand
    exact mul_le_mul (mul_le_mul_of_nonneg_left U H.curvature) (sqrt_le_sqrt U)
      (sqrt_nonneg _) (mul_nonneg H.curvature (mul_nonneg P.le M0.le))
  constructor
  · intro t T
    have pos : 0<p*(1+E):=mul_pos P (add_pos_of_pos_of_nonneg zero_lt_one E0)
    have I : t∈Ioc (0:ℝ) 1:=⟨pos.trans T.1,T.2⟩
    refine ⟨I,?_⟩
    by_cases U:t≤p*M
    · exact (mul_le_mul_of_nonneg_left (by linarith only [(le_abs_self (f t-1)).trans (cap t I U)] : f t≤1+E) P.le).trans T.1.le
    · exact (mul_le_mul_of_nonneg_left (H.val t I).2 P.le).trans (le_of_not_ge U)
  · rintro t ⟨T,V⟩
    refine ⟨?_,T.2⟩
    by_cases U:t≤p*M
    · exact (mul_le_mul_of_nonneg_left (by linarith only [neg_abs_le (f t-1),cap t T U] : 1-E≤f t) P.le).trans V
    · exact (mul_le_mul_of_nonneg_left (by linarith only [H.rim.2,E0] : 1-E≤M) P.le).trans (le_of_not_ge U)

theorem half_trace_ray_bracket {p m M C : ℝ} (P : 0<p) {f : ℝ→ℝ}
    (H : ThreeHalvesTrace f m M C) (small : halfTraceBand C p M<m)
    (below : p*(1+halfTraceBand C p M)≤1):
    1/(p*(1+halfTraceBand C p M))-1≤ray p f ∧ ray p f≤1/(p*(1-halfTraceBand C p M))-1 := by
  let E:=halfTraceBand C p M
  have M0:=zero_lt_one.trans_le H.rim.2
  have e0 : 0≤E:=by unfold E halfTraceBand;exact mul_nonneg (mul_nonneg H.curvature (mul_nonneg P.le M0.le)) (sqrt_nonneg _)
  have l:0<p*(1-E):=mul_pos P (by linarith only [small,H.rim.1])
  have r:0<p*(1+E):=mul_pos P (add_pos_of_pos_of_nonneg zero_lt_one e0)
  have Z:p*(1-E)≤p*(1+E):=mul_le_mul_of_nonneg_left (by linarith only [e0]) P.le
  have T:=half_trace_exact_sandwich P H small
  have I:=(truncated_density l).mono_set T.2
  have pos : ∀t:ℝ,0≤1/t^2:=fun _=>one_div_nonneg.mpr (sq_nonneg _)
  constructor
  · rw [←inverse_area r below]
    exact setIntegral_mono_set I (ae_of_all _ pos) (Eventually.of_forall (fun _ h=>T.1 h))
  · rw [←inverse_area l (Z.trans below),←integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (truncated_density l) (ae_of_all _ pos) (Eventually.of_forall (fun _ h=>T.2 h))

theorem half_trace_ray_uniform_error {p m M C : ℝ} (P : 0<p) {f : ℝ→ℝ}
    (H : ThreeHalvesTrace f m M C) (small : halfTraceBand C p M≤m/2)
    (below : p*(1+halfTraceBand C p M)≤1):
    |ray p f-1/p+1|≤(2*C*M*sqrt M/m^2)*sqrt p := by
  let E:=halfTraceBand C p M
  have M0:=zero_lt_one.trans_le H.rim.2
  have e0 : 0≤E:=by unfold E halfTraceBand;exact mul_nonneg (mul_nonneg H.curvature (mul_nonneg P.le M0.le)) (sqrt_nonneg _)
  have ml:=H.lower_pos
  have pos:0<1-E:=by linarith only [small,H.rim.1,ml]
  have plus:0<1+E:=by positivity
  obtain ⟨L,U⟩:=half_trace_ray_bracket P H (small.trans_lt (half_lt_self ml)) below
  have cmp (d:ℝ) (D : m/2≤d) : E/(p*1*d)≤(2*C*M*sqrt M/m^2)*sqrt p := by
    have d0:=(half_pos ml).trans_le D
    calc _≤E/(p*m*(m/2)) := by
           apply div_le_div_of_nonneg_left e0 (mul_pos (mul_pos P ml) (half_pos ml))
           exact mul_le_mul (mul_le_mul_of_nonneg_left H.rim.1 P.le) D (half_pos ml).le (mul_pos P zero_lt_one).le
         _=_ := by
           unfold E halfTraceBand
           rw [sqrt_mul P.le]
           field_simp [P.ne',ml.ne'] <;> ring
  have U0 : 1/(p*(1-E))-1/p=E/(p*1*(1-E)):=by field_simp [P.ne',pos.ne'] <;>ring
  have L0 : 1/p-1/(p*(1+E))=E/(p*1*(1+E)):=by field_simp [P.ne',plus.ne'] <;>ring
  apply abs_le.mpr
  constructor
  · have W:=cmp (1+E) (by linarith only [H.rim.1,ml,e0]);rw [←L0] at W
    linarith only [L,W]
  · have W:=cmp (1-E) (by linarith only [H.rim.1,small]);rw [←U0] at W
    linarith only [U,W]

theorem half_trace_band_eventually {m M C : ℝ} (m0 : 0<m):
    ∀ᶠp:ℝ in 𝓝[>] (0:ℝ),halfTraceBand C p M≤m/2 ∧ p*(1+halfTraceBand C p M)≤1 := by
  have D:Continuous (fun p=>halfTraceBand C p M):=by unfold halfTraceBand;fun_prop
  have E:Continuous (fun p=>p*(1+halfTraceBand C p M)):=by fun_prop
  have L:=D.continuousAt (x:=(0:ℝ)) |>.tendsto
  have K:=E.continuousAt (x:=(0:ℝ)) |>.tendsto
  simp only [halfTraceBand,zero_mul,mul_zero,sqrt_zero] at L K
  have A:=L.eventually (ge_mem_nhds (half_pos m0))
  have B:=K.eventually (ge_mem_nhds zero_lt_one)
  exact (A.and B).filter_mono nhdsWithin_le_nhds

theorem half_trace_ray_limit {m M C : ℝ} {f : ℝ→ℝ} (H : ThreeHalvesTrace f m M C):
    Tendsto (fun p:ℝ=>ray p f-1/p) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have L:Tendsto (fun p:ℝ=>(2*C*M*sqrt M/m^2)*sqrt p) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have A0:Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 (sqrt 0)):=continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have A:=A0.const_mul (2*C*M*sqrt M/m^2)
    simpa only [sqrt_zero,mul_zero] using A
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [self_mem_nhdsWithin,half_trace_band_eventually (M:=M) (C:=C) H.lower_pos] with p P X
  rw [Real.norm_eq_abs,sub_neg_eq_add]
  exact half_trace_ray_uniform_error P H X.1 X.2

#print axioms half_trace_ray_limit
end AdS4CFT3.DiskQES.RoughCutoff
