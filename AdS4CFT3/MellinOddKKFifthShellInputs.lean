import AdS4CFT3.MellinOddKKFifthShellExtrapolation
import AdS4CFT3.MellinOddKKTwoShellPhysicalInputs
import AdS4CFT3.MellinMixedKKSixMomentHermite
/-!
# Reading the six optical moments from finite radial primary scans

At shell m the kth interior sample comes from external charge
2(m−k)+3; a same-charge difference would be a different quantity. This
keeps that geometry explicit, including all five intervening
Einstein/contact normalization ratios. The finite estimator consumes
only the master primary array; the optical moments occur on the right
of its error or limit theorem, never inside its definition.
-/
namespace AdS4CFT3.MellinOddKKFifthShellInputs
open Finset Real Filter
open scoped Topology
open MellinOddKKTwoShellPhysicalInputs (oneShell raw vertices analytic shell_identity measured pair)
open MellinOddKKFifthEdgeForecast (vertex H5 Certified transported closed stencil)
open MellinOddKKFifthShellExtrapolation (Layout estimator blend)
open MellinOddKKChargeValuation (oddCharge)
open MellinMixedKKInwardJets (jet)
open MellinMixedKKSixMomentHermite (moments)
noncomputable section

theorem fifth_vertex (b:ℚ):vertices 5 b=vertex b :=by
  norm_num [vertices,vertex];ring

theorem inward (proof:Certified) {m:ℕ} (hm:5≤m):oneShell m 5=H5 m :=by
  unfold oneShell raw;rw [proof (m-5),fifth_vertex,oddCharge,transported (Nat.cast_nonneg _)]
  rw [Nat.cast_sub hm];norm_num

theorem single (proof:Certified) {m:ℕ} (hm:5≤m):measured m 5=closed m/120 :=by
  have h4:4≤m:=by omega
  rw [←MellinOddKKFifthEdgeForecast.explicit (by exact_mod_cast hm)]
  norm_num [measured,sum_range_succ,Nat.choose,Nat.factorial,inward proof hm,
    shell_identity h4 (show 4≤4 by decide),shell_identity h4 (show 3≤4 by decide),
    shell_identity h4 (show 2≤4 by decide),shell_identity h4 (show 1≤4 by decide),
    shell_identity h4 (show 0≤4 by decide),analytic,stencil] <;> ring <;> simp

def scan (m:ℕ):Layout→ℚ
 | .single=>measured m 5
 | .double=>2*measured (2*m) 5-measured m 5
 | .triple=>(8*measured (4*m) 5-6*measured (2*m) 5+measured m 5)/3

theorem cells (proof:Certified) {m:ℕ} (hm:5≤m) (s:Layout):
    scan m s=estimator m s :=by
  cases s <;> simp only [scan,estimator,blend,single proof hm,single proof (show 5≤2*m by omega),
    single proof (show 5≤4*m by omega),Nat.cast_mul,Nat.cast_ofNat]

/-- The signs of the two-shell and three-shell biases are opposite;
in particular they form a certified physical interval without taking
any infinite-charge limit in the measurement. -/
theorem trap (proof:Certified) {m:ℕ} (hm:5≤m):
    scan m .double<146/693 ∧ 146/693<scan m .triple ∧ |scan m .triple-146/693|≤26/(m:ℚ)^3 :=by
  rw [cells proof hm,cells proof hm]
  exact MellinOddKKFifthShellExtrapolation.bracket (by exact_mod_cast hm)

def data (m k:ℕ):ℝ:=if k=5 then (scan m .triple:ℝ) else (pair m k:ℝ)

theorem old {m k:ℕ} (hm:4≤m) (hk:k<5):data m k=MellinMixedKKTwoShellDetectors.data m k :=by
  unfold data MellinMixedKKTwoShellDetectors.data
  rw [if_neg (by omega),MellinOddKKTwoShellPhysicalInputs.two hm (by omega)]

theorem last (proof:Certified) {m:ℕ} (hm:5≤m):
    |data m 5-jet 5|≤26/(m:ℝ)^3 :=by
  rw [MellinMixedKKInwardJets.first_six.2.2.2.2.2]
  change |(scan m .triple:ℝ)-146/693|≤26/(m:ℝ)^3
  have E:((|scan m .triple-146/693|:ℚ):ℝ)≤((26/(m:ℚ)^3:ℚ):ℝ):=Rat.cast_le.mpr (trap proof hm).2.2
  push_cast at E;exact E

theorem all_six (proof:Certified) {m k:ℕ} (hm:5≤m) (hk:k≤5):
    |data m k-jet k|≤7/(m:ℝ)^2 :=by
  have M:(5:ℝ)≤m:=by exact_mod_cast hm
  rcases lt_or_eq_of_le hk with h|rfl
  · rw [old (by omega) h]
    apply (MellinMixedKKTwoShellDetectors.errors (by omega) h).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rcases k with _|_|_|_|_|k
    all_goals first|omega|norm_num [MellinOddKKTwoShellReadout.allowance]
  · apply (last proof hm).trans
    have p:0<(m:ℝ):=by linarith
    apply (div_le_div_iff₀ (pow_pos p 3) (sq_pos_of_pos p)).2
    nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (show 0≤7*(m:ℝ)-26 by linarith)]

theorem moments_eq {k:ℕ} (hk:k≤5):jet k=moments k :=by
  obtain ⟨a,b,c,d,e,f⟩:=MellinMixedKKInwardJets.first_six
  rcases k with _|_|_|_|_|_|k
  all_goals first | omega | norm_num [a,b,c,d,e,f,moments]

theorem limits (proof:Certified) (k:ℕ) (hk:k≤5):
    Tendsto (fun m=>data m k) atTop (𝓝 (moments k)) :=by
  have null:Tendsto (fun m:ℕ=>7/(m:ℝ)^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_natCast_atTop_atTop)
  have Z:Tendsto (fun m=>|data m k-jet k|) atTop (𝓝 0):=squeeze_zero'
    (.of_forall fun _=>abs_nonneg _) ((eventually_ge_atTop 5).mono (fun _ hm=>all_six proof hm hk)) null
  rw [←moments_eq hk,Metric.tendsto_nhds]
  intro ε e;filter_upwards [(Metric.tendsto_nhds.mp Z) ε e] with m h
  simpa only [Real.dist_eq,sub_zero,abs_abs] using h

#print axioms single
#print axioms limits
end
end AdS4CFT3.MellinOddKKFifthShellInputs
