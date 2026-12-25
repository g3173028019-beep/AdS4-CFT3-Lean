import AdS4CFT3.HydroDensityResolvedDetectors

/-!
# Global L¹ matching of three moving frequency packets

The detector charts resolve two peaks moving at speeds ±c and a central
peak; all three widths scale as q². Pointwise chart convergence alone
does not control unobserved weight between or beyond the charts. A
separate exact static budget and positivity do: the common part of the
true spectrum and the three proposed packets has each of their three
limiting profiles and cannot lose any mass. No global dominating model
or common finite-frequency cutoff is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
open Real Filter Set MeasureTheory
open scoped Topology Interval ENNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Windows

def packet (P : ℝ → ℝ) (q c ω : ℝ) := (q^2)⁻¹*P ((q^2)⁻¹*(ω-q*c))
def packets (L H U : ℝ → ℝ) (q c ω : ℝ) := packet L q (-c) ω+packet H q 0 ω+packet U q c ω

theorem packet_integrable {P : ℝ → ℝ} (I : Integrable P) {q : ℝ} (qn : q≠0) (c : ℝ) :
    Integrable (packet P q c) :=
  (((I.comp_mul_left' (inv_ne_zero (pow_ne_zero 2 qn))).comp_sub_right (q*c))).const_mul _

theorem packet_mass (P : ℝ → ℝ) {q : ℝ} (qn : q≠0) (c : ℝ) :
    (∫ω:ℝ,packet P q c ω)=∫u:ℝ,P u := by
  unfold packet; rw [integral_const_mul,integral_sub_right_eq_self (f:=fun u:ℝ=>P ((q^2)⁻¹*u)),
    Measure.integral_comp_inv_mul_left,abs_of_nonneg (sq_nonneg _),smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero 2 qn)]

theorem packet_pull (P : ℝ → ℝ) {q : ℝ} (qn : q≠0) (s u : ℝ) :
    pull (packet P q s) q s u=P u := by
  unfold pull packet chart
  rw [add_sub_cancel_left,inv_mul_cancel_left₀ (pow_ne_zero 2 qn),mul_inv_cancel_left₀ (pow_ne_zero 2 qn)]

theorem common_pull {F Y : ℕ → ℝ → ℝ} {q : ℕ → ℝ} {s u d : ℝ}
    (lim : Tendsto (fun n=>pull (F n) (q n) s u) atTop (𝓝 d))
    (model : ∀n,d≤pull (Y n) (q n) s u) :
    Tendsto (fun n=>pull (fun ω=>min (F n ω) (Y n ω)) (q n) s u) atTop (𝓝 d) := by
  have t:=lim.min (tendsto_const_nhds (x:=d)); rw [min_self] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le t lim
  · intro n; unfold pull; dsimp only; rw [mul_min_of_nonneg _ _ (sq_nonneg _)]; exact min_le_min_left _ (model n)
  · intro n; unfold pull; exact mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)

theorem full_line_shape {F : ℕ → ℝ → ℝ} {L H U : ℝ → ℝ} {q : ℕ → ℝ} {c : ℝ}
    (cp : 0<c) (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0))
    (If : ∀n,Integrable (F n)) (Pf : ∀n ω,0≤F n ω)
    (IL : Integrable L) (IH : Integrable H) (IU : Integrable U)
    (pL : ∀u,0≤L u) (pH : ∀u,0≤H u) (pU : ∀u,0≤U u)
    (ray : ∀ᵐ u:ℝ,Tendsto (fun n=>pull (F n) (q n) (-c) u) atTop (𝓝 (L u)) ∧
      Tendsto (fun n=>pull (F n) (q n) 0 u) atTop (𝓝 (H u)) ∧
      Tendsto (fun n=>pull (F n) (q n) c u) atTop (𝓝 (U u)))
    (total : Tendsto (fun n=>∫ω:ℝ,F n ω) atTop (𝓝 ((∫u:ℝ,L u)+(∫u:ℝ,H u)+(∫u:ℝ,U u)))) :
    Tendsto (fun n=>∫ω:ℝ,|F n ω-packets L H U (q n) c ω|) atTop (𝓝 0) := by
  let P:=fun n=>packets L H U (q n) c
  let G:=fun n ω=>min (F n ω) (P n ω)
  let D:=fun u:ℝ=>L u+H u+U u
  let V:=(∫u:ℝ,L u)+(∫u:ℝ,H u)+(∫u:ℝ,U u)
  have ID:Integrable D := (IL.add IH).add IU
  have nD (u):0≤D u := add_nonneg (add_nonneg (pL u) (pH u)) (pU u)
  have Dm:(∫u,D u)=V := by
    have e : Integrable (fun u=>L u+H u) := IL.add IH
    unfold D V; rw [integral_add e IU,integral_add IL IH]
  have iP (n):Integrable (P n) := ((packet_integrable IL (qp n).ne' _).add
    (packet_integrable IH (qp n).ne' _)).add (packet_integrable IU (qp n).ne' _)
  have mP (n):(∫ω,P n ω)=V := by
    unfold P packets V
    have i : Integrable (fun ω=>packet L (q n) (-c) ω+packet H (q n) 0 ω) :=
      (packet_integrable IL (qp n).ne' _).add (packet_integrable IH (qp n).ne' _)
    rw [integral_add i (packet_integrable IU (qp n).ne' _),integral_add (packet_integrable IL (qp n).ne' _) (packet_integrable IH (qp n).ne' _)]
    simp only [packet_mass _ (qp n).ne']
  have nG (n ω):0≤G n ω := le_min (Pf n ω) (by
    unfold P packets packet
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (pL _)) (mul_nonneg (by positivity) (pH _)))
      (mul_nonneg (by positivity) (pU _)))
  have iG (n):Integrable (G n) := by
    apply (If n).mono' (((If n).aemeasurable.min (iP n).aemeasurable).aestronglyMeasurable)
    apply ae_of_all; intro y; rw [Real.norm_of_nonneg (nG n y)]; exact min_le_left ..
  have lim: ∀ᵐ u:ℝ,Tendsto (fun n=>triple (G n) (q n) c u) atTop (𝓝 (D u)) := by
    filter_upwards [ray] with u h
    have b (n : ℕ) (s : ℝ) : pull (P n) (q n) s u=
        pull (packet L (q n) (-c)) (q n) s u+pull (packet H (q n) 0) (q n) s u+
        pull (packet U (q n) c) (q n) s u := by unfold P pull packets; ring
    have pn (A : ℝ → ℝ) (pA:∀v,0≤A v) (n:ℕ) (s t:ℝ) :
        0≤pull (packet A (q n) s) (q n) t u := by
      unfold pull packet; exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (pA _))
    have l:=common_pull (Y:=P) h.1 (by
      intro n; rw [b,packet_pull L (qp n).ne']; linarith only [pn H pH n 0 (-c),pn U pU n c (-c)])
    have m:=common_pull (Y:=P) h.2.1 (by
      intro n; rw [b,packet_pull H (qp n).ne']; linarith only [pn L pL n (-c) 0,pn U pU n c 0])
    have r:=common_pull (Y:=P) h.2.2 (by
      intro n; rw [b,packet_pull U (qp n).ne']; linarith only [pn L pL n (-c) c,pn H pH n 0 c])
    exact (l.add m).add r
  have lower:ENNReal.ofReal V≤liminf (fun n=>ENNReal.ofReal (∫ω,G n ω)) atTop := by
    have win:=intervalIntegral_tendsto_integral (a:=fun T:ℝ=> -T) (b:=fun T:ℝ=>T) ID tendsto_neg_atTop_atBot tendsto_id
    rw [←Dm]
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp win)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T pos
    change ENNReal.ofReal (∫u in -T..T,D u)≤_
    rw [intervalIntegral.integral_of_le (neg_le_self pos)]
    exact measured_lower_window qp qz cp pos iG nG ID nD (ae_restrict_of_ae lim)
  have gV:Tendsto (fun n=>∫ω,G n ω) atTop (𝓝 V) := by
    apply tendsto_order.mpr
    refine ⟨lower_from_liminf (fun n=>integral_nonneg (nG n)) lower,?_⟩
    intro t h; filter_upwards [total.eventually_lt_const h] with n k
    exact (integral_mono (iG n) (If n) (fun _=>min_le_left ..)).trans_lt k
  have T:=((total.add_const V).sub (gV.const_mul 2))
  rw [show V+V-2*V=0 by ring] at T
  apply T.congr; intro n
  have E (ω:ℝ) : |F n ω-P n ω|=F n ω+P n ω-2*G n ω := by
    rcases le_total (F n ω) (P n ω) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),show G n ω=F n ω from min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),show G n ω=P n ω from min_eq_right h]; ring
  change (∫ω,F n ω)+V-2*(∫ω,G n ω)=∫ω,|F n ω-P n ω|
  have ip : Integrable (fun ω=>F n ω+P n ω) := (If n).add (iP n)
  simp_rw [E]; rw [integral_sub ip ((iG n).const_mul 2),integral_add (If n) (iP n),
    integral_const_mul,mP]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
