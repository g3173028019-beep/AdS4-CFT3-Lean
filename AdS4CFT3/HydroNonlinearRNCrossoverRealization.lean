import AdS4CFT3.HydroNonlinearRNCrossoverTemperature

/-!
# Every finite near-extremal crossover amplitude is realized by actual fronts

A regularized path keeps the incoming horizon charged and *strictly*
nonextremal for every index, even if λ=0 or the early h's are large.
Existence of the downstream entropy-producing solution is then applied
pointwise. The upstream and downstream temperature exponents are
consequences, not assumptions on the outgoing reservoir.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def pathLift (a h : ℝ) := (a+h)*h^3/3
def incomingPath (a h : ℝ) := Real.sqrt (3/(1+pathLift a h))

theorem path_hot {a h : ℝ} (ap : 0≤a) (hp : 0<h) :
    0 < incomingPath a h ∧ incomingPath a h^2<3 := by
  have d:0<pathLift a h := by unfold pathLift; positivity
  have p:0<1+pathLift a h := by linarith
  constructor
  · exact Real.sqrt_pos.mpr (div_pos (by norm_num) p)
  · unfold incomingPath; rw [Real.sq_sqrt (by positivity),div_lt_iff₀ p]; linarith

theorem path_limit {a : ℝ} {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n=>incomingPath a (h n)) atTop (𝓝 (Real.sqrt 3)) := by
  have K:=((ht.const_add a).mul (ht.pow 3)).div_const 3
  have d:Tendsto (fun n=>pathLift a (h n)) atTop (𝓝 0) := by simpa [pathLift] using K
  have t:=(tendsto_const_nhds (x:=(3:ℝ))).div (d.const_add 1) (by norm_num)
  simpa [incomingPath] using t.sqrt

theorem tuned_gap {a : ℝ} (ap : 0≤a) {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0)) (hp : ∀n,0<h n) :
    Tendsto (fun n=>chargeGap (incomingPath a (h n))/h n^3) atTop (𝓝 a) := by
  have d:Tendsto (fun n=>pathLift a (h n)) atTop (𝓝 0) := by
    simpa [pathLift] using ((ht.const_add a).mul (ht.pow 3)).div_const 3
  have t:=(ht.const_add a).div (d.const_add 1) (by norm_num)
  simp only [add_zero,div_one] at t; apply t.congr; intro n
  have H:=hp n
  have D:0<pathLift a (h n) := by unfold pathLift; positivity
  have den:0<1+pathLift a (h n) := by linarith
  change (a+h n)/(1+pathLift a (h n))=_
  unfold chargeGap incomingPath
  rw [Real.sq_sqrt (div_nonneg (by norm_num) den.le)]
  field_simp [den.ne',H.ne']; unfold pathLift; ring

theorem every_crossover_realized {a r K L : ℝ} (ap : 0≤a) (rp : 0<r)
    (k : K≠0) (l : L≠0) {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0)) (hp : ∀n,0<h n) :
    let Q:=fun n=>incomingPath a (h n)
    let Hot:=fun n=>(path_hot ap (hp n)).2
    ∃ (P R : ℕ → ℝ) (J : ∀n,JumpSolution (Q n) r (1+h n^2) (P n) (R n)),
      (∀n, P n<Q n ∧ r<R n) ∧
      Tendsto (fun n=>chargeGap (P n)/h n^3) atTop (𝓝 (Real.sqrt (a^2+16/9))) ∧
      Tendsto (fun n=>(temperatureReading L (dimensionalAxis (J n).subextremal (R n) L)^2-
        temperatureReading K (dimensionalAxis (Hot n) r K)^2)/h n^6) atTop (𝓝 (r^2/(9*Real.pi^2))) := by
  dsimp only
  have w:=fun n=>path_hot ap (hp n)
  have z:=fun n=>lt_add_of_pos_right (1:ℝ) (sq_pos_of_pos (hp n))
  have S:=fun n=>exact_compression (w n).1 rp (w n).2 (z n)
  choose P R pq rr J using S
  have e:=fun n=>(composition_of_jump rp (z n) (J n)).2
  refine ⟨P,R,J,fun n=>⟨pq n,rr n⟩,?_,?_⟩
  · exact crossover_amplitude (path_limit ht) ht hp (fun n=>(J n).positive_charge)
      (fun n=>(J n).subextremal) e (tuned_gap ap ht hp)
  · exact crossover_thermometer (path_limit ht) tendsto_const_nhds rp ht hp
      (fun n=>(w n).1) (fun _=>rp) (fun n=>(w n).2) k l J (tuned_gap ap ht hp)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
