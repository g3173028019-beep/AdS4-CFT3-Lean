import AdS4CFT3.HydroNonlinearRNNearExtremalCompression
import AdS4CFT3.HydroNonlinearRNShockSpectroscopy

/-!
# Surface gravity and measured temperature across the weak-front crossover

Our limiting statement uses two sequences of positive-temperature
reservoirs. The pressure ratio is 1+h², h→0 through positive values.
If upstream 3−Q² scales as λh³, the actual downstream 3−Q'² scales
as sqrt(λ²+16/9)h³. Equal asymptotic radius therefore translates the
jump into a universal excess *squared temperature* measured on the
linear spectra of the two separate equilibria. No spectrum evaluated
at an exactly extremal black brane is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem crossover_amplitude {Q P h : ℕ → ℝ} {a : ℝ}
    (qt : Tendsto Q atTop (𝓝 (Real.sqrt 3))) (ht : Tendsto h atTop (𝓝 0)) (hp : ∀n,0<h n)
    (pp : ∀n,0<P n) (hot : ∀n,P n^2<3)
    (e : ∀n,horizonComposition (P n)=horizonComposition (Q n)*compositionLoss (1+h n^2))
    (up : Tendsto (fun n=>chargeGap (Q n)/h n^3) atTop (𝓝 a)) :
    Tendsto (fun n=>chargeGap (P n)/h n^3) atTop (𝓝 (Real.sqrt (a^2+16/9))) := by
  have zt:Tendsto (fun n=>1+h n^2) atTop (𝓝 1) := by simpa using (ht.pow 2).const_add 1
  have zp:∀n,1<1+h n^2 := fun n=>lt_add_of_pos_right _ (sq_pos_of_pos (hp n))
  have c:(fun n=>(chargeGap (Q n)/h n^3)^2)=(fun n=>chargeGap (Q n)^2/(1+h n^2-1)^3) := by
    funext n; ring
  have A:=up.pow 2; change Tendsto (fun n=>(chargeGap (Q n)/h n^3)^2) atTop _ at A
  rw [c] at A
  have B:=(crossover_squared qt zt zp pp hot e A).sqrt
  apply B.congr; intro n
  change Real.sqrt (chargeGap (P n)^2/(1+h n^2-1)^3)=_
  rw [show chargeGap (P n)^2/(1+h n^2-1)^3=(chargeGap (P n)/h n^3)^2 by ring]
  apply Real.sqrt_sq; exact div_nonneg (sub_nonneg.mpr (hot n).le) (pow_nonneg (hp n).le _)

theorem downstream_radius_recovers {Q P r R z : ℕ → ℝ} {r₀ : ℝ}
    (qt : Tendsto Q atTop (𝓝 (Real.sqrt 3))) (rt : Tendsto r atTop (𝓝 r₀)) (rpos : 0<r₀)
    (rp : ∀n,0<r n) (Rp : ∀n,0<R n) (pt : Tendsto P atTop (𝓝 (Real.sqrt 3)))
    (zt : Tendsto z atTop (𝓝 1)) (zp : ∀n,0<z n)
    (pressure : ∀n,RN.pressure (P n) (R n)=z n*RN.pressure (Q n) (r n)) :
    Tendsto R atTop (𝓝 r₀) := by
  have hp:0<RN.pressure (Real.sqrt 3) r₀ := by unfold RN.pressure; positivity
  have u:Tendsto (fun n=>z n*RN.pressure (Q n) (r n)) atTop (𝓝 (RN.pressure (Real.sqrt 3) r₀)) := by
    simpa [RN.pressure] using zt.mul (((qt.pow 2).const_add 1).mul (rt.pow 3))
  have f:ContinuousAt (fun x:ℝ×ℝ=>pressureRadius x.1 x.2) (Real.sqrt 3,RN.pressure (Real.sqrt 3) r₀) := by
    unfold pressureRadius; fun_prop (disch:=first | positivity | exact hp.ne')
  have T:=f.tendsto.comp (pt.prodMk_nhds u)
  have v:=radius_from_pressure rpos hp (Real.sqrt 3) rfl
  rw [←v] at T
  apply T.congr; intro n
  apply Eq.symm; apply radius_from_pressure (Rp n) _ _ (pressure n)
  exact mul_pos (zp n) (by unfold RN.pressure; have :=rp n; positivity)

theorem crossover_thermometer {Q P r R h : ℕ → ℝ} {a r₀ K L : ℝ}
    (qt : Tendsto Q atTop (𝓝 (Real.sqrt 3))) (rt : Tendsto r atTop (𝓝 r₀)) (rpos : 0<r₀)
    (ht : Tendsto h atTop (𝓝 0)) (hp : ∀n,0<h n) (qp : ∀n,0<Q n) (rp : ∀n,0<r n)
    (hot : ∀n,Q n^2<3) (k : K≠0) (l : L≠0)
    (J : ∀n,JumpSolution (Q n) (r n) (1+h n^2) (P n) (R n))
    (up : Tendsto (fun n=>chargeGap (Q n)/h n^3) atTop (𝓝 a)) :
    Tendsto (fun n=>(temperatureReading L (dimensionalAxis (J n).subextremal (R n) L)^2-
      temperatureReading K (dimensionalAxis (hot n) (r n) K)^2)/h n^6) atTop (𝓝 (r₀^2/(9*Real.pi^2))) := by
  have zt:Tendsto (fun n=>1+h n^2) atTop (𝓝 1) := by simpa using (ht.pow 2).const_add 1
  have zp:∀n,1<1+h n^2 := fun n=>lt_add_of_pos_right _ (sq_pos_of_pos (hp n))
  have pp:=fun n=>(J n).positive_charge
  have Hot:=fun n=>(J n).subextremal
  have Rp:=fun n=>(J n).positive_radius
  have e:=fun n=>(composition_of_jump (rp n) (zp n) (J n)).2
  have pt:=near_extremal_recovery qt zt pp Hot e
  have Rt:=downstream_radius_recovers qt rt rpos rp Rp pt zt (fun n=>zero_lt_one.trans (zp n)) (fun n=>(J n).pressure_ratio)
  have A:=(rt.mul up).div_const (4*Real.pi)
  have B:=(Rt.mul (crossover_amplitude qt ht hp pp Hot e up)).div_const (4*Real.pi)
  have T:=(B.pow 2).sub (A.pow 2)
  have val:(r₀*Real.sqrt (a^2+16/9)/(4*Real.pi))^2-(r₀*a/(4*Real.pi))^2=r₀^2/(9*Real.pi^2) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]; ring
  rw [val] at T; apply T.congr; intro n
  rw [temperature_readback (qp n) (rp n) (hot n) k,temperature_readback (pp n) (Rp n) (Hot n) l]
  change (R n*(chargeGap (P n)/h n^3)/(4*Real.pi))^2-(r n*(chargeGap (Q n)/h n^3)/(4*Real.pi))^2=_
  unfold RN.horizonTemp chargeGap; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
