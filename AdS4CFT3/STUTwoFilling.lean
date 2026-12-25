import AdS4CFT3.STUTwoMass
/-! # Two independent dimensionless masses in the regular supersymmetric filling
Both real sources or a real plus a subcritical imaginary source. This
calculates the action of an explicit stationary point, not its dominance. -/
noncomputable section
namespace AdS4CFT3.STU.Two
open Real Filter Set
open scoped Topology
def data (m n:ℂ) (a b:ℝ):Triple:=amps (U m n a b) (V m n a b)
def Meets (m n:ℂ) (a b:ℝ):Prop:=
  let p:=pval a b;let c:=data m n a b
  (-1<p ∧ p≤0) ∧ tri c=(p:ℂ) ∧
  (∀ (r : ℝ), (0 < r) → (r < 1) →
    ((∀i,HasDerivAt (fun t:ℝ=>field c p t i) (c i*(fp p r:ℝ)) r ∧
         HasDerivAt (fun t:ℝ=>field (dual c) p t i) (dual c i*(fp p r:ℝ)) r) ∧
      @radialBPS 0 r (slope p (r^2)) (r^2*warp p (r^2)) (field c p r) (field (dual c) p r)
        (scal c (fp p r)) (scal (dual c) (fp p r)))) ∧
  (∀ (x : E4), (‖x‖ < 1) → (0 < warp p (‖x‖^2))) ∧
  boundaryCharge p c= ![Complex.I*(m+n)/4,Complex.I*(m-n)/4,0] ∧
  Tendsto (regulated p c) (𝓝[>] 0) (𝓝 ((a*b:ℝ):ℂ))
theorem filling {m n:ℂ} {a b:ℝ} (ha:0<a) (hb:0<b)
    (hm:(a:ℂ)^2=1+m^2) (hn:(b:ℂ)^2=1+n^2) : Meets m n a b := by
  have h:=inverse ha hb hm hn
  have d:=domain ha hb
  have hp:tri (data m n a b)=(pval a b:ℂ):=by
    rw [data,amps_product,h.1];simp [pval]
  have hc:=amplitudes_action ha hb hm h.1 h.2.1
  refine ⟨d.2,hp,fun r hr hr'=>family_bps hp d.2.1 d.2.2 hr hr',(ball_smooth d.2.1 d.2.2).2.2.1,
    charges d.1 h.1 h.2.1 h.2.2,?_⟩
  simpa only [data,hc] using family_regulated d.2.1 d.2.2 (data m n a b)
theorem two_real (m n:ℝ):Meets m n (sqrt (1+m^2)) (sqrt (1+n^2)) := by
  apply filling (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr (by positivity))
  · exact_mod_cast sq_sqrt (show 0≤1+m^2 by positivity)
  · exact_mod_cast sq_sqrt (show 0≤1+n^2 by positivity)
theorem mixed (m:ℝ) {w:ℝ} (hw:|w|<1):Meets m (Complex.I*w) (sqrt (1+m^2)) (sqrt (1-w^2)) := by
  have hh:|w|^2<1:=pow_lt_one₀ (abs_nonneg _) hw (by decide);rw [sq_abs] at hh
  have h:0<1-w^2:=by linarith
  apply filling (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr h)
  · exact_mod_cast sq_sqrt (show 0≤1+m^2 by positivity)
  · rw [mul_pow,Complex.I_sq,neg_one_mul,←sub_eq_add_neg];exact_mod_cast sq_sqrt h.le
theorem mixed_cutoff (m:ℝ) {w:ℝ} (hw:|w|<1):
    let a:=sqrt (1+m^2);let b:=sqrt (1-w^2)
    Tendsto (regulated (pval a b) (data m (Complex.I*w) a b)) (𝓝[>] 0) (𝓝 ((a*b:ℝ):ℂ)):=
  (mixed m hw).2.2.2.2.2
end AdS4CFT3.STU.Two
