import AdS4CFT3.ThermalHairPolarPhysicalAxis

/-!
# Extract exactly the EF regularity and BF data used by the flux theorem

Rather than supplying an unspecified advanced extension, take the six
actual divided stationary fields and the derivative of the geometrically
defined advanced area. All singular denominators are confined to the
open exterior and the optical phase is never assumed to converge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

def unwrap (r s z h : ℂ) (w : Cell) (b : ℂ) : Advanced :=
  ⟨w 2/h,w 3/h,(w 1-w 0)/(h*s),(w 4/(h*r^2)-z*w 3/h)/s,s*w 0/h,b⟩

theorem stationary_unwrap {r s h : ℂ} (rn : r≠0) (sn : s≠0) (hn : h≠0) (z : ℂ) (w : Cell) (b : ℂ) :
    stationary r s z h (unwrap r s z h w b)=w := by
  funext i;fin_cases i <;> dsimp [stationary,unwrap,pack] <;> field_simp [rn,sn,hn] <;> ring

def advancedPath (s phase : ℝ→ℂ) (z : ℂ) (w : ℝ→Cell) (r : ℝ) :=
  unwrap r (s r) z (phase r) (w r) (deriv (fun r=>w r 2/phase r) r)

theorem optical_size_jet {r : ℝ} {s z h cp : ℂ} {phase : ℝ→ℂ} {w : ℝ→Cell}
    (hn : phase r≠0) (sn : s≠0) (jh : HasDerivAt phase (z/s*phase r) r) (jw : HasDerivAt (fun r=>w r 2) cp r) :
    cp=sizeNormal s z (phase r) (unwrap r s z (phase r) (w r) (deriv (fun t=>w t 2/phase t) r)) := by
  have j:deriv (fun t=>w t 2/phase t) r=(cp*phase r-w r 2*(z/s*phase r))/(phase r)^2:=(jw.fun_div jh hn).deriv
  rw [j];dsimp [sizeNormal,unwrap];field_simp [hn,sn] <;> ring

theorem from_actual_ingoing_chart {R : ℝ} {d s Z p b mass phase : ℝ→ℂ} {γ lam z : ℂ} {w : ℝ→Cell}
    (G : Background R d s Z p b) (W : OnShell R d s Z p b mass γ lam z w)
    (hn : ∀r,R<r → phase r≠0) (optical : ∀r,R<r → HasDerivAt phase (z/s r*phase r) r)
    {c v Y u X B : ℂ}
    (hc : Tendsto (fun r=>w r 2/phase r) (𝓝[>]R) (𝓝 c))
    (hv : Tendsto (fun r=>w r 3/phase r) (𝓝[>]R) (𝓝 v))
    (hy : Tendsto (fun r=>(w r 1-w r 0)/(phase r*s r)) (𝓝[>]R) (𝓝 Y))
    (hu : Tendsto (fun r : ℝ=>(w r 4/(phase r*(r:ℂ)^2)-z*w r 3/phase r)/s r) (𝓝[>]R) (𝓝 u))
    (hx : Tendsto (fun r=>s r*w r 0/phase r) (𝓝[>]R) (𝓝 X))
    (hb : Tendsto (deriv (fun r=>w r 2/phase r)) (𝓝[>]R) (𝓝 B)) :
    Ingoing R d s Z p γ lam z w phase (advancedPath s phase z w) ⟨c,v,Y,u,X,B⟩ := by
  constructor
  · apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · exact hc
    · exact hv
    · exact hy
    · exact hu
    · exact hx
    · exact hb
  · filter_upwards [self_mem_nhdsWithin] with r e using hn r e
  · filter_upwards [self_mem_nhdsWithin] with r e
    exact (stationary_unwrap (Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne') (G.positiveSpeed r e) (hn r e) z (w r) _).symm
  · filter_upwards [self_mem_nhdsWithin] with r e
    exact optical_size_jet (h:=0) (hn r e) (G.positiveSpeed r e) (optical r e) (W.wave r e 2)

theorem physical_clock_jet {r : ℝ} {s : ℝ→ℝ} {τ : ℝ→ℝ} (z : ℂ) (j : HasDerivAt τ ((s r)⁻¹) r) :
    HasDerivAt (fun t=>Complex.exp (z*(τ t:ℂ))) (z/(s r:ℂ)*Complex.exp (z*(τ r:ℂ))) r := by
  apply ((j.ofReal_comp.const_mul z).cexp).congr_deriv
  simp [div_eq_mul_inv];ring

theorem from_strong_BF {R : ℝ} {d s Z p b mass log weight : ℝ→ℂ} {γ lam z α β : ℂ} {w : ℝ→Cell}
    (G : Background R d s Z p b) (W : OnShell R d s Z p b mass γ lam z w)
    (u : Tendsto (fun r=>weight r*w r 3-log r*α) atTop (𝓝 β))
    (v : Tendsto (fun r : ℝ=>log r*(weight r*((3/2)*w r 3+(r:ℂ)*deriv (fun t=>w t 3) r)-α)) atTop (𝓝 0)) :
    BFPacket log weight s w α β := by
  refine ⟨u,v.congr' ?_⟩
  filter_upwards [eventually_gt_atTop R] with r e
  have j:deriv (fun t=>w t 3) r=w r 4/((r:ℂ)^2*s r):=(W.wave r e 3).deriv
  rw [j];field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne',G.positiveSpeed r e] <;> ring

theorem BFPacket.unscaled_decay {log weight s : ℝ→ℂ} (L : Scale log weight) {w : ℝ→Cell} {α β : ℂ}
    (M : BFPacket log weight s w α β)
    (q : Tendsto (fun r : ℝ=>(r:ℂ)*log r/weight r) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0) := by
  apply (show Tendsto (fun r=>fieldX weight w r/log r*((r:ℂ)*log r/weight r)) atTop (𝓝 0) by
    simpa only [mul_zero] using (M.scaled L).mul q).congr'
  filter_upwards [L.nonzero,L.square,eventually_ne_atTop (0:ℝ)] with r rn eq rp
  have wn:weight r≠0:=by
    intro f;rw [f,zero_pow (by decide : 2≠0)] at eq
    exact (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr rp)) eq.symm
  dsimp [fieldX];field_simp [rn,wn]

#print axioms from_actual_ingoing_chart
#print axioms from_strong_BF
end AdS4CFT3.Scalar.Thermal.Polar.Flux
