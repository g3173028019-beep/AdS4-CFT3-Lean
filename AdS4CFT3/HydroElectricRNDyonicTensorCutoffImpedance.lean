import AdS4CFT3.HydroElectricRNDyonicTensorAnalyticSource
/-!
# No exterior shear nodes and a strictly passive cutoff impedance

Monotonicity of Re[conj(zH)Π] protects every finite radial slice, not
only the conformal boundary. A horizon-normalized mode cannot vanish at
any finite r throughout the closed causal half-plane. For z≠0 the
running bare response −Π/(zH) has positive real part bounded below by
the horizon area divided by the cutoff strain squared. Hence the
logarithmic radial readout on each finite slice is genuinely holomorphic
in the open causal domain and not a formal Riccati chart with hidden nodes.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open CompactDC.SpinTwo

theorem ceiling {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (S:shell h n b z H) (I:ingoing h H) (hr:h<r):
    energy h n b z H r≤ -h^2*Complex.normSq (z*H h):=by
  apply ge_of_tendsto (horizon_energy hp z I)
  filter_upwards [Ioo_mem_nhdsGT hr] with a e using antitone hp hot causal S e.1 hr e.2.le

theorem field_ne {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (causal:z.re≤0) (hr:h<r):
    incoming hp hot z r≠0:=by
  obtain ⟨E,I,S,_⟩:=incoming_spec hp hot causal
  by_cases nz:z=0
  · subst z
    have flat:shell h n b 0 (fun _=>1):=by intro u _;simp [ef,differentiableAt_const,deriv_const]
    have fi:ingoing h (fun _=>1):=by
      refine ⟨continuousWithinAt_const,0,hasDerivWithinAt_const _ _ _,?_⟩
      have d:deriv (fun _:ℝ=>(1:ℂ))=fun _=>0:=by funext u;exact deriv_const u 1
      rw [d];exact tendsto_const_nhds
    exact (normalized_unique hp hot (by simp) S flat I fi E.horizon r hr).1 ▸ one_ne_zero
  · intro zero;have c:=ceiling hp hot causal S I hr
    unfold energy at c;rw [zero,mul_zero,E.horizon,mul_one] at c
    have z0:0<Complex.normSq z:=Complex.normSq_pos.mpr nz
    have d:dot 0 (flux h n b z (incoming hp hot z) r)=0:=by simp [dot]
    rw [d] at c;nlinarith only [c,mul_pos (sq_pos_of_pos hp) z0]

def running {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (r:ℝ) (z:ℂ):ℂ:=
  -flux h n b z (incoming hp hot z) r/(z*incoming hp hot z r)

theorem positive_real {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (causal:z.re≤0) (nz:z≠0) (hr:h<r):
    h^2/Complex.normSq (incoming hp hot z r)≤(running hp hot r z).re:=by
  obtain ⟨E,I,S,_⟩:=incoming_spec hp hot causal
  have f:=field_ne hp hot causal hr
  have c:=ceiling hp hot causal S I hr
  rw [E.horizon,mul_one] at c
  let Y:=incoming hp hot z r;let P:=flux h n b z (incoming hp hot z) r
  have d: (running hp hot r z).re= -dot (z*Y) P/Complex.normSq (z*Y):=by
    unfold running;rw [Complex.div_re];dsimp only [dot,Y,P]
    simp only [Complex.neg_re,Complex.neg_im];ring
  rw [d,Complex.normSq_mul]
  have p:0<Complex.normSq Y:=Complex.normSq_pos.mpr f
  have q:0<Complex.normSq z:=Complex.normSq_pos.mpr nz
  apply (div_le_div_iff₀ p (mul_pos q p)).mpr
  change dot (z*Y) P≤ -h^2*Complex.normSq z at c
  nlinarith only [mul_nonneg p.le (sub_nonneg.mpr c)]

theorem running_hol {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re<0) (hr:h<r):
    AnalyticAt ℂ (running hp hot r) z:=by
  have Y:=incoming_hol hp hot side hr.le
  have D:=AdS4CFT3.Scalar.Thermal.Jost.selected_slope_analytic (jost_background hp hot) 1
    (show 0<(-z).re by simpa using neg_pos.mpr side) hr
  have R:AnalyticAt ℂ (fun ζ=>deriv (incoming hp hot ζ) r) z:=D.comp analyticAt_id.neg
  have Z:AnalyticAt ℂ (fun ζ:ℂ=>ζ) z:=analyticAt_id
  have F:AnalyticAt ℂ (fun ζ=>flux h n b ζ (incoming hp hot ζ) r) z:=
    analyticAt_const.fun_mul ((analyticAt_const.fun_mul R).fun_sub (Z.fun_mul Y))
  have nz:z≠0:=by intro e;rw [e] at side;exact (lt_irrefl 0) side
  exact F.neg.fun_div (Z.fun_mul Y) (mul_ne_zero nz (field_ne hp hot side.le hr))

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
