import AdS4CFT3.ThermalHairPolarAbelTransport
import AdS4CFT3.ThermalHairPolarSpectralPhysicalMatching

/-!
# Actual five-column transfer has a nonzero renormalized determinant

Here the columns are not hypothetical test solutions: each is the
previously constructed global Cauchy solution for a specified ordinary
initial vector. The calculation works for any five initially independent
vectors. It is independent of horizon boundary conditions and does not
preclude the two-source determinant of incoming modes from vanishing.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex FiniteTransfer Window Matrix
open scoped Topology

theorem ray_continuous_right {a : ℝ} (G : RayGeometry a) (γ lam z : ℂ) (v : Cell) :
    ContinuousWithinAt (G.solution γ lam z v) (Ici a) a := by
  let b:=a+1
  have ab:a<b:=lt_add_one _
  let w:=G.chosen ab.le γ lam z v
  have k:∀r : ℝ,∀h : r∈Icc a b, G.solution γ lam z v r=extRad ab.le w r:=fun r h=>
    (G.box_value ab.le γ lam z v ⟨r,h⟩).trans (extRad_at w h).symm
  have ea:a∈Icc a b:=⟨le_rfl,ab.le⟩
  apply (extRad_cont ab.le w).continuousAt.continuousWithinAt.congr_of_eventuallyEq
  · have inside : ∀ᶠ r in 𝓝[Ici a] a,r<b:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ab)
    filter_upwards [self_mem_nhdsWithin,inside] with r u l using k r ⟨u,l.le⟩
  · exact k a ea

def frames {a : ℝ} (G : RayGeometry a) (γ lam z : ℂ) (v : Fin 5→Cell) (r : ℝ) : Five :=
  fun i k=>G.solution γ lam z (v k) r i

theorem ray_rate {a g : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g) (γ z : ℂ) :
    ContinuousOn (rate d s Z p γ z) (Ici a) := by
  rw [continuousOn_iff_continuous_restrict]
  have r:Continuous (fun x : Ici a=>(x.val:ℂ)):=Complex.continuous_ofReal.comp continuous_subtypeVal
  have rn (x : Ici a) : (x.val:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (H.chart.positive.trans_le x.2).ne'
  have d:=H.chart.lapse.continuous;have s₁:=H.chart.speed.continuous;have z₁:=H.chart.redshift.continuous;have p₁:=H.chart.slope.continuous
  have sr (x : Ici a):H.chart.speed x≠0:=H.chart.speedNZ x
  have zr (x : Ici a):H.chart.redshift x≠0:=H.chart.redshiftNZ x
  have r2 (x : Ici a):(x.val:ℂ)^2≠0:=pow_ne_zero _ (rn x)
  have k:Continuous (fun x : Ici a=>3/(x.val:ℂ)+traceLoad x.val (H.chart.lapse x) (H.chart.speed x)
      (H.chart.redshift x) (H.chart.slope x) γ z):=by
    dsimp only [traceLoad];fun_prop (disch:=assumption)
  apply k.congr
  intro x;obtain ⟨d',s',Z',p',-, -⟩:=H.realRows x
  simp only [rate,Set.restrict_apply,d',s',Z',p']

theorem volume_continuity {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ℝ→Matrix ι ι ℂ} {a : ℝ}
    (c : ContinuousWithinAt Y (Ici a) a) : ContinuousWithinAt (fun r : ℝ=>(r:ℂ)^3*(Y r).det) (Ici a) a :=by
  have d:Continuous (Matrix.det : Matrix ι ι ℂ→ℂ):=continuous_id.matrix_det
  exact (Complex.continuous_ofReal.continuousAt.pow 3).continuousWithinAt.mul (d.continuousAt.comp_continuousWithinAt c)

theorem nonzero_five_wave_volume {a g : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (F : GeometricRates d s Z φ p) (γ lam z : ℂ) {v : Fin 5→Cell}
    (indep : (Matrix.of (fun i k=>v k i):Five).det≠0) :
    ∃K : ℂ,K≠0 ∧ Tendsto (fun r : ℝ=>(r:ℂ)^3*(frames H.chart γ lam z v r).det) atTop (𝓝 K) := by
  let G:=H.chart;let Y:=frames G γ lam z v
  have i0:Y a=Matrix.of (fun i k=>v k i):=by
    ext i k;exact congrFun (G.cauchy γ lam z (v k)).1 i
  have C:ContinuousWithinAt Y (Ici a) a:=by
    apply continuousWithinAt_pi.mpr;intro i;apply continuousWithinAt_pi.mpr;intro k
    exact (continuous_apply i).continuousAt.comp_continuousWithinAt (ray_continuous_right G γ lam z (v k))
  have c:ContinuousWithinAt (fun r : ℝ=>(r:ℂ)^3*(Y r).det) (Ici a) a :=
    volume_continuity C
  have Q:=ray_rate H γ z
  have init:(a:ℂ)^3*(Y a).det≠0:=by rw [i0];exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr G.positive.ne')) indep
  apply nonzero_terminal Q c _ (rate_tail F γ z Q) init
  intro r h;apply renormalized_jet (G.positive.trans h)
  apply physical_determinant_jet (Y:=Y) (Complex.ofReal_ne_zero.mpr (G.positive.trans h).ne') (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) (quarticHessian g (φ r)) γ lam z
  intro i k
  have j:=hasDerivAt_pi.mp ((G.cauchy γ lam z (v k)).2 r h) i
  obtain ⟨d',s',Z',p',b',m'⟩:=H.realRows ⟨r,h.le⟩
  dsimp only [G] at j
  simpa only [Y,frames,G,RayGeometry.row,d',s',Z',p',b',m'] using j

#print axioms nonzero_five_wave_volume
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
