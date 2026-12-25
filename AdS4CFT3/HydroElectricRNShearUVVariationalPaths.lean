import AdS4CFT3.HydroElectricRNShearUVCalibration
/-!
# The genuine finite-cutoff Euclidean variational class

Use finite concatenations of C¹ real radial profiles with matching
values (not artificially matching derivatives). At the horizon impose a
vanishing endpoint and require finite weighted action. On a subinterval
every differentiable test flux gives a dual lower bound *for every*
admissible profile. This is what makes the vacuum comparison a bound on
the true variational value rather than an evaluation on a guessed wave.
-/
noncomputable section
set_option maxHeartbeats 295000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def density (a k:ℝ) (Y D:ℝ→ℝ) (x:ℝ):ℝ:=energy (Tensor.black a x) k x (Y x) (D x)
def costate (a k:ℝ) (P Q:ℝ→ℝ) (x:ℝ):ℝ:=dual (Tensor.black a x) k x (P x) (Q x)

structure Piece (a k l u:ℝ) where
  y : ℝ→ℝ
  d : ℝ→ℝ
  cy : ContinuousOn y (Icc l u)
  cd : ContinuousOn d (Icc l u)
  slope : ∀x∈Ioo l u,HasDerivAt y (d x) x
  finite : IntervalIntegrable (density a k y d) volume l u

inductive Chain (a k:ℝ) : ℝ→ℝ→ℝ→ℝ→ℝ→Prop where
  | single {l u:ℝ} (ord:l≤u) (p:Piece a k l u):
      Chain a k l (p.y l) u (p.y u) (∫x in l..u,density a k p.y p.d x)
  | glue {l b u yl yb yu e g:ℝ}:
      Chain a k l yl b yb e→Chain a k b yb u yu g→Chain a k l yl u yu (e+g)

theorem Chain.ordered {a k l u v w E:ℝ} (p:Chain a k l v u w E):l≤u:=by
  induction p with
  | single h _=>exact h
  | glue _ _ ih₁ ih₂=>exact ih₁.trans ih₂

theorem Chain.positive {a k l u v w E:ℝ} (p:Chain a k l v u w E)
    (fp:∀x∈Ioo l u,0≤Tensor.black a x):0≤E:=by
  induction p with
  | @single l u h f=>
    have z: (∫x in l..u,(0:ℝ))≤(∫x in l..u,density a k f.y f.d x):=by
      apply intervalIntegral.integral_mono_on_of_le_Ioo h intervalIntegrable_const f.finite
      intro x hx;have F:=fp x hx;unfold density energy;positivity
    simpa using z
  | @glue l b u yl yb yu e g p q ih₁ ih₂=>
    apply add_nonneg
    · apply ih₁;intro x hx;exact fp x ⟨hx.1,hx.2.trans_le q.ordered⟩
    · apply ih₂;intro x hx;exact fp x ⟨p.ordered.trans_lt hx.1,hx.2⟩

structure Calibration (a k L U:ℝ) where
  p : ℝ→ℝ
  q : ℝ→ℝ
  continuous : ContinuousOn p (Icc L U)
  continuousSlope : ContinuousOn q (Icc L U)
  derivative : ∀x∈Ioo L U,HasDerivAt p (q x) x
  admissible : ∀x∈Ioo L U,0<Tensor.black a x ∧ 0<x
  continuousCost : ContinuousOn (costate a k p q) (Icc L U)

theorem calibration_on_chain {a k L U l u v w E:ℝ} (kp:0<k) (C:Calibration a k L U)
    (path:Chain a k l v u w E) (hl:L≤l) (hu:u≤U):
    2*(C.p u*w-C.p l*v)-(∫x in l..u,costate a k C.p C.q x)≤E:=by
  induction path with
  | @single l u ord g=>
    have inc:=Icc_subset_Icc hl hu
    have p:=C.continuous.mono inc;have q:=C.continuousSlope.mono inc
    let h:=fun x=>C.q x*g.y x+C.p x*g.d x
    have hi:IntervalIntegrable h volume l u:=((q.mul g.cy).add (p.mul g.cd)).intervalIntegrable_of_Icc ord
    have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ord (p.mul g.cy)
      (fun x hx=>(C.derivative x ⟨hl.trans_lt hx.1,hx.2.trans_le hu⟩).fun_mul (g.slope x hx)) hi
    have ci:IntervalIntegrable (costate a k C.p C.q) volume l u:=(C.continuousCost.mono inc).intervalIntegrable_of_Icc ord
    have l: (∫x in l..u,2*h x-costate a k C.p C.q x)≤(∫x in l..u,density a k g.y g.d x):=by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ord ((hi.const_mul 2).sub ci) g.finite
      intro x hx;have m:=C.admissible x ⟨hl.trans_lt hx.1,hx.2.trans_le hu⟩
      have b:=lower_calibration m.1 kp m.2 (g.y x) (g.d x) (C.p x) (C.q x)
      unfold h costate density;linear_combination (norm:=ring) b <;>norm_num
    rw [intervalIntegral.integral_sub (hi.const_mul 2) ci,intervalIntegral.integral_const_mul,F] at l
    exact l
  | @glue l b u yl yb yu e g p q ih₁ ih₂=>
    have a₁:=ih₁ hl (q.ordered.trans hu);have a₂:=ih₂ (hl.trans p.ordered) hu
    have x₁:IntervalIntegrable (costate a k C.p C.q) volume l b:=
      (C.continuousCost.mono (Icc_subset_Icc hl (q.ordered.trans hu))).intervalIntegrable_of_Icc p.ordered
    have x₂:IntervalIntegrable (costate a k C.p C.q) volume b u:=
      (C.continuousCost.mono (Icc_subset_Icc (hl.trans p.ordered) hu)).intervalIntegrable_of_Icc q.ordered
    rw [←intervalIntegral.integral_add_adjacent_intervals x₁ x₂]
    linarith only [a₁,a₂]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
