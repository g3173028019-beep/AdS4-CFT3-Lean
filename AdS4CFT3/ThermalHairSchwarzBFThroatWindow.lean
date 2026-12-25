import AdS4CFT3.ThermalHairSchwarzBFThroatTrial

/-!
# A negative BF trial on the actual near-extremal exterior

The rescaled extremal logarithmic shell converges continuously, as an
integral on a fixed unit interval, to the exactly computed Hardy trial.
First choose its thickness, then freeze the shell. Its action depends
continuously on the *physical* Schwarzschild radius even away from
extremality, so the same trial is negative on a genuine open interval
of strictly positive temperatures and stays strictly outside the horizon.
No normal-form potential is extrapolated across either limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Throat
open Set Filter Real MeasureTheory
open scoped Topology Interval

def scale (q L s : ℝ) :=q^2*Real.exp (L*s)
def radialPoint (e q L s : ℝ):=e+scale q L s
def shellPotential (R lam r : ℝ):=effective R lam r/r^3
def actionCut (R e lam q L s : ℝ) :=
  let x:=scale q L s;let r:=radialPoint e q L s
  flat (f R r/(r*x^2)) (shellPotential R lam r) L s
def extremalCut (e lam q L s : ℝ) :=
  let r:=radialPoint e q L s
  flat ((r+2*e)/r^2) (shellPotential e lam r) L s
def action (R e lam q L : ℝ):=∫s in (0:ℝ)..1,actionCut R e lam q L s
def regularized (e lam q L : ℝ):=∫s in (0:ℝ)..1,extremalCut e lam q L s

theorem scale_pos {q : ℝ} (n : q≠0) (L s : ℝ) : 0<scale q L s:=
  mul_pos (sq_pos_of_ne_zero n) (Real.exp_pos _)

theorem radial_pos {e : ℝ} (ep : 0<e) (q L s : ℝ) : 0<radialPoint e q L s:=
  add_pos_of_pos_of_nonneg ep (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

theorem normalize_cut {e q : ℝ} (ep : 0<e) (n : q≠0) (crit : 3*e^2=1) (lam L s : ℝ) :
    actionCut e e lam q L s=extremalCut e lam q L s :=by
  let r:=radialPoint e q L s;let x:=scale q L s
  have rp:0<r:=radial_pos ep q L s;have xp:0<x:=scale_pos n L s
  have er:r-e=x:=by dsimp [r,x,radialPoint];ring
  have j:f e r/(r*x^2)=(r+2*e)/r^2:=by rw [extremal_speed crit rp.ne',er];field_simp [xp.ne',rp.ne'] <;> ring
  change flat (f e r/(r*x^2)) _ _ _=flat ((r+2*e)/r^2) _ _ _;rw [j]

theorem normalized_action {e q : ℝ} (ep : 0<e) (n : q≠0) (crit : 3*e^2=1) (lam L : ℝ) :
    action e e lam q L=regularized e lam q L:=intervalIntegral.integral_congr (fun s _=>normalize_cut ep n crit lam L s)

theorem at_extremal_edge {e : ℝ} (ep : 0<e) (crit : 3*e^2=1) (lam L : ℝ) :
    regularized e lam 0 L=∫s in (0:ℝ)..1,flat (1/e^3) ((lam-3/4)/e^3) L s :=by
  obtain ⟨h,k⟩:=extremal_horizon_potential ep crit lam
  apply intervalIntegral.integral_congr
  intro s _;simp [extremalCut,radialPoint,scale,shellPotential,h,k]

theorem continuous_potential {X : Type*} [TopologicalSpace X] {R r : X→ℝ} (hr : Continuous r) (hR : Continuous R) (n : ∀x,r x≠0) (lam : ℝ) :
    Continuous (fun x=>shellPotential (R x) lam (r x)) :=by
  have m:Continuous (fun x=>mass (R x)):=hR.mul ((hR.pow 2).sub continuous_const)
  exact (((continuous_const.add continuous_const).add ((continuous_const.mul m).div (continuous_const.mul hr) (fun x=>mul_ne_zero (by norm_num : (4:ℝ)≠0) (n x))))).div (hr.pow 3) (fun x=>pow_ne_zero 3 (n x))

theorem continuous_flat {X : Type*} [TopologicalSpace X] {K B s : X→ℝ} (k : Continuous K) (b : Continuous B) (h : Continuous s) (L : ℝ) :
    Continuous (fun x=>flat (K x) (B x) L (s x)):=by
  have j:Continuous (fun x=>gp (s x)):=by unfold gp;fun_prop
  have i:Continuous (fun x=>g (s x)):=by unfold g;fun_prop
  exact continuous_const.mul ((k.mul (((j.div_const L).sub (i.div_const 2)).pow 2)).add (b.mul (i.pow 2)))

theorem cold_limit_continuous {e : ℝ} (ep : 0<e) (lam L : ℝ) :
    Continuous (fun q=>regularized e lam q L) :=by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have p:Continuous (fun a : ℝ×ℝ=>radialPoint e a.1 L a.2):=by unfold radialPoint scale;fun_prop
  have n (a : ℝ×ℝ) : radialPoint e a.1 L a.2≠0:=(radial_pos ep a.1 L a.2).ne'
  exact continuous_flat ((p.add_const (2*e)).div (p.pow 2) (fun x=>pow_ne_zero 2 (n x))) (continuous_potential p continuous_const n lam) continuous_snd L

theorem radius_continuous {e q : ℝ} (ep : 0<e) (qn : q≠0) (lam L : ℝ) :
    Continuous (fun R=>action R e lam q L) :=by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have p:Continuous (fun a : ℝ×ℝ=>radialPoint e q L a.2):=by unfold radialPoint scale;fun_prop
  have x:Continuous (fun a : ℝ×ℝ=>scale q L a.2):=by unfold scale;fun_prop
  have n (a : ℝ×ℝ):radialPoint e q L a.2≠0:=(radial_pos ep q L a.2).ne'
  have j (a : ℝ×ℝ):scale q L a.2≠0:=(scale_pos qn L a.2).ne'
  have m:Continuous (fun a : ℝ×ℝ=>mass a.1):=continuous_fst.mul ((continuous_fst.pow 2).sub continuous_const)
  have f₀:Continuous (fun a : ℝ×ℝ=>f a.1 (radialPoint e q L a.2)):=((p.pow 2).sub continuous_const).sub (m.div p n)
  have K:=f₀.div (p.mul (x.pow 2)) (fun a=>mul_ne_zero (n a) (pow_ne_zero 2 (j a)))
  exact continuous_flat K (continuous_potential p continuous_fst n lam) continuous_snd L

theorem negative_exterior_window {e lam : ℝ} (ep : 0<e) (crit : 3*e^2=1) (below : lam<1/2) :
    ∃L q : ℝ,0<L ∧ 0<q ∧ action e e lam q L<0 ∧ ∀ᶠ R in 𝓝[>]e,
      1<3*R^2 ∧ action R e lam q L<0 ∧ ∀s∈Icc (0:ℝ) 1,R<radialPoint e q L s :=by
  obtain ⟨L,lp,t⟩:=subBF_test ep below
  rw [←at_extremal_edge ep crit] at t
  have V:∀ᶠ q in 𝓝[>](0:ℝ),regularized e lam q L<0:=
    ((cold_limit_continuous ep lam L).continuousAt.eventually (Iio_mem_nhds t)).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,h,qp⟩:=(V.and self_mem_nhdsWithin).exists
  have qp:0<q:=qp
  have eq:=normalized_action ep qp.ne' crit lam L
  have A:action e e lam q L<0:=eq.trans_lt h
  have B:∀ᶠ R in 𝓝[>] e,action R e lam q L<0:=
    ((radius_continuous ep qp.ne' lam L).continuousAt.eventually (Iio_mem_nhds A)).filter_mono nhdsWithin_le_nhds
  have b:e<e+q^2:=lt_add_of_pos_right e (sq_pos_of_pos qp)
  refine ⟨L,q,lp,qp,A,?_⟩
  have cut:∀ᶠ R in 𝓝[>] e,R<e+q^2:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds b)
  filter_upwards [self_mem_nhdsWithin,B,cut] with R eR u lim
  have eR:e<R:=eR
  refine ⟨by nlinarith [mul_pos (sub_pos.mpr eR) (show 0<R+e by linarith)],u,?_⟩
  intro s hs
  apply lim.trans_le
  have k:1≤Real.exp (L*s):=Real.one_le_exp (mul_nonneg lp.le hs.1)
  dsimp [radialPoint,scale];nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr k)]

#print axioms normalized_action
#print axioms negative_exterior_window
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Throat
