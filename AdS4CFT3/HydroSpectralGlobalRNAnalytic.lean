import AdS4CFT3.HydroSpectralGlobalRNFrequencyGerm
import AdS4CFT3.HydroSpectralGlobalRNNoPoles

/-!
# Holomorphic local extensions of the physically reduced polar response

A radial inverse is taken only at an actual globally invertible center,
then continued by its analytic operator germ. The denominator of the
resulting boundary ratio is nonzero by the positive polar energy. Thus
causal analyticity is derived from the charged RN boundary problem; it
is not a general QFT postulate supplied to the bulk computation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN
open Mixed

def half : Set ℂ := {s | 0≤s.re}

def holomorphicTrace (f : ℂ → ℂ) : Prop := ∀ s ∈ half,
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ f =ᶠ[𝓝[half]s] g

theorem trace_differentiable {f : ℂ → ℂ} (hol : holomorphicTrace f) : DifferentiableOn ℂ f half := by
  intro s hs
  obtain ⟨g,G,e⟩:=hol s hs
  exact G.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq e (e.eq_of_nhdsWithin hs)

def dressed {a : ℝ} (ha : a<3) (k m : ℝ) (s : ℂ) :=
  if h : 0≤s.re then reducedMaster ha k m h else 0

theorem inverse_is_ring {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (D W : X) :
    Ring.inverse (1-green ha hs D W)=inverse ha hs D W := by
  apply ContinuousLinearMap.ext
  intro Y
  have e:=congrArg (fun t:X=>Ring.inverse ((1:End)-green ha hs D W) t) (initial_inverse ha hs D W Y)
  change (Ring.inverse (1-green ha hs D W)*(1-green ha hs D W)) (inverse ha hs D W Y)=_ at e
  rw [Ring.inverse_mul_cancel _ (original_unit ha hs D W)] at e
  exact e.symm

private theorem analytic_inverse {L : End} (h : IsUnit L) : AnalyticAt ℂ Ring.inverse L := by
  obtain ⟨u,e⟩:=h; rw [←e]; exact analyticAt_inverse (𝕜:=ℂ) (A:=End) u

/-- The coordinate in these two germs is the displacement from the
chosen physical center. Their agreement controls *every* nearby closed
half-plane frequency, not just a sparse set of test points. -/
theorem field_flux_germs {a : ℝ} (ha : a<3) (W : X) {s : ℂ} (hs : 0≤s.re) :
    ∃ Y T : ℂ → ℂ, AnalyticAt ℂ Y 0 ∧ AnalyticAt ℂ T 0 ∧
      ∀ z : ℂ, ‖z‖≤ComplexMode.radius a/2 → ∀ ht : 0≤(s+z).re,
      Y z=field ha ht W 0 ∧ T z=Kernel.flux a (s+z) (radial ha ht W) 0 := by
  let L:=fun z:ℂ=>(1:End)-(Jets.radialGerm ha hs 1 z).comp (JointGreen.mult W)
  let F:=fun z:ℂ=>Ring.inverse (L z) (1:X)
  let ev: X→L[ℂ]ℂ := ContinuousMap.evalCLM ℂ (DC.clip 0)
  obtain ⟨r,t⟩:=Jets.germ_analytic ha hs (1:X)
  have la : AnalyticAt ℂ L 0 := analyticAt_const.fun_sub (JointGreen.compA r analyticAt_const)
  have exactL (z:ℂ) (h:‖z‖≤ComplexMode.radius a/2) (ht:0≤(s+z).re) :
      L z=1-green ha ht 1 W := by unfold L green; rw [Jets.exact_radial ha hs h ht]
  have unit : IsUnit (L 0) := by
    have h : ‖(0:ℂ)‖≤ComplexMode.radius a/2 := by rw [norm_zero]; exact div_nonneg (ComplexMode.rad_pos ha).le (by norm_num)
    have ht : 0≤(s+0).re := by simpa
    rw [exactL 0 h ht]; exact original_unit ha ht 1 W
  have fa : AnalyticAt ℂ F 0 := JointGreen.appA ((analytic_inverse unit).comp la) analyticAt_const
  refine ⟨fun z=>ev (F z),fun z=>Jets.fluxGerm ha hs z (F z),
    (ev.analyticAt _).comp fa,JointGreen.appA t fa,?_⟩
  intro z b ht
  have f : F z=radial ha ht W := by
    unfold F radial; rw [exactL z b ht,inverse_is_ring]
  dsimp only; rw [f,Jets.exact_flux ha hs b ht]
  exact ⟨radial_field ha ht W (u:=0) (by norm_num),rfl⟩

private theorem master_arg {a : ℝ} (ha : a<3) (k m : ℝ) {s t : ℂ}
    (hs:0≤s.re) (ht:0≤t.re) (e:s=t) : reducedMaster ha k m hs=reducedMaster ha k m ht := by subst t; rfl

theorem master_analytic {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0)
    (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) : holomorphicTrace (dressed ha k m) := by
  intro s hs
  change 0≤s.re at hs
  obtain ⟨Y,T,yA,tA,actual⟩:=field_flux_germs ha (potential a k m) hs
  let n:=fun z:ℂ=> -((k:ℂ)*Y z+2*(m:ℂ)*T z)
  let e:=fun z:ℂ=>(s+z)*Y z+(k:ℂ)*T z
  have nb:AnalyticAt ℂ n 0 := ((analyticAt_const.fun_mul yA).fun_add (analyticAt_const.fun_mul tA)).neg
  have eb:AnalyticAt ℂ e 0 := (((analyticAt_const.fun_add analyticAt_id).fun_mul yA).fun_add (analyticAt_const.fun_mul tA))
  have E (z:ℂ) (b:‖z‖≤ComplexMode.radius a/2) (ht:0≤(s+z).re) :
      n z=reducedNumerator ha k m ht ∧ e z=reducedSource ha k m ht := by
    obtain ⟨Yc,Tc⟩:=actual z b ht
    unfold n e reducedNumerator reducedSource source ingoingTail; rw [Yc,Tc]; exact ⟨rfl,rfl⟩
  have pos:=ComplexMode.rad_pos ha
  have ht : 0≤(s+0).re := by simpa using hs
  have en : e 0≠0 := by rw [(E 0 (by rw [norm_zero]; positivity) ht).2]; exact closed_halfplane_regular ha sh kn d ht
  let g:=fun w:ℂ=>n (w-s)/e (w-s)
  have tr : AnalyticAt ℂ (fun w:ℂ=>w-s) s := analyticAt_id.fun_sub analyticAt_const
  have an:AnalyticAt ℂ g s := by
    apply AnalyticAt.comp (g:=fun z:ℂ=>n z/e z) _ tr
    rw [sub_self]; exact nb.fun_div eb en
  refine ⟨g,an,?_⟩
  have small:∀ᶠ w:ℂ in 𝓝 s, ‖w-s‖≤ComplexMode.radius a/2 := by
    filter_upwards [Metric.ball_mem_nhds s (show 0<ComplexMode.radius a/2 by positivity)] with w h
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp h).le
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with w hw b
  change 0≤w.re at hw
  have h : 0≤(s+(w-s)).re := by simpa only [add_sub_cancel] using hw
  have X:=E (w-s) b h
  have shift : s+(w-s)=w := by abel
  unfold g; rw [X.1,X.2]
  unfold dressed; rw [dite_eq_left hw]
  change reducedMaster ha k m hw=reducedMaster ha k m h
  exact master_arg ha k m hw h shift.symm

/-- The real coefficients multiplying the sheets are the measured
boundary source vertices. The new analytic choice repairs the common
0/0 on the complementary sheet, not the physical real-frequency data. -/
def causal {a : ℝ} (ha : a<3) (k m n ν : ℝ) (u v : Source) (s : ℂ) :=
  ((n*Optical.vertex m ν u*Optical.vertex m ν v/(ν^2*(m-n)):ℝ):ℂ)*dressed ha k m s-
  ((m*Optical.vertex n ν u*Optical.vertex n ν v/(ν^2*(m-n)):ℝ):ℂ)*dressed ha k n s

def physical {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q : ℝ) :=
  causal ha (q^2) (rightRoot a (q^2)) (leftRoot a (q^2)) ν u v

theorem causal_analytic {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (u v : Source) :
    holomorphicTrace (physical ha ν u v q) := by
  have kp:=sq_pos_of_ne_zero qn
  obtain ⟨x,y⟩:=physical_sheets ap kp.le
  obtain ⟨X,Y⟩:=physical_weights ap ha kp
  intro s h
  obtain ⟨f,F,eq⟩:=master_analytic ha x kp.ne' X s h
  obtain ⟨g,G,er⟩:=master_analytic ha y kp.ne' Y s h
  let m:=rightRoot a (q^2); let n:=leftRoot a (q^2)
  let A:ℂ:=((n*Optical.vertex m ν u*Optical.vertex m ν v/(ν^2*(m-n)):ℝ):ℂ)
  let B:ℂ:=((m*Optical.vertex n ν u*Optical.vertex n ν v/(ν^2*(m-n)):ℝ):ℂ)
  refine ⟨fun z=>A*f z-B*g z,(analyticAt_const.fun_mul F).fun_sub (analyticAt_const.fun_mul G),?_⟩
  filter_upwards [eq,er] with z e r
  change A*dressed ha (q^2) m z-B*dressed ha (q^2) n z=A*f z-B*g z
  rw [e,r]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
