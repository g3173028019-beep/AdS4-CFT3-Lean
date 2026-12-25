import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalOpticalPhase
/-!
# Single-integral optical Volterra kernel for nonzero frequency

For every s≠0 in the closed causal half-plane the exact
Schrödinger/Jost integral has kernel
(1−exp(−2s(τ(y)−τ(x))))/(2s).  In inverse-radius coordinates
the integrable load is V, while the factor f in the physical
Schrödinger potential cancels the tortoise measure. Splitting
the kernel into two ordinary primitives avoids any 1/f in
the Volterra operator. In particular the extremal double
horizon zero causes no loss of the contraction argument.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal
open Jost

variable {M:ℝ} {w V:ℝ→ℂ}

def singleAction (s:ℂ) (w V h:ℝ→ℂ) (x:ℝ):ℂ:=
  (inner 0 1 (fun _=>1) V h x-inner 0 1 w V h x/w x)/(2*s)

lemma onePatch (A:Jost.Patch 0 1 1 M w V id):
    Jost.Patch 0 1 1 M (fun _=>1) V id:=by
  refine ⟨A.width,A.lower,A.cap,continuousOn_const,A.load,A.principal,
    ?_,?_,A.bounded,A.linear⟩
  · intro x X;norm_num
  · intro x X y Y xy;exact le_rfl

@[simp] lemma singleAction_zero (s:ℂ) (w V h:ℝ→ℂ):
    singleAction s w V h 0=0:=by simp [singleAction,Jost.inner]

lemma inner_small (A:Jost.Patch 0 1 1 M w V id) {h:ℝ→ℂ} {B x:ℝ}
    (X:x∈Ioc 0 1) (H:∀y∈Ioc 0 x,‖h y‖≤B):
    ‖inner 0 1 w V h x/w x‖≤M*B*x:=by
  have P:=A.flux_le_at (h:=h) X H
  rw [Jost.flux,trim,if_pos X] at P
  change ‖inner 0 1 w V h x/(w x*(x:ℂ))‖≤M*B/1 at P
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos X.1,div_one] at P
  rw [norm_div]
  have W0:=norm_pos_iff.mpr (A.nonzero x X)
  apply (div_le_iff₀ W0).mpr
  calc
    ‖inner 0 1 w V h x‖≤M*B*(‖w x‖*x):=(div_le_iff₀ (mul_pos W0 X.1)).mp P
    _=M*B*x*‖w x‖:=by ring

lemma single_small (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0)
    {h:ℝ→ℂ} {B x:ℝ} (B0:0≤B) (X:x∈Icc 0 1)
    (H:∀y∈Ioc 0 1,‖h y‖≤B):
    ‖singleAction s w V h x‖≤M*B/‖s‖*x:=by
  rcases X.1.eq_or_lt with hx|hx
  · subst x;simp
  have X':x∈Ioc 0 1:=⟨hx,X.2⟩
  have Q:=inner_small A X' (fun y Y=>H y ⟨Y.1,Y.2.trans X.2⟩)
  have P:=inner_small (onePatch A) X' (fun y Y=>H y ⟨Y.1,Y.2.trans X.2⟩)
  simp only [div_one] at P
  unfold singleAction
  rw [norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have S0:=norm_pos_iff.mpr s0
  apply (div_le_iff₀ (mul_pos (by norm_num) S0)).mpr
  calc
    ‖inner 0 1 (fun _=>1) V h x-inner 0 1 w V h x/w x‖
      ≤‖inner 0 1 (fun _=>1) V h x‖+‖inner 0 1 w V h x/w x‖:=norm_sub_le _ _
    _≤M*B*x+M*B*x:=add_le_add P Q
    _=M*B/‖s‖*x*(2*‖s‖):=by field_simp [S0.ne'];ring

lemma single_continuous (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0)
    {h:ℝ→ℂ} (C:Continuous h):
    ContinuousOn (singleAction s w V h) (Icc 0 1):=by
  obtain ⟨B,B0,H⟩:=slab_bdd (R:=0) (b:=1) C.continuousOn
  intro x X
  rcases X.1.eq_or_lt with hx|hx
  · subst x
    change Tendsto (singleAction s w V h) (𝓝[Icc (0:ℝ) 1] 0) (𝓝 (singleAction s w V h 0))
    rw [singleAction_zero]
    apply squeeze_zero_norm' (a:=fun y:ℝ=>M*B/‖s‖*y)
    · filter_upwards [self_mem_nhdsWithin] with y Y
      exact single_small A s0 B0 Y H
    · have e:Tendsto (fun y:ℝ=>y) (𝓝[Icc (0:ℝ) 1] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using e.const_mul (M*B/‖s‖)
  · have X':x∈Ioc 0 1:=⟨hx,X.2⟩
    have Q:ContinuousWithinAt (inner 0 1 (fun _=>1) V h) (Ioc 0 1) x:=
      ((onePatch A).inner_continuous C).continuousWithinAt
    have P:ContinuousWithinAt (fun y=>inner 0 1 w V h y/w y) (Ioc 0 1) x:=
      (A.inner_continuous C).continuousWithinAt.div (A.phase x X') (A.nonzero x X')
    have T:= (Q.sub P).div_const (2*s)
    unfold singleAction
    apply T.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y Y Z
    exact ⟨Z,Y.2⟩

lemma inner_weighted_small (A:Jost.Patch 0 1 1 M w V id) {h:ℝ→ℂ}
    {B rate x:ℝ} (B0:0≤B) (l:0<rate) (X:x∈Ioc 0 1)
    (H:∀y∈Ioc 0 1,‖h y‖≤B*weight rate 0 y):
    ‖inner 0 1 w V h x/w x‖≤M*B*((weight rate 0 x-1)/rate):=by
  have W0:=norm_pos_iff.mpr (A.nonzero x X)
  have C:Continuous (fun y=>‖w x‖*M*B*weight rate 0 y):=(weight_cont rate 0).const_mul _
  have I:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=driving 0 1 w V h)
    X.1.le (ae_of_all _ (fun y Y=>by
      have Y':y∈Ioc 0 1:=⟨Y.1,Y.2.trans X.2⟩
      simp only [driving,trim,if_pos Y',norm_mul]
      exact (mul_le_mul (A.order Y' X Y.2)
        (mul_le_mul (A.bounded y Y') (H y Y') (norm_nonneg _) A.cap)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) W0.le).trans_eq (by ring))) (C.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_const_mul,weight_integral l] at I
  rw [norm_div]
  apply (div_le_iff₀ W0).mpr
  exact I.trans_eq (by ring)

lemma single_weighted_small (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0)
    {h:ℝ→ℂ} {B rate x:ℝ} (B0:0≤B) (l:0<rate) (X:x∈Icc 0 1)
    (H:∀y∈Ioc 0 1,‖h y‖≤B*weight rate 0 y):
    ‖singleAction s w V h x/(weight rate 0 x:ℂ)‖≤M/(‖s‖*rate)*B:=by
  rcases X.1.eq_or_lt with hx|hx
  · subst x
    simpa only [singleAction_zero,zero_div,norm_zero] using
      mul_nonneg (div_nonneg A.cap (mul_nonneg (norm_nonneg _) l.le)) B0
  have X':x∈Ioc 0 1:=⟨hx,X.2⟩
  have Q:=inner_weighted_small A B0 l X' H
  have P:=inner_weighted_small (onePatch A) B0 l X' H
  simp only [div_one] at P
  unfold singleAction
  rw [norm_div,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)]
  have S0:=norm_pos_iff.mpr s0
  apply (div_le_iff₀ (weight_pos ..)).mpr
  apply (div_le_iff₀ (mul_pos (by norm_num) S0)).mpr
  calc
    ‖inner 0 1 (fun _=>1) V h x-inner 0 1 w V h x/w x‖≤
      ‖inner 0 1 (fun _=>1) V h x‖+‖inner 0 1 w V h x/w x‖:=norm_sub_le _ _
    _≤M*B*((weight rate 0 x-1)/rate)+M*B*((weight rate 0 x-1)/rate):=add_le_add P Q
    _≤M*B*(weight rate 0 x/rate)+M*B*(weight rate 0 x/rate):=
      add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) l.le)
        (mul_nonneg A.cap B0)) (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) l.le) (mul_nonneg A.cap B0))
    _=M/(‖s‖*rate)*B*weight rate 0 x*(2*‖s‖):=by field_simp [S0.ne',l.ne'];ring

lemma single_sub (A:Jost.Patch 0 1 1 M w V id) (s:ℂ) {h g:ℝ→ℂ}
    (H:Continuous h) (G:Continuous g) (x:ℝ):
    singleAction s w V (h-g) x=singleAction s w V h x-singleAction s w V g x:=by
  unfold singleAction
  rw [show h-g=(fun x=>h x-g x) by rfl]
  rw [A.inner_sub H G,(onePatch A).inner_sub H G]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
