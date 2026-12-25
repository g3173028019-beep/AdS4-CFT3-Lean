import AdS4CFT3.ThermalHairPolarAnalyticHorizonMatrix
import AdS4CFT3.ThermalHairPolarAnalyticPrimitive

/-!
# Geometric smallness for the coupled ingoing matrix

The slow inputs are integrated once, yielding one power of slab width.
The fast inputs are not integrated, but their true Schur columns vanish
at the horizon. Thus one needs only ordinary continuity there, not a
postulated common holomorphic contraction estimate at every frequency.
Only the center-frequency scalar and shift inverses enter this bound.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem row_value (H : MatterChart X) (I : Op (Path X)) (γ lam z : ℂ) (i : Fin 3) (q : Three X) :
    rowOperator H I γ lam z i q=
      geometricColumn H γ lam z i 0*I (q 0)+geometricColumn H γ lam z i 1*I (q 1)+
      geometricColumn H γ lam z i 2*q 2+geometricColumn H γ lam z i 3*q 1 := by
  unfold rowOperator;rw [Fin.sum_univ_four];rfl

theorem slow_column_bound (I : Op (Path X)) {K L : ℝ} (Ik : ‖I‖≤L) (kp : 0≤K)
    (f : Path X) (b : ‖f‖≤K) (i : Fin 3) (q : Three X) : ‖f*I (q i)‖≤K*(L*‖q‖) := by
  have lp:=le_trans (norm_nonneg I) Ik
  have b0:‖I (q i)‖≤L*‖q‖:=(I.le_opNorm _).trans
    (mul_le_mul Ik (norm_le_pi_norm q i) (norm_nonneg _) lp)
  exact (norm_mul_le ..).trans (mul_le_mul b b0 (norm_nonneg _) kp)

theorem fast_column_bound {K : ℝ} (kp : 0≤K) (f : Path X) (b : ‖f‖≤K)
    (i : Fin 3) (q : Three X) : ‖f*q i‖≤K*‖q‖ :=
  (norm_mul_le ..).trans (mul_le_mul b (norm_le_pi_norm q i) (norm_nonneg _) kp)

private theorem four_term_sum {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a+b+c+d‖≤‖a‖+‖b‖+‖c‖+‖d‖ :=
  (norm_add_le (a+b+c) d).trans (add_le_add ((norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)

set_option maxHeartbeats 650000 in
theorem row_bound {H : MatterChart X} {I : Op (Path X)} {γ lam z : ℂ} {ks kf L : ℝ}
    (Is : ‖I‖≤L) (hs : 0≤ks) (hf : 0≤kf)
    (slow : ∀i : Fin 3,‖geometricColumn H γ lam z i 0‖≤ks ∧ ‖geometricColumn H γ lam z i 1‖≤ks)
    (fast : ∀i : Fin 3,‖geometricColumn H γ lam z i 2‖≤kf ∧ ‖geometricColumn H γ lam z i 3‖≤kf)
    (i : Fin 3) (q : Three X) : ‖rowOperator H I γ lam z i q‖≤(2*ks*L+2*kf)*‖q‖ := by
  rw [row_value]
  have a:=slow_column_bound I Is hs _ (slow i).1 0 q
  have b:=slow_column_bound I Is hs _ (slow i).2 1 q
  have c:=fast_column_bound hf _ (fast i).1 2 q
  have d:=fast_column_bound hf _ (fast i).2 1 q
  calc _ ≤ _:=four_term_sum _ _ _ _
       _ ≤ ((ks*(L*‖q‖)+ks*(L*‖q‖))+kf*‖q‖)+kf*‖q‖:=add_le_add (add_le_add (add_le_add a b) c) d
       _ = _:=by ring

theorem horizon_operator_bound {H : MatterChart X} {I : Op (Path X)} {U Y : ℂ→Op (Path X)} {γ lam z : ℂ}
    {ks kf L M : ℝ} (Is : ‖I‖≤L) (hs : 0≤ks) (hf : 0≤kf) (mp : 0≤M)
    (slow : ∀i : Fin 3,‖geometricColumn H γ lam z i 0‖≤ks ∧ ‖geometricColumn H γ lam z i 1‖≤ks)
    (fast : ∀i : Fin 3,‖geometricColumn H γ lam z i 2‖≤kf ∧ ‖geometricColumn H γ lam z i 3‖≤kf)
    (op : ∀i,‖normalOp U Y z i‖≤M) : ‖horizonOperator H I U Y γ lam z‖≤M*(2*ks*L+2*kf) := by
  have l:=le_trans (norm_nonneg I) Is
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q;apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr;intro i
  rw [op_at_component]
  calc _ ≤ _:= (normalOp U Y z i).le_opNorm _
       _ ≤ M*((2*ks*L+2*kf)*‖q‖):=mul_le_mul (op i) (row_bound Is hs hf slow fast i q) (norm_nonneg _) mp
       _ = _ :=by ring

theorem physical_short_slab_analytic {R b γ lam : ℝ} (rb : R<b) (H : MatterChart (Icc R b))
    {z₀ : ℂ} (n : ∀x,schur H.toChart γ lam z₀ x≠0) {U Y : ℂ→Op (SlabPath R b)}
    (u : AnalyticAt ℂ U z₀) (y : AnalyticAt ℂ Y z₀) (C V : ℂ) {ks kf M : ℝ} (hs : 0≤ks) (hf : 0≤kf) (mp : 0≤M)
    (slow : ∀i : Fin 3,‖geometricColumn H γ lam z₀ i 0‖≤ks ∧ ‖geometricColumn H γ lam z₀ i 1‖≤ks)
    (fast : ∀i : Fin 3,‖geometricColumn H γ lam z₀ i 2‖≤kf ∧ ‖geometricColumn H γ lam z₀ i 3‖≤kf)
    (op : ∀i,‖normalOp U Y z₀ i‖≤M) (small : M*(2*ks*(b-R)+2*kf)<1) :
    ∃ q : ℂ→Three (Icc R b),AnalyticAt ℂ q z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      (∀i,q z i=normalOp U Y z i (physicalLoads H γ lam z (chartFields (integralOp rb.le) C V (q z)) i)) ∧
      (∀v : Three (Icc R b),(∀i,v i=normalOp U Y z i (physicalLoads H γ lam z (chartFields (integralOp rb.le) C V v) i)) → v=q z) :=
  genuine_coupled_slab_analytic (integralOp rb.le) n u y C V
    ((horizon_operator_bound (norm_integralOp rb.le) hs hf mp slow fast op).trans_lt small)

#print axioms horizon_operator_bound
#print axioms physical_short_slab_analytic
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
