import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipSlopeSources
/-!
# Explicit extremal first forcing estimate

The bound for G separates the elementary norm products from
all rational radial functions. This keeps the first integration
by parts proof independent of definitional unfolding of the
physical wave.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_G_norm {x B M:ℝ} {P P' V V' Y J:ℂ}
    (x0:0≤x) (B0:0≤B) (M0:0≤M)
    (p:‖P‖≤6*x) (pd:‖P'‖≤12*x)
    (v:‖V‖≤B) (vd:‖V'‖≤B) (y:‖Y‖≤B) (j:‖J‖≤M*B*x):
    ‖P'*(V*Y)+P*V'*Y+V*J‖≤(18+M)*B^2*x:=by
  have f:‖V*Y‖≤B^2:=by
    rw [norm_mul,pow_two];exact mul_le_mul v y (norm_nonneg _) B0
  have g1:‖P'*(V*Y)‖≤12*x*B^2:=by
    rw [norm_mul];exact mul_le_mul pd f (norm_nonneg _) (mul_nonneg (by norm_num) x0)
  have g2:‖P*V'*Y‖≤6*x*B*B:=by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul p vd (norm_nonneg _) (mul_nonneg (by norm_num) x0))
      y (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) x0) B0)
  have g3:‖V*J‖≤B*(M*B*x):=by
    rw [norm_mul];exact mul_le_mul v j (norm_nonneg _) B0
  calc
    _≤‖P'*(V*Y)+P*V'*Y‖+‖V*J‖:=norm_add_le _ _
    _≤(‖P'*(V*Y)‖+‖P*V'*Y‖)+‖V*J‖:=add_le_add (norm_add_le _ _) le_rfl
    _≤(12*x*B^2+6*x*B*B)+B*(M*B*x):=add_le_add (add_le_add g1 g2) g3
    _=(18+M)*B^2*x:=by ring

lemma ext_G_bound {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (K0:0<K) (rt:rootEq 3 K c)
    (S:0≤s.re) (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C ∧∀x∈Ioo (0:ℝ) 1,‖extG K c s Y x‖≤C*x:=by
  obtain ⟨B,B0,Bd⟩:=ext_source_bounds K0 rt A
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  refine ⟨(18+M)*B^2,mul_nonneg (add_nonneg (by norm_num) P.cap) (sq_nonneg B),?_⟩
  intro x X
  obtain ⟨Yb,Vb,VDb,_⟩:=Bd x ⟨X.1.le,X.2.le⟩
  have Jb:‖extLightMomentum K c s Y x‖≤M*B*x:=by
    unfold extLightMomentum
    exact inner_small P (h:=Y) (B:=B) ⟨X.1,X.2.le⟩ (fun y Q=>(Bd y ⟨Q.1.le,Q.2.trans X.2.le⟩).1)
  have pb:‖(p 3 x:ℂ)‖≤6*x:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<p 3 x from ext_f_pos (reverse_chart ⟨X.1,X.2.le⟩))]
    exact (ext_p_upper X).trans (by nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)])
  have p'b:‖-(fp 3 (1-x):ℂ)‖≤12*x:=by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact ext_p_slope_bound X
  unfold extG extF
  exact ext_G_norm X.1.le B0 P.cap pb p'b Vb VDb Yb Jb

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
