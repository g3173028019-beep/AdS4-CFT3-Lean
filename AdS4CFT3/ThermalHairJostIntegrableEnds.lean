import AdS4CFT3.ThermalHairJostBFCoefficients
import AdS4CFT3.ThermalHairJostUVTransfer

/-!
# Exhaustion of the UV end with no a priori bound on the retarded field

A positive metric tending to unit boundary-clock normalization and
one existing BF Jacobi reference are enough to integrate both
transfer coefficients. Their compactification-scale asymptotics
supply the estimates: the unknown retarded solution has no supplied
boundary expansion or boundary condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory Real
open scoped Topology

lemma integrable_scaled {f : ℝ→ℂ} {P : ℝ→ℝ} {d K : ℝ}
    (C : ContinuousOn f (Ioi d)) (H : ∀ x∈Ioi d,0<P x) (K0 : 0≤K)
    (I : IntegrableOn (fun x=>(P x)⁻¹) (Ioi d)) (B : ∀ x∈Ioi d,‖f x*(P x:ℂ)‖≤K) :
    IntegrableOn f (Ioi d) := by
  apply (I.const_mul K).mono' (C.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x e
  change ‖f x‖≤K*(P x)⁻¹
  rw [←div_eq_mul_inv]; apply (le_div_iff₀ (H x e)).mpr
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (H x e)] using B x e

variable {R k U0 : ℝ} {S U τ : ℝ→ℝ} {f ψ : ℝ→ℂ} {z α β : ℂ}

lemma Background.coeff_cont (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (n : ∀ x,R<x → f x≠0) (L : ℂ) :
    ContinuousOn (alphaCoeff S f) (Ioi R) ∧ ContinuousOn (betaCoeff S L f) (Ioi R) := by
  have c:ContinuousOn f (Ioi R):=fun x e=>(F.field x e).continuousAt.continuousWithinAt
  have s:ContinuousOn (principal S) (Ioi R):=(continuousOn_id.pow 2).mul G.speed
  have d:ContinuousOn (density S) (Ioi R):=(continuousOn_id.pow 2).div G.speed (fun x e=>(G.positive x e).ne')
  exact ⟨((Complex.continuous_ofReal.comp_continuousOn s).mul (c.pow 2)).inv₀
    (fun x e=>mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (sq_pos_of_pos (G.radius.trans e)) (G.positive x e)).ne') (pow_ne_zero 2 (n x e))),
    ((Complex.continuous_ofReal.comp_continuousOn d).const_mul L).mul (c.pow 2)⟩

theorem coefficient_integrability {L : ℂ} (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (n : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (nonzero : α≠0) :
    ∃ d : ℝ,R<d ∧ IntegrableOn (alphaCoeff S f) (Ioi d) ∧ IntegrableOn (betaCoeff S L f) (Ioi d) := by
  obtain ⟨u,v⟩:=normalized_coeff_limits (L:=L) V H nonzero
  let K:=‖(α^2)⁻¹‖+1
  have kk:‖(α^2)⁻¹‖<K:=lt_add_one _
  have j:=u.norm.eventually (Iio_mem_nhds kk)
  have h:=v.norm.eventually (Iio_mem_nhds (show ‖(0:ℂ)‖<(1:ℝ) by norm_num))
  obtain ⟨d,D⟩:=eventually_atTop.mp ((eventually_gt_atTop (max R 1)).and (j.and h))
  have d0:=D d le_rfl
  have dr:R<d:=(le_max_left R 1).trans_lt d0.1
  have d1:1<d:=(le_max_right R 1).trans_lt d0.1
  have cm:=G.coeff_cont F n L
  refine ⟨d,dr,?_,?_⟩
  · apply integrable_scaled (P:=fun x=>x*(Real.log x)^2) (K:=K) (cm.1.mono (Ioi_subset_Ioi dr.le))
      (fun x e=>mul_pos (zero_lt_one.trans (d1.trans e)) (sq_pos_of_pos (Real.log_pos (d1.trans e))))
      ((norm_nonneg _).trans kk.le)
    · apply (integrableOn_inv_div_log_sq_Ioi d1).congr_fun _ measurableSet_Ioi
      intro x _; simp [div_eq_mul_inv,mul_comm]
    · intro x e; simpa only [Complex.ofReal_mul,Complex.ofReal_pow,logC] using (D x e.le).2.1.le
  · have dp:0<d:=zero_lt_one.trans d1
    apply integrable_scaled (P:=fun x=>x^2) (K:=1) (cm.2.mono (Ioi_subset_Ioi dr.le))
      (fun x e=>sq_pos_of_pos (dp.trans e)) zero_le_one
    · apply (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) dp).congr_fun _ measurableSet_Ioi
      intro x e; dsimp only; rw [show (-2:ℝ)= -(2:ℕ) by norm_num,Real.rpow_neg (dp.trans e).le,Real.rpow_natCast]
    · intro x e; simpa only [Complex.ofReal_pow] using (D x e.le).2.2.le

theorem jacobi_transfer_limits {L : ℂ} (G : Background R k U0 S U τ) (F : StaticWave R 0 S U f)
    (n : ∀ x,R<x → f x≠0) (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (nonzero : α≠0) (Q : StaticWave R L S U ψ) :
    Tendsto (quotient f ψ) atTop (𝓝 (limUnder atTop (quotient f ψ))) ∧
    Tendsto (bracket S f ψ) atTop (𝓝 (limUnder atTop (bracket S f ψ))) := by
  obtain ⟨d,dr,X,Y⟩:=coefficient_integrability (L:=L) G F n V H nonzero
  obtain ⟨C,D⟩:=G.coeff_cont F n L
  exact (show Transfer d (alphaCoeff S f) (betaCoeff S L f) (quotient f ψ) (bracket S f ψ) from
    ⟨fun _ p=>quotient_jet G Q F (dr.trans p) (n _ (dr.trans p)),
     fun _ p=>bracket_jet Q F (dr.trans p) (n _ (dr.trans p)),
     C.mono (Ioi_subset_Ioi dr.le),D.mono (Ioi_subset_Ioi dr.le),X,Y⟩).limits

#print axioms jacobi_transfer_limits
end AdS4CFT3.Scalar.Thermal.Jost
