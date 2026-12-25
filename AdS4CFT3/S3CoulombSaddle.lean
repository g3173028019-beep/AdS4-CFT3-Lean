import AdS4CFT3.S3Gaugino
import AdS4CFT3.OscillatoryPermutation
import Mathlib.Analysis.Normed.Module.Connected
/-! # Coulomb scalar constants and the two opposite Chern–Simons phases
A covariantly parallel scalar is actually constant after imposing A=0. This
statement does not assume that every flat connection has already been explicitly
gauge trivialized. The volume is the true angular measure of unit quaternion S³. -/
noncomputable section
namespace AdS4CFT3.OneLoop.BPS
open Frame Matrix MatrixModes MeasureTheory Set Filter Complex
open scoped Quaternion Topology Matrix
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
private theorem real_mul (q v:H) : (star q*v).re=inner ℝ q v := by
  rw [Quaternion.inner_def];simp
theorem tangent_span {q v:H} (hq:‖q‖=1) (hv:inner ℝ q v=0):
    ∃c:Fin 3→ℝ,v=∑i:Fin 3,c i • frame i q := by
  let w:=star q*v
  have h0:w.re=0:=(real_mul q v).trans hv
  let c:Fin 3→ℝ:=![w.imI,w.imJ,w.imK]
  have hw:(∑i:Fin 3,c i • axis i)=w:=by
    ext <;> simp [c,axis,Fin.sum_univ_three,h0]
  have hq':q*star q=1:=by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hq,one_mul,Quaternion.coe_one]
  use c
  calc
    v=q*w:=by simp [w,←mul_assoc,hq']
    _=q*∑i:Fin 3,c i • axis i:=by rw [hw]
    _=_:=by simp only [Finset.mul_sum,Algebra.mul_smul_comm,frame]
private def normalize (q:H):H:=‖q‖⁻¹ • q
private theorem unit_of_nonzero {q:H}(h:q≠0):‖normalize q‖=1:=by
  simp [normalize,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg q),norm_ne_zero_iff.mpr h]
private theorem norm_diff {q:H} (h:q≠0):DifferentiableAt ℝ normalize q :=
  ((differentiableAt_id.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul differentiableAt_id
private theorem normalize_tangent {q:H}(h:q≠0)(v:H):
    inner ℝ (normalize q) (fderiv ℝ normalize q v)=0 := by
  have he:(fun p:H=>‖normalize p‖^2)=ᶠ[𝓝 q] fun _=> (1:ℝ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show q∈({0}ᶜ:Set H) from h)] with x hx
    rw [unit_of_nonzero (show x≠0 from hx),one_pow]
  have hf:=((norm_diff h).hasFDerivAt.norm_sq).fderiv
  rw [he.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (c:=(1:ℝ)) (x:=q)).fderiv] at hf
  have hv:=congrArg (fun L:H→L[ℝ]ℝ=>L v) hf
  rw [two_smul] at hv
  change (0:ℝ)=inner ℝ (normalize q) (fderiv ℝ normalize q v)+inner ℝ (normalize q) (fderiv ℝ normalize q v) at hv
  linarith
/-- Constants of all three *actual* tangent derivatives on S³ are global constants. -/
theorem zero_derivatives_constant (f:Sm) (hf:∀i:Fin 3,∀q:S3,(dv i f).val q.val=0) :
    ∀q r:S3,f.val q.val=f.val r.val := by
  let F:H→ℂ:=f.val ∘ normalize
  have hdiff {q:H}(hq:q≠0):DifferentiableAt ℝ F q:=
    ((sc f).differentiable (by simp) _).comp q (norm_diff hq)
  let S:Set H:=({0}:Set H)ᶜ
  have hopen:IsOpen S:=isOpen_compl_singleton
  have hconnected:IsPreconnected S:=(isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Quaternion.rank_eq_four];norm_num) (0:H)).isConnected.isPreconnected
  have hzero:S.EqOn (fderiv ℝ F) 0 := by
    intro q hq;change q≠0 at hq
    change fderiv ℝ (f.val ∘ normalize) q=0
    rw [fderiv_comp q ((sc f).differentiable (by simp) _) (norm_diff hq)]
    ext1 v;change fderiv ℝ f.val (normalize q) (fderiv ℝ normalize q v)=0
    obtain ⟨c,hc⟩:=tangent_span (unit_of_nonzero hq) (normalize_tangent hq v)
    rw [hc,map_sum];apply Finset.sum_eq_zero;intro i _
    rw [map_smul]
    have hz:=hf i ⟨normalize q,mem_sphere_zero_iff_norm.mpr (unit_of_nonzero hq)⟩
    change fderiv ℝ f.val (normalize q) (frame i (normalize q))=0 at hz
    rw [hz,smul_zero]
  intro q r
  have hq:=mem_sphere_zero_iff_norm.mp q.property
  have hr:=mem_sphere_zero_iff_norm.mp r.property
  have HH:=hopen.is_const_of_fderiv_eq_zero hconnected
    (show DifferentiableOn ℝ F S from fun z hz=>(hdiff hz).differentiableWithinAt) hzero
    (show q.val∈S from norm_ne_zero_iff.mp (hq ▸ one_ne_zero)) (show r.val∈S from norm_ne_zero_iff.mp (hr ▸ one_ne_zero))
  simpa [F,normalize,hq,hr] using HH
theorem constant_in_flat_gauge {N:ℕ}(s:M N) (h:∀(i:Fin 3)(q:S3),evalM q.val (cov (0:Connection N) i s)=0) :
    ∃s₀:CM N,∀q:S3,evalM q.val s=s₀ := by
  let q0:S3:=⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  refine ⟨evalM q0.val s,?_⟩
  intro q;apply Matrix.ext;intro j k
  apply zero_derivatives_constant (s j k) _ q q0
  intro i r
  have hh:=congrArg (fun X:CM N=>X j k) (h i r)
  simpa [cov,bracket,evalM,ev,md] using hh
theorem unit_three_area : area.real Set.univ=2*Real.pi^2 := by
  have hn:Module.finrank ℝ H=2*2:=Quaternion.finrank_eq_four
  unfold area
  rw [Measure.toSphere_real_apply_univ,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=2) hn,hn]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤Real.pi^2/2)];ring
/-- KWY classical contribution on a constant *Hermitian* σ with normalized
CS trace k/(4π) tr. Converting from anti-Hermitian Lie algebra s uses s=iσ. -/
def csSaddle {N:ℕ}(level:ℝ)(s:CM N):ℂ :=
  ∫_:S3, -Complex.I*(level:ℂ)/(2*(Real.pi:ℂ))*(s*s).trace ∂area
theorem csSaddle_eq {N:ℕ}(level:ℝ)(s:CM N):csSaddle level s= -Complex.I*(Real.pi:ℂ)*level*(s*s).trace := by
  unfold csSaddle;rw [integral_const,unit_three_area,Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero] <;> ring
/-- The two CS levels enter with opposite sign; our oscillatory integral names
the +i phase group first, so that factor has level −k in the above KWY Euclidean convention. -/
theorem diagonal_phase (k n:ℕ) (z:AdS4CFT3.Oscillatory.DVec n) :
    Complex.exp (csSaddle (-(k:ℝ)) (Matrix.diagonal (fun j=>(z.1 j:ℂ)/(2*(Real.pi:ℂ))))+
        csSaddle (k:ℝ) (Matrix.diagonal (fun j=>(z.2 j:ℂ)/(2*(Real.pi:ℂ))))) =
    AdS4CFT3.Oscillatory.posW (AdS4CFT3.Oscillatory.csLevel k) 0 z := by
  rw [AdS4CFT3.Oscillatory.posW_exp,csSaddle_eq,csSaddle_eq]
  simp only [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Pi.mul_apply,neg_zero,zero_mul,ofReal_zero,zero_add]
  unfold AdS4CFT3.Oscillatory.csLevel
  congr 1;push_cast
  simp only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  rw [←Finset.sum_add_distrib]
  simp only [mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _
  field_simp [Real.pi_ne_zero];ring
#print axioms zero_derivatives_constant
#print axioms constant_in_flat_gauge
#print axioms diagonal_phase
end AdS4CFT3.OneLoop.BPS
