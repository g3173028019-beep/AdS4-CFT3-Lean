import AdS4CFT3.S3NonabelianBianchi
/-! # Compact-sphere nonabelian Bogomolny vanishing
The curved frame brackets and noncommuting commutators occur in the previous
Bianchi theorem. Haar integration leaves a sum of actual squared absolute
values of all matrix curvature entries, hence no nonflat Coulomb instantons. -/
noncomputable section
namespace AdS4CFT3.OneLoop.BPS
open Frame Matrix MatrixModes MeasureTheory Complex
open scoped Matrix
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
local instance : area.IsOpenPosMeasure:=by unfold area;infer_instance
def mean (f:Sm):ℂ:=∫q:S3,f.val q.val ∂area
theorem stokes (i:Fin 3)(f:Sm):mean (dv i f)=0:=integral_frame_zero i f
theorem integrable_sm (f:Sm):Integrable (fun q:S3=>f.val q.val) area :=
  ((sc f).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem mean_sum {α:Type*} [Fintype α] (u:α→Sm) : mean (∑i,u i)=∑i,mean (u i) := by
  unfold mean
  change (∫q:S3,ev q.val (∑i,u i) ∂area)=_
  simp only [map_sum];exact integral_finsetSum _ (fun i _=>integrable_sm (u i))
def cross {N:ℕ}(A:Connection N)(s:M N):ℂ:=
  mean (∑i:Fin 3,((cov A i s)ᴴ*magnetic A i).trace)
theorem cross_zero {N:ℕ}(A:Connection N)(ha:compactReal A)(s:M N):cross A s=0:=by
  unfold cross;rw [←bogomolny_density_div A ha s,mean_sum];simp only [stokes,Finset.sum_const_zero]
def matNormSq {N:ℕ}(X:Matrix (Fin N) (Fin N) ℂ):ℝ:=∑j,∑k,‖X k j‖^2
theorem norm_trace {N:ℕ}(X:Matrix (Fin N) (Fin N) ℂ) : (Xᴴ*X).trace=(matNormSq X:ℂ) := by
  simp only [matNormSq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
theorem norm_zero {N:ℕ}{X:Matrix (Fin N) (Fin N) ℂ} : matNormSq X=0 ↔ X=0 := by
  constructor
  · intro h;apply Matrix.ext;intro k j
    have hh:=Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=fun j:Fin N=>∑k:Fin N,‖X k j‖^2) (fun j _=>Finset.sum_nonneg (fun k _=>sq_nonneg ‖X k j‖))
    have hk:∑l:Fin N,‖X l j‖^2=0:=(hh.mp h) j (Finset.mem_univ _)
    have h0:=((Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (fun (l:Fin N) _=>sq_nonneg ‖X l j‖)).mp hk) k (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl;simp [matNormSq]
def density {N:ℕ}(B:Fin 3→M N)(q:S3):ℝ:=∑i:Fin 3,matNormSq (evalM q.val (B i))
theorem density_continuous {N:ℕ}(B:Fin 3→M N):Continuous (density B) := by
  apply continuous_finsetSum;intro i _
  apply continuous_finsetSum;intro j _
  apply continuous_finsetSum;intro k _
  exact (((sc (B i k j)).continuous.comp continuous_subtype_val).norm.pow 2)
private theorem density_nn {N:ℕ}(B:Fin 3→M N)(q:S3):0≤density B q := by
  unfold density matNormSq;positivity
private theorem mean_trace_at {N:ℕ}(X Y:M N)(q:S3):ev q.val (Xᴴ*Y).trace=
    ((evalM q.val X)ᴴ*evalM q.val Y).trace := by
  rw [AddMonoidHom.map_trace]
  change (evalM q.val (Xᴴ*Y)).trace=_
  rw [map_mul,evalM_dagger]
/-- BPS equation imposed only on S³; no equality of ambient extensions is assumed. -/
def bogomolny {N:ℕ}(A:Connection N)(s:M N):Prop:=
  ∀(i:Fin 3)(q:S3),evalM q.val (magnetic A i)=evalM q.val (cov A i s)
set_option backward.isDefEq.respectTransparency false in
theorem bogomolny_flat {N:ℕ}(A:Connection N)(ha:compactReal A)(s:M N)(h:bogomolny A s):
    (∀(i:Fin 3)(q:S3),evalM q.val (magnetic A i)=0) ∧
      ∀(i:Fin 3)(q:S3),evalM q.val (cov A i s)=0 := by
  let B:=magnetic A
  have he:cross A s=((∫q:S3,density B q ∂area:ℝ):ℂ) := by
    unfold cross mean
    refine Eq.trans (b:=∫q:S3,((density B q:ℝ):ℂ) ∂area) ?_ (integral_ofReal (𝕜:=ℂ) (μ:=area) (f:=density B))
    apply integral_congr_ae;apply Filter.Eventually.of_forall;intro q
    change ev q.val (∑i:Fin 3,((cov A i s)ᴴ*magnetic A i).trace)=_
    simp only [map_sum,density,Complex.ofReal_sum]
    apply Finset.sum_congr rfl;intro i _
    rw [mean_trace_at,←h i q,norm_trace]
  have hint:(∫q:S3,density B q ∂area)=0:=by
    apply Complex.ofReal_injective;calc
      _=cross A s:=he.symm
      _=0:=cross_zero A ha s
      _=_:=rfl
  have hc:=density_continuous B
  have hao:= (integral_eq_zero_iff_of_nonneg (density_nn B)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hint
  have all:density B=(0:S3→ℝ):=Measure.eq_of_ae_eq hao hc continuous_zero
  have hB(i:Fin 3)(q:S3):evalM q.val (B i)=0:=by
    apply norm_zero.mp
    exact ((Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=fun i:Fin 3=>matNormSq (evalM q.val (B i))) (fun i _=>by unfold matNormSq;positivity)).mp
      (show density B q=0 from congrFun all q)) i (Finset.mem_univ _)
  exact ⟨hB,fun i q=>(h i q).symm.trans (hB i q)⟩
#print axioms bogomolny_flat
end AdS4CFT3.OneLoop.BPS
