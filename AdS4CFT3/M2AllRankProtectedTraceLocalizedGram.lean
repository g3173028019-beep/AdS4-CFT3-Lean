import AdS4CFT3.M2AllRankProtectedTraceWickGram
import AdS4CFT3.M2AllRankLocalizedOrdered
/-!
# Actual k=1 zero-FI finite-N protected trace Gram and radical
The original localized Fermi minor is nonnegative and has
strictly positive integral; every oriented edge weight is
strictly positive and bounded. Hence its genuine normalized
average remains positive. All opposite-null closed trace
correlators inherit the exact finite color Gram and radical,
with the original Weyl N! factor cancelled only after proving
the normalization nonzero. This is a scoped protected
localized pairing, not an assertion about arbitrary QFT states.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankTraceGram
open Finset Complex Real MeasureTheory
open QuantumGas MassGas Oscillatory M2AllRankOrdered M2FIRankTwo.Ordered
variable {N n:ℕ}

def vacuumMinorMass (N:ℕ):ℝ:=∫x:Vec N,minor 1 x

lemma separated_minor_positive (N:ℕ):
    0<minor 1 (fun i:Fin N=>(i:ℝ)):=
  by
    rw [minor_eq_reduced (by decide:0<1)]
    unfold reducedIntegrand
    apply mul_pos (Finset.prod_pos fun i _=>weight_pos (by decide) _)
    apply sq_pos_of_pos
    unfold pairProd
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j J
    have T:i<j:=(Finset.mem_filter.mp J).2
    have E:0<(j:ℝ)-(i:ℝ):=by exact sub_pos.mpr (by exact_mod_cast T)
    change 0<Real.tanh (((j:ℝ)-(i:ℝ))/(2*1))
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)

theorem vacuum_minor_mass_pos (N:ℕ):0<vacuumMinorMass N:=by
  unfold vacuumMinorMass
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_minor (k:=1) (by decide))
    (minor_integrable (k:=1) (by decide))
    (fun x=>(minor_bounds (k:=1) (by decide) x).1) (separated_minor_positive N).ne'

lemma edge_weight_tame (v:EdgeWord N n):Tame (fun x:Vec N=>(edgeWeight x v:ℂ)):=by
  unfold edgeWeight
  simp only [Complex.ofReal_prod,Complex.ofReal_div,Complex.ofReal_ofNat]
  apply tame_prod
  intro i _
  simpa [div_eq_mul_inv] using ((forward_bounded (v i).1 (v i).2).mul (tame_const (2:ℂ)⁻¹))

lemma real_edge_minor_integrable (v:EdgeWord N n):
    Integrable (fun x:Vec N=>minor 1 x*edgeWeight x v):=by
  obtain ⟨C,b,b0,B⟩:=edge_weight_tame v
  have E:Continuous (fun x:Vec N=>edgeWeight x v):=by
    have H:=Complex.continuous_re.comp C
    change Continuous (fun x:Vec N=>(edgeWeight x v:ℂ).re) at H
    simpa only [Complex.ofReal_re] using H
  have H:AEStronglyMeasurable (fun x:Vec N=>minor 1 x*edgeWeight x v) volume:=((continuous_minor (k:=1) (by decide)).mul E).aestronglyMeasurable
  apply ((minor_integrable (k:=1) (by decide)).mul_const b).mono' H
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (minor_bounds (k:=1) (by decide) x).1]
  have P:|edgeWeight x v|≤b:=by simpa only [Complex.norm_real,Real.norm_eq_abs] using B x
  exact mul_le_mul_of_nonneg_left P (minor_bounds (k:=1) (by decide) x).1

def averagedEdgeWeight (v:EdgeWord N n):ℝ:=
  (∫x:Vec N,minor 1 x*edgeWeight x v)/vacuumMinorMass N

theorem averaged_edge_positive (v:EdgeWord N n):0<averagedEdgeWeight v:=by
  unfold averagedEdgeWeight
  apply div_pos _ (vacuum_minor_mass_pos N)
  have I:=real_edge_minor_integrable v
  have P:0≤(fun x:Vec N=>minor 1 x*edgeWeight x v):=fun x=>
    mul_nonneg (minor_bounds (k:=1) (by decide) x).1 (edge_weight_positive x v).le
  rw [integral_pos_iff_support_of_nonneg P I]
  have E:Function.support (fun x:Vec N=>minor 1 x*edgeWeight x v)=Function.support (minor (n:=N) 1):=by
    ext x
    change minor 1 x*edgeWeight x v≠0↔minor 1 x≠0
    rw [mul_ne_zero_iff]
    exact and_iff_left (edge_weight_positive x v).ne'
  rw [E]
  exact (integral_pos_iff_support_of_nonneg (fun x=>(minor_bounds (k:=1) (by decide) x).1)
    (minor_integrable (k:=1) (by decide))).mp (vacuum_minor_mass_pos N)

lemma averaged_edge_perm (v:EdgeWord N n) (p:TraceType n):
    averagedEdgeWeight (v ∘ p)=averagedEdgeWeight v:=by
  unfold averagedEdgeWeight
  simp_rw [edge_weight_perm]

lemma normalized_zero_real (F:Vec N→ℝ):
    normalized 0 (fun x=>(F x:ℂ))=((∫x,minor 1 x*F x)/vacuumMinorMass N:ℝ):=by
  have un(x:Vec N):twist 0 x=1:=by simp [twist,char]
  have raw:(∫x:Vec N,(minor 1 x:ℂ)*(F x:ℂ))=↑(∫x:Vec N,minor 1 x*F x):=
    by simp_rw [←Complex.ofReal_mul,integral_complex_ofReal]
  simp only [normalized,unnormalized,gasWeight,partition,zero_mul,mul_zero,neg_zero,zero_div,un,
    one_mul,integral_complex_ofReal,raw,Complex.ofReal_div]
  have fact:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  have nz:(vacuumMinorMass N:ℂ)≠0:=by exact_mod_cast (vacuum_minor_mass_pos N).ne'
  change ((N.factorial:ℂ)⁻¹*↑(∫x:Vec N,minor 1 x*F x))/((N.factorial:ℂ)⁻¹*↑(vacuumMinorMass N))=_
  field_simp [fact,nz]

def actualProtectedPair (s t:TraceType n):ℂ:=
  normalized 0 (fun x:Vec N=>fullCharged x (fun _:Fin 2=>0)
    (nullTraceNetwork s t) nullPolarizations)

theorem actual_localized_feature_pair (s t:TraceType n):
    actualProtectedPair (N:=N) s t=(sewnPair (averagedEdgeWeight (N:=N)) s t:ℂ):=by
  unfold actualProtectedPair
  simp_rw [all_closed_transport_drops,actual_two_site_wick_sewn]
  rw [normalized_zero_real]
  apply congrArg Complex.ofReal
  unfold sewnPair
  have E:(fun x:Vec N=>minor 1 x*∑u:Coloring N n,edgeWeight x (edgeWord s u)*traceFeature t (edgeWord s u))=
      (fun x=>∑u:Coloring N n,(minor 1 x*edgeWeight x (edgeWord s u))*traceFeature t (edgeWord s u)):=by
    funext x
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  rw [E,integral_finsetSum _ (fun u _=>(real_edge_minor_integrable (edgeWord s u)).mul_const _),sum_div]
  apply sum_congr rfl
  intro u _
  rw [integral_mul_const]
  unfold averagedEdgeWeight
  ring

def actualProtectedGram (a b:TraceType n→ℂ) (N:ℕ):ℂ:=
  ∑s:TraceType n,∑t:TraceType n,star (a s)*b t*actualProtectedPair (N:=N) s t

theorem actual_finite_trace_gram (a b:TraceType n→ℂ) (N:ℕ):
    (n.factorial:ℂ)*actualProtectedGram a b N=
      ∑v:EdgeWord N n,(averagedEdgeWeight v:ℂ)*star (coefficientVector a v)*coefficientVector b v:=by
  unfold actualProtectedGram
  simp_rw [actual_localized_feature_pair]
  exact actual_feature_factor averagedEdgeWeight averaged_edge_perm a b

theorem actual_finite_trace_radical (a:TraceType n→ℂ) (N:ℕ):
    0≤(actualProtectedGram a a N).re∧
      (actualProtectedGram a a N=0↔∀v:EdgeWord N n,coefficientVector a v=0):=by
  unfold actualProtectedGram
  simp_rw [actual_localized_feature_pair]
  exact finite_positive_radical averagedEdgeWeight averaged_edge_perm averaged_edge_positive a

end AdS4CFT3.M2AllRankTraceGram
