import AdS4CFT3.EdgeVirialOverlap
import AdS4CFT3.EdgeVirialCounting
/-! # Rank-uniform, non-asymptotic exclusion estimates in the original gas -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def J (k n:ℕ) (a T:ℝ):=∫y:Vec n,shape k a T y
def pairs(n:ℕ):ℝ:=n.choose 2
lemma U_nonneg {T:ℝ} (hT:1≤T):0≤U T:=integral_nonneg fun y=>(soft_bounds hT y).1
lemma shape_int (k n:ℕ) (a:ℝ) {T:ℝ} (hT:1≤T):Integrable (@shape n k a T):=by
  apply (envelope_int n).mono' (shape_cont n k a T).aestronglyMeasurable
  exact .of_forall fun y=>by rw [Real.norm_of_nonneg (shape_bounds k a hT y).1];exact (shape_bounds k a hT y).2
lemma shape_edges {n:ℕ} (k:ℕ)(a T:ℝ)(y:Vec n):
    shape k a T y=sites T y*(∏e∈edges n,(1-edgeF k a T e.1 e.2 y)):=by
  unfold shape;rw [prod_edges];simp only [sites,edgeF,L,phase,loss,sub_sub_cancel]
theorem rank_estimate {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ) {T:ℝ} (hT:1≤T):
    let D:=U T^(n+2)-J k (n+2) a T
    let S:=pairs (n+2)*U T^n*lost k a T
    0≤D ∧ D≤S ∧ S-D≤pairs (n+2)^2*cutoff k a T^2*U T^n:=by
  classical
  dsimp only
  let s:=edges (n+2)
  let b (e:Fin (n+2)×Fin (n+2)):=edgeF k a T e.1 e.2
  let f(e:Fin (n+2)×Fin (n+2))(x:Vec (n+2)):=sites T x*b e x
  let g(e d:Fin (n+2)×Fin (n+2))(x:Vec (n+2)):=sites T x*(b e x*b d x)
  let F(x:Vec (n+2)):=∑e∈s,f e x
  let G(x:Vec (n+2)):=∑e∈s,∑d∈s.erase e,g e d x
  let D(x:Vec (n+2)):=sites T x-shape k a T x
  have hi(e):Integrable (f e):=weighted_int hT _ (edge_cont ..) (edge_abs k a T e.1 e.2)
  have hj(e d):Integrable (g e d):=by
    apply weighted_int hT (fun x=>b e x*b d x) ((edge_cont ..).mul (edge_cont ..))
    intro x;rw [abs_mul];exact mul_le_one₀ (edge_abs ..) (abs_nonneg _) (edge_abs ..)
  have hF:Integrable F:=integrable_finsetSum s (fun e _=>hi e)
  have hG:Integrable G:=integrable_finsetSum s (fun e _=>integrable_finsetSum (s.erase e) (fun d _=>hj e d))
  have hD:Integrable D:=(sites_int _ hT).sub (shape_int k _ a hT)
  have eD:(∫x,D x)=U T^(n+2)-J k (n+2) a T:=by unfold D J;rw [integral_sub (sites_int _ hT) (shape_int k _ a hT),site_mass]
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have eF:(∫x,F x)=pairs (n+2)*U T^n*lost k a T:=by
    unfold F;rw [integral_finsetSum s (fun e _=>hi e)]
    have h(e)(he:e∈s):(∫x,f e x)=U T^n*lost k a T:=tagged hk' hT a (edges_lt he).ne
    rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul];dsimp [s];rw [edges_card];unfold pairs;ring
  let B:=cutoff k a T^2*U T^n
  have hB:0≤B:=mul_nonneg (sq_nonneg _) (pow_nonneg (U_nonneg hT) _)
  have eG:(∫x,G x)≤pairs (n+2)^2*cutoff k a T^2*U T^n:=by
    unfold G;rw [integral_finsetSum s (fun e _=>integrable_finsetSum (s.erase e) (fun d _=>hj e d))]
    have bound(e)(he:e∈s):(∫x,∑d∈s.erase e,g e d x)≤(s.card:ℝ)*B:=by
      rw [integral_finsetSum (s.erase e) (fun d _=>hj e d)]
      calc
        _ ≤ ∑ _d ∈ s.erase e,B := Finset.sum_le_sum fun d hd=>double_bound hk' hT a (edges_lt he) (edges_lt (Finset.mem_of_mem_erase hd)) (Ne.symm (Finset.ne_of_mem_erase hd))
        _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_erase_le (s:=s) (a:=e))) hB
    apply (Finset.sum_le_sum bound).trans_eq;rw [Finset.sum_const,nsmul_eq_mul];dsimp [s,B];rw [edges_card];unfold pairs;ring
  have point(x:Vec (n+2)):0≤D x ∧ D x≤F x ∧ F x-D x≤G x:=by
    let N:=sites T x
    have hN:0≤N:=sites_nonneg hT _
    have hR(e)(_:e∈s):0≤b e x ∧ b e x≤1:=edge_range .. 
    have hu:=union_bound s (fun e=>b e x) hR
    have hb:=bonferroni s (fun e=>b e x) hR
    have de:D x=N*(1-∏e∈s,(1-b e x)):=by unfold D;rw [shape_edges];dsimp [s,b,N];ring
    have fe:F x=N*(∑e∈s,b e x):=by simp only [F,f,N,Finset.mul_sum]
    have ge:G x=N*(∑e∈s,∑d∈s.erase e,b e x*b d x):=by simp only [G,g,N,Finset.mul_sum]
    rw [de,fe,ge,←mul_sub]
    exact ⟨mul_nonneg hN hu.1,mul_le_mul_of_nonneg_left hu.2 hN,mul_le_mul_of_nonneg_left hb.2 hN⟩
  rw [←eD,←eF]
  refine ⟨integral_nonneg (fun x=>(point x).1),integral_mono hD hF (fun x=>(point x).2.1),?_⟩
  rw [←integral_sub hF hD];exact (integral_mono (hF.sub hD) hG (fun x=>(point x).2.2)).trans eG
end AdS4CFT3.MassGas.Edge.Virial
