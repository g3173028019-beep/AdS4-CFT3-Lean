import AdS4CFT3.EdgeBirthdayGraph
/-! # Dependency-neighborhood estimate for adding a collision link
Far links are exactly independent of the new link under the reference law.
The weighted local errors are controlled even when their endpoints overlap. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Birthday
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter Edge.Virial
open scoped Topology
def P {n:ℕ}(k a T:ℝ)(s:Finset (Link n)):=∫x,K k a T s x ∂law n T
def taggedP {n:ℕ}(k a T:ℝ)(e:Link n)(s:Finset (Link n)):=∫x,val k a T e x*K k a T s x ∂law n T
lemma unit_int {n:ℕ}{T:ℝ}(hT:1≤T)(F:Vec n→ℝ)(hc:Continuous F)(h:∀x,0≤F x ∧ F x≤1):Integrable F (law n T):=by
  letI:=probability n hT;apply (integrable_const (μ:=law n T) (1:ℝ)).mono' hc.aestronglyMeasurable
  exact .of_forall fun x=>by rw [Real.norm_of_nonneg (h x).1];exact (h x).2
lemma tagged_int {n:ℕ}(k a:ℝ){T:ℝ}(hT:1≤T)(e:Link n)(s:Finset (Link n)):Integrable (fun x=>val k a T e x*K k a T s x) (law n T):=by
  apply unit_int hT _ ((edge_cont ..).mul (K_cont ..));intro x
  exact ⟨mul_nonneg (edge_range ..).1 (K_bounds ..).1,mul_le_one₀ (edge_range ..).2 (K_bounds ..).1 (K_bounds ..).2⟩
lemma pair_int {n:ℕ}(k a:ℝ){T:ℝ}(hT:1≤T)(e d:Link n):Integrable (fun x=>val k a T e x*val k a T d x) (law n T):=by
  apply unit_int hT _ ((edge_cont ..).mul (edge_cont ..));intro x
  exact ⟨mul_nonneg (edge_range ..).1 (edge_range ..).1,mul_le_one₀ (edge_range ..).2 (edge_range ..).1 (edge_range ..).2⟩
lemma insert_eq {n:ℕ}(k a:ℝ){T:ℝ}(hT:1≤T)(e:Link n){s:Finset (Link n)}(he:e∉s):
    P k a T (insert e s)=P k a T s-taggedP k a T e s:=by
  have h(x:Vec n):K k a T (insert e s) x = K k a T s x-val k a T e x*K k a T s x:=by simp only [K,Finset.prod_insert he];ring
  unfold P taggedP;simp_rw [h];rw [integral_sub (K_int k a hT s) (tagged_int k a hT e s)]
lemma local_errors {n:ℕ}{k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ){e:Link (n+2)}{s:Finset (Link (n+2))}
    (he:e∈edges (n+2))(hs:s⊆edges (n+2))(hne:e∉s):
    let H:=P k a T (far e s)-P k a T s
    let J:=taggedP k a T e (far e s)-taggedP k a T e s
    let d:ℝ:=(near e s).card
    (0≤H ∧ H≤d*chance k a T) ∧ (0≤J ∧ J≤d*bound k a T^2):=by
  dsimp only
  let μ:=law (n+2) T
  let nn:=near e s
  let ff:=far e s
  let h(x:Vec (n+2)):=K k a T ff x-K k a T s x
  let j(x:Vec (n+2)):=val k a T e x*K k a T ff x-val k a T e x*K k a T s x
  have hi:Integrable h μ:=(K_int k a hT ff).sub (K_int k a hT s)
  have ji:Integrable j μ:=(tagged_int k a hT e ff).sub (tagged_int k a hT e s)
  have hE:(∫x,h x ∂μ)=P k a T (far e s)-P k a T s:=integral_sub (K_int k a hT ff) (K_int k a hT s)
  have jE:(∫x,j x ∂μ)=taggedP k a T e (far e s)-taggedP k a T e s:=integral_sub (tagged_int k a hT e ff) (tagged_int k a hT e s)
  rw [←hE,←jE]
  have hh(x:Vec (n+2)):0≤h x ∧ h x≤∑d∈nn,val k a T d x:=difference k a T e s x
  have jj(x:Vec (n+2)):0≤j x ∧ j x≤∑d∈nn,val k a T e x*val k a T d x:=by
    change 0≤val k a T e x*K k a T ff x-val k a T e x*K k a T s x ∧ _;rw [←mul_sub]
    have h1:0≤val k a T e x:=(edge_range ..).1
    change _ ∧ val k a T e x*K k a T ff x-val k a T e x*K k a T s x≤_
    rw [←mul_sub,←Finset.mul_sum];exact ⟨mul_nonneg h1 (hh x).1,mul_le_mul_of_nonneg_left (hh x).2 h1⟩
  have hfin(d)(hd:d∈nn):d∈s:=(Finset.mem_filter.mp hd).1
  constructor
  · refine ⟨integral_nonneg fun x=>(hh x).1,?_⟩
    apply (integral_mono hi (integrable_finsetSum nn (fun d _=>val_int k a hT d)) (fun x=>(hh x).2)).trans_eq
    rw [integral_finsetSum nn (fun d _=>val_int k a hT d)]
    have heq(d)(hd:d∈nn):(∫x,val k a T d x ∂μ)=chance k a T:=first hk hT a (edges_lt (hs (hfin d hd)))
    rw [Finset.sum_congr rfl heq,Finset.sum_const,nsmul_eq_mul]
  · refine ⟨integral_nonneg fun x=>(jj x).1,?_⟩
    apply (integral_mono ji (integrable_finsetSum nn (fun d _=>pair_int k a hT e d)) (fun x=>(jj x).2)).trans
    rw [integral_finsetSum nn (fun d _=>pair_int k a hT e d)]
    have hb(d)(hd:d∈nn):(∫x,val k a T e x*val k a T d x ∂μ)≤bound k a T^2:=
      second hk hT a (edges_lt he) (edges_lt (hs (hfin d hd))) (fun eq=>hne (eq ▸ hfin d hd))
    apply (Finset.sum_le_sum hb).trans_eq;rw [Finset.sum_const,nsmul_eq_mul]
theorem insert_error {n:ℕ}{k T:ℝ}(hk:0<k)(hT:1≤T)(a:ℝ){e:Link (n+2)}{s:Finset (Link (n+2))}
    (he:e∈edges (n+2))(hs:s⊆edges (n+2))(hne:e∉s):
    |P k a T (insert e s)-(1-chance k a T)*P k a T s|≤((near e s).card:ℝ)*bound k a T^2:=by
  let p:=chance k a T
  let b:=bound k a T
  let d:ℝ:=(near e s).card
  have F:=K_cont k a T (far e s)
  have hbF(x:Vec (n+2)):|K k a T (far e s) x|≤1:=by rw [abs_of_nonneg (K_bounds ..).1];exact (K_bounds ..).2
  have hf:taggedP k a T e (far e s)=p*P k a T (far e s):=by
    unfold taggedP P;rw [raw_law _ hT,raw_law _ hT];exact independent_pair hk hT a (edges_lt he).ne _ F hbF (K_far k a T e s)
  have hh:=local_errors hk hT a he hs hne
  rw [hf] at hh
  have hp:=chance_bounds hk hT a
  have hd:0≤d:=Nat.cast_nonneg _
  have hpb:d*p^2≤d*b^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1 hp.2.2 2) hd
  have h1:=mul_nonneg hp.1 hh.1.1
  have h2:=mul_le_mul_of_nonneg_left hh.1.2 hp.1
  rw [insert_eq k a hT e hne,abs_le]
  change - (d*b^2) ≤ P k a T s-taggedP k a T e s-(1-p)*P k a T s ∧ _≤d*b^2
  change (0≤_ ∧ _≤d*p) ∧ (0≤p*_ - _ ∧ _≤d*b^2) at hh
  change p*_≤p*(d*p) at h2
  constructor <;> nlinarith only [hh.2.1,hh.2.2,h1,h2,hpb]
end AdS4CFT3.MassGas.Edge.Birthday
