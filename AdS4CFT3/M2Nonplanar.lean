import AdS4CFT3.M2PlanarWick
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Suppressing the finite nonplanar spin-two protected Wick sectors
The microscopic eigenvalues remain arbitrary until the explicit weak,
nonatomic macroscopic convergence hypothesis. No planar mesoscopic rigidity
is inferred from ordinary weak convergence. -/
namespace AdS4CFT3.M2Nonplanar
noncomputable section
open Finset Real MeasureTheory Filter Set M2PlanarWick M2PlanarGraph
open scoped Topology ENNReal BigOperators BoundedContinuousFunction
lemma K_abs (x : ℝ) : K |x|=K x := by
  unfold K;rw [←abs_of_pos pi_pos,←abs_mul,Real.cosh_abs,abs_of_pos pi_pos]
lemma K_tail (x : ℝ) : K x≤2*exp (-(π*|x|)) := by
  rw [←K_abs x];unfold K;rw [cosh_eq,Real.exp_neg];have h:=exp_pos (π*|x|)
  have h2 : 0<exp (π*|x|)+(exp (π*|x|))⁻¹ := by positivity
  field_simp [h.ne',h2.ne'];nlinarith [sq_nonneg (exp (π*|x|))]
lemma K_mono_scale (x : ℝ) {s t : ℝ} (hs : 0≤s) (ht : s≤t) : K (t*x)≤K (s*x) := by
  unfold K;apply inv_anti₀ (cosh_pos _);apply cosh_le_cosh.mpr
  simp only [abs_mul,abs_of_nonneg hs,abs_of_nonneg (hs.trans ht)]
  gcongr
lemma K_scale_zero {x : ℝ} (hx : x≠0) : Tendsto (fun n:ℕ=>K ((n:ℝ)*x)) atTop (𝓝 0) := by
  have hp : 0<π*|x|:=mul_pos pi_pos (abs_pos.mpr hx)
  have hn : Tendsto (fun n:ℕ=>(π*|x|) * (n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop hp
  have h : Tendsto (fun n:ℕ=>exp (-((π*|x|) * (n:ℝ)))) atTop (𝓝 0):=tendsto_exp_neg_atTop_nhds_zero.comp hn
  have h' : Tendsto (fun n:ℕ=>2*exp (-(π*|x| *(n:ℝ)))) atTop (𝓝 0) := by simpa only [mul_zero] using h.const_mul 2
  apply squeeze_zero (fun n=>(K_pos _).le) _ h'
  intro n;calc
    _ ≤ 2*exp (-(π*|(n:ℝ)*x|)) := K_tail _
    _ = _ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)];ring_nf

def kernelTest (t : ℝ) : ℝ×ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun z=>K (t*(z.1-z.2)),K_cont.comp (continuous_const.mul (continuous_fst.sub continuous_snd))⟩ 1 (by
    intro x y;change |K (t*(x.1-x.2))-K (t*(y.1-y.2))| ≤ 1;apply abs_le.mpr
    constructor <;> linarith [(K_pos (t*(x.1-x.2))).le,(K_pos (t*(y.1-y.2))).le,K_le (t*(x.1-x.2)),K_le (t*(y.1-y.2))])

def pairMean (μ : ProbabilityMeasure ℝ) (L : ℝ) :=
  ∫ z:ℝ×ℝ,kernelTest L z ∂((μ.prod μ : ProbabilityMeasure _) : Measure _)
lemma distLaw_zero (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    Tendsto (fun n:ℕ=>pairMean μ n) atTop (𝓝 0) := by
  have hae : ∀ᵐ z:ℝ×ℝ ∂((μ.prod μ : ProbabilityMeasure _) : Measure _),z.1≠z.2 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    apply (Measure.ae_prod_iff_ae_ae (p:=fun z:ℝ×ℝ=>z.1≠z.2) ((isClosed_eq continuous_fst continuous_snd).measurableSet.compl)).2
    apply ae_of_all;intro x;filter_upwards [Measure.ae_ne (μ:Measure ℝ) x] with y hy using hy.symm
  have lim := tendsto_integral_of_dominated_convergence (μ:=((μ.prod μ : ProbabilityMeasure _) : Measure _)) (fun _ : ℝ×ℝ=>(1:ℝ))
    (fun n:ℕ=>(kernelTest n).continuous.aestronglyMeasurable)
    (integrable_const 1) (fun n=>ae_of_all _ fun z=>by
      change ‖K ((n:ℝ)*(z.1-z.2))‖≤1;rw [Real.norm_eq_abs,abs_of_nonneg (K_pos _).le];exact K_le _)
    (f:=fun _ : ℝ×ℝ=>(0:ℝ)) (by filter_upwards [hae] with z hz using K_scale_zero (sub_ne_zero.mpr hz))
  simpa [pairMean] using lim

theorem moving_pair_vanishes {μs : ℕ→ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)]
    (weak : Tendsto μs atTop (𝓝 μ)) {L : ℕ→ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n=>pairMean (μs n) (L n)) atTop (𝓝 0) := by
  have w2 : Tendsto (fun n=>(μs n).prod (μs n)) atTop (𝓝 (μ.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (weak.prodMk_nhds weak)
  apply tendsto_order.mpr;constructor
  · intro a ha;exact .of_forall fun n=>ha.trans_le (integral_nonneg fun z=>(K_pos _).le)
  · intro ε he
    obtain ⟨u,hu⟩:∃u:ℕ,pairMean μ u < ε := ((distLaw_zero μ).eventually_lt_const he).exists
    have H:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp w2 (kernelTest u)
    filter_upwards [H.eventually_lt_const hu,hL.eventually_ge_atTop (u:ℝ)] with n hn hbig
    refine lt_of_le_of_lt (integral_mono ((kernelTest (L n)).integrable _) ((kernelTest u).integrable _) ?_) hn
    intro z;exact K_mono_scale _ (Nat.cast_nonneg _) hbig

def empirical {N : ℕ} (σ : Fin (N+1)→ℝ) : ProbabilityMeasure ℝ :=
  (ProbabilityTheory.uniformOn (univ : Set (Fin (N+1)))).toProbabilityMeasure.map σ
lemma uniform_integral {N : ℕ} (f : Fin (N+1)→ℝ) :
    (∫i,f i ∂(ProbabilityTheory.uniformOn (univ : Set (Fin (N+1)))))=((N+1:ℕ):ℝ)⁻¹*∑i,f i := by
  let μ := ProbabilityTheory.uniformOn (univ : Set (Fin (N+1)))
  have hh : μ=((N+1:ℕ):ℝ≥0∞)⁻¹ • Measure.count := by
    ext s hs;change ProbabilityTheory.uniformOn (univ:Set (Fin (N+1))) s=_
    rw [ProbabilityTheory.uniformOn_univ,Measure.smul_apply];simp [div_eq_mul_inv,mul_comm]
  change (∫i,f i ∂μ)=_
  rw [hh,integral_smul_measure,integral_count];simp [ENNReal.toReal_add]

theorem empirical_pair_sum {N : ℕ} (σ : Fin (N+1)→ℝ) (L : ℝ) :
    pairMean (empirical σ) L=((N+1:ℕ):ℝ)⁻¹^2*∑i,∑j,K (L*(σ i-σ j)) := by
  unfold pairMean empirical;let P:=(ProbabilityTheory.uniformOn (univ : Set (Fin (N+1)))).toProbabilityMeasure
  have H:=ProbabilityMeasure.map_prod_map P P (measurable_of_finite σ) (measurable_of_finite σ)
  rw [H,ProbabilityMeasure.toMeasure_map,integral_map (measurable_of_finite _).aemeasurable (kernelTest L).continuous.aestronglyMeasurable]
  rw [ProbabilityMeasure.toMeasure_prod,integral_prod _ (.of_finite)]
  change (∫i,(∫ j,K (L*(σ i-σ j)) ∂(ProbabilityTheory.uniformOn (univ:Set (Fin (N+1))))) ∂(ProbabilityTheory.uniformOn (univ:Set (Fin (N+1)))))=_
  simp_rw [uniform_integral];rw [←Finset.mul_sum];ring

/-- Weak convergence of the actual one-point empirical laws to any nonatomic
probability measure suffices for vanishing of the normalized two-eigenvalue
kernel at every diverging microscopic scale. -/
theorem empirical_pair_suppression (X : ∀n:ℕ,Fin (n+1)→ℝ) {μ : ProbabilityMeasure ℝ}
    [NullSingletonClass (μ : Measure ℝ)] (weak : Tendsto (fun n=>empirical (X n)) atTop (𝓝 μ))
    {L : ℕ→ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n=>((n+1:ℕ):ℝ)⁻¹^2*∑i,∑j,K (L n*(X n i-X n j))) atTop (𝓝 0) := by
  simpa only [empirical_pair_sum] using moving_pair_vanishes weak hL

lemma paired_darts {l p} (h : Pairing l p) : ∀e∈p,e.1∈l ∧ e.2∈l := by
  induction h with
  | nil => simp
  | @cons x y l p hy hc hi ih =>
    intro e he;rcases List.mem_cons.mp he with rfl|he
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy⟩
    · obtain ⟨a,b⟩:=ih e he
      exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_erase a),List.mem_cons_of_mem _ (List.mem_of_mem_erase b)⟩
lemma paired_lookup {l p} (h : Pairing l p) (nd : l.Nodup) :
    ∀e∈p,partner p e.1=e.2 ∧ partner p e.2=e.1 := by
  induction h with
  | nil => simp
  | @cons x y l p hy hc hi ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · have hne:y≠x:=fun h=>hc (congrArg (·/4) h.symm)
      simp [partner,hne]
    · have d:=paired_darts hi e he
      have hr (i : ℕ) (h : i∈l.erase y) : i≠x ∧ i≠y := by
        exact ⟨fun e=>(List.nodup_cons.mp nd).1 (e ▸ List.mem_of_mem_erase h),fun e=>nd.of_cons.not_mem_erase (e ▸ h)⟩
      simpa [partner,(hr _ d.1).1,(hr _ d.1).2,(hr _ d.2).1,(hr _ d.2).2] using ih (nd.of_cons.erase _) e he

lemma endpoint_sum {l p} (h : Pairing l p) (f : ℕ→ℝ) :
    (p.map fun e=>f e.1+f e.2).sum=(l.map f).sum := by
  induction h with
  | nil => rfl
  | @cons x y l p hy hc hi ih =>
    have hh:=((List.perm_cons_erase hy).map f).sum_eq
    simp only [List.map_cons,List.sum_cons,ih,hh];ring
lemma diagrams_pairing {m : ℕ} {p : Diagram} (h : p∈diagrams m) : Pairing (List.range (4*m)) p :=
  (enum_iff (2*m) _ (by simp;omega) p).mp h

lemma stepBound {m : ℕ} {p : Diagram} (h : p∈diagrams m) {i : ℕ} (hi : i < 4*m) : nextFace p i < 4*m := by
  have hp:=pairing_sound (diagrams_pairing h) List.nodup_range
  exact rotBound (List.mem_range.mp ((hp.1 i (List.mem_range.mpr hi)).1))

lemma step_color {n : ℕ} [NeZero n] (p : Diagram) {I : Type*} (σ : I→ℝ) (c : Colors (faceStep n p) I)
    {i : ℕ} (hi : i < n) : liftColor σ c.1 (nextFace p i)=liftColor σ c.1 i := by
  unfold liftColor;apply congrArg σ
  have e : Fin.ofNat n i=⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [e];exact c.2 ⟨i,hi⟩

def fluxTerm (u t : ℕ→ℝ) (i : ℕ) := t (i/4)*(u i-u (rot i))
lemma flux_range (m : ℕ) (u t : ℕ→ℝ) : ((List.range (4*m)).map (fluxTerm u t)).sum=0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,List.range_add,List.map_append,List.sum_append,ih,zero_add]
    change (([0,1,2,3].map (fun j=>4*m+j)).map (fluxTerm u t)).sum=0
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,fluxTerm]
    simp [rot,Nat.add_mod,Nat.mul_mod,Nat.mul_div_cancel_left,Nat.mul_add_div,add_assoc] <;> ring

lemma time_sum_zero {m : ℕ} [NeZero (4*m)] {p : Diagram} (hp : p∈diagrams m) {I : Type*}
    (σ : I→ℝ) (c : Colors (faceStep (4*m) p) I) (t : ℕ→ℝ) :
    (p.map (fun e=>(t (e.1/4)-t (e.2/4))*(liftColor σ c.1 e.1-liftColor σ c.1 (rot e.1)))).sum=0 := by
  let u:=liftColor σ c.1
  have pa:=diagrams_pairing hp;have look:=paired_lookup pa List.nodup_range
  calc
    _ = (p.map (fun e=>fluxTerm u t e.1+fluxTerm u t e.2)).sum := by
      apply congrArg List.sum;apply List.map_congr_left;intro e he
      obtain ⟨h1,h2⟩:=look e he;obtain ⟨b1,b2⟩:=paired_darts pa e he
      have f1:=step_color p σ c (List.mem_range.mp b1);have f2:=step_color p σ c (List.mem_range.mp b2)
      change u (rot (partner p e.1))=u e.1 at f1
      change u (rot (partner p e.2))=u e.2 at f2
      rw [h1] at f1;rw [h2] at f2
      change _*(u e.1-u (rot e.1))=_
      rw [fluxTerm,fluxTerm,f1,f2];ring
    _ = _ := (endpoint_sum pa _).trans (flux_range _ _ _)

lemma sum_sub_map {α : Type*} (l:List α) (a b : α→ℝ) :
    (l.map (fun i=>a i-b i)).sum=(l.map a).sum-(l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];ring

theorem chamber_cancel {m : ℕ} [NeZero (4*m)] {p : Diagram} (hp : p∈diagrams m) {I : Type*}
    (σ : I→ℝ) (c : Colors (faceStep (4*m) p) I) (t : ℕ→ℝ) :
    wickWeight p (liftColor σ c.1) t=wickWeight p (liftColor σ c.1) (fun _=>0) := by
  rw [weight_factor,weight_factor];congr 2
  let u:=liftColor σ c.1
  have hh : (p.map (fun e=>(π-(t (e.1/4)-t (e.2/4)))*(u e.1-u (rot e.1)))).sum =
      (p.map (fun e=>π*(u e.1-u (rot e.1)))).sum -
      (p.map (fun e=>(t (e.1/4)-t (e.2/4))*(u e.1-u (rot e.1)))).sum := by
    simp_rw [sub_mul];exact sum_sub_map _ _ _
  rw [hh,time_sum_zero hp σ c t];simp [u]

def roots (n : ℕ) (p : Diagram) : Finset ℕ :=
  ((List.range n).filter (fun i=>isLeast (nextFace p) i n (nextFace p i))).toFinset
lemma root_card (n : ℕ) (p : Diagram) : (roots n p).card=faces n p := by
  rw [roots,List.toFinset_card_of_nodup (List.nodup_range.filter _),faces,List.countP_eq_length_filter]

lemma isLeast_lower (f : ℕ→ℕ) (i n j : ℕ) (h : ∀k,i≤f^[k] j) : isLeast f i n j=true := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h0 : i≤j:=h 0
    by_cases he:j=i
    · simp [isLeast,he]
    · simp only [isLeast,if_neg he,if_neg (not_lt.mpr h0)]
      exact ih _ fun k=>by simpa only [Function.iterate_succ_apply] using h (k+1)

lemma iter_bound {f : ℕ→ℕ} {n : ℕ} (H : ∀j<n,f j<n) {i : ℕ} (hi : i<n) (k : ℕ) : f^[k] i<n := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [Function.iterate_succ_apply'];exact H _ ih

/-- Every dart reaches one of the distinctly counted least orbit representatives.
This suffices for an injection of actual colorings (not a factorization ansatz). -/
lemma reaches_root {n : ℕ} (p : Diagram) (H : ∀j<n,nextFace p j<n) {i : ℕ} (hi : i<n) :
    ∃r∈roots n p,∃k,(nextFace p)^[k] i=r := by
  classical
  let f:=nextFace p
  let P (r : ℕ) := ∃k,f^[k] i=r
  have has : ∃r,P r := ⟨i,0,rfl⟩
  let r:=Nat.find has
  obtain ⟨k,hk⟩:=Nat.find_spec has
  change f^[k] i=r at hk
  have low (s : ℕ) : r≤f^[s] i:=Nat.find_min' has ⟨s,rfl⟩
  have hr : r<n:=hk ▸ iter_bound H hi k
  have root : isLeast f r n (f r)=true := by
    apply isLeast_lower;intro j
    have e : f^[j] (f r)=f^[j+1+k] i := by rw [Function.iterate_add_apply,Function.iterate_succ_apply,hk]
    rw [e];exact low _
  refine ⟨r,?_,k,hk⟩
  simpa [roots,hr] using root

def atDart {n : ℕ} [NeZero n] {I : Type*} (c : Fin n→I) (j : ℕ) : I := c (Fin.ofNat n j)
lemma iterate_color {n : ℕ} [NeZero n] {p : Diagram} (H : ∀j<n,nextFace p j<n)
    {I : Type*} (c : Colors (faceStep n p) I) {i : ℕ} (hi : i<n) (k : ℕ) :
    atDart c.1 ((nextFace p)^[k] i)=atDart c.1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'];apply Eq.trans _ ih
    have bd:=iter_bound H hi k
    let j:=((nextFace p)^[k] i)
    change c.1 (Fin.ofNat n (nextFace p j))=c.1 (Fin.ofNat n j)
    rw [show Fin.ofNat n j=⟨j,bd⟩ from Fin.ext (Nat.mod_eq_of_lt bd)]
    exact c.2 ⟨j,bd⟩

def toRoots {n : ℕ} [NeZero n] (p : Diagram) (I : Type*) :
    Colors (faceStep n p) I→(roots n p→I) := fun c r=>atDart c.1 r.val
lemma toRoots_injective {n : ℕ} [NeZero n] (p : Diagram) (H : ∀j<n,nextFace p j<n) (I : Type*) :
    Function.Injective (toRoots (n:=n) p I) := by
  intro c d e;apply Subtype.ext;funext i
  obtain ⟨r,hr,k,hk⟩:=reaches_root p H i.isLt
  have eq:=congrFun e ⟨r,hr⟩
  change atDart c.1 r=atDart d.1 r at eq
  rw [←hk,iterate_color H c i.isLt k,iterate_color H d i.isLt k] at eq
  simpa [atDart,Fin.ext_iff] using eq

theorem matrix_card_le {m : ℕ} [NeZero (4*m)] {p : Diagram} (hp : p∈diagrams m) (N : ℕ) :
    Fintype.card (Colors (faceStep (4*m) p) (Fin N)) ≤ N^(faces (4*m) p) := by
  have hh:=Fintype.card_le_of_injective _ (toRoots_injective p (fun _ h=>stepBound hp h) (Fin N))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,root_card] using hh
def route (f : ℕ→ℕ) : ℕ→ℕ→List ℕ
 | 0,_ => []
 | n+1,i => i::route f n (f i)
def hit (n : ℕ) (d : Diagram) (i : ℕ) :=
  (route (nextFace d) n i).find? (fun r=>isLeast (nextFace d) r n (nextFace d r))
def edgeDetect (n : ℕ) (d : Diagram) (i : ℕ) :=
  match hit n d i,hit n d (rot i) with
  | some a,some b => a != b
  | _,_ => false
def sources (d : Diagram) := d.map Prod.fst
def checkThree (d : Diagram) :=
  let f:=faces 12 d
  if f=3 then ((sources d).take 4 == [0,1,2,3]) && (List.range 4).any (edgeDetect 12 d)
  else (f==1 || f==5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bit_blocks (b : Fin 8) : (block (b.val+4)).all checkThree=true := by fin_cases b <;> decide +kernel
lemma bit_three : (diagrams 3).all checkThree=true := by
  have h (i : ℕ) (lo : 4 ≤ i) (hi : i < 12) : (block i).all checkThree=true := by
    simpa only [Nat.sub_add_cancel lo] using bit_blocks ⟨i-4,by omega⟩
  rw [three_decomp];simp (disch := decide) only [List.flatMap_cons,List.flatMap_nil,List.all_append,List.all_nil,h,Bool.and_self]
set_option maxHeartbeats 0 in
lemma bit_two : (diagrams 2).all (fun d=>faces 8 d==2 || faces 8 d==4)=true := by decide +kernel

lemma visit (f : ℕ→ℕ) (n i k : ℕ) (hk : k∈route f n i) : ∃j,f^[j] i=k := by
  induction n generalizing i with
  | zero => simp [route] at hk
  | succ n ih =>
    rcases List.mem_cons.mp hk with rfl|hm
    · exact ⟨0,rfl⟩
    · obtain ⟨j,hj⟩:=ih (f i) hm;exact ⟨j+1,by simpa [Function.iterate_succ_apply] using hj⟩
lemma hit_correct {n i r : ℕ} {d : Diagram} (H : ∀j<n,nextFace d j<n) (hi : i<n) (hh : hit n d i=some r) :
    r∈roots n d ∧ ∃j,(nextFace d)^[j] i=r := by
  have ok:=List.find?_some hh
  obtain ⟨j,hj⟩:=visit _ _ _ _ (List.mem_of_find?_eq_some hh)
  obtain hr : r<n := hj ▸ iter_bound H hi j
  exact ⟨by simpa [roots,hr] using ok,j,hj⟩

lemma witnesses {d : Diagram} (mem : d∈diagrams 3) (hc : faces 12 d=3) :
    (sources d).take 4=[0,1,2,3] ∧
    ∃i<4,∃r∈roots 12 d,∃s∈roots 12 d,r≠s ∧ (∃a,(nextFace d)^[a] i=r) ∧ (∃b,(nextFace d)^[b] (rot i)=s) := by
  have hb:=List.all_eq_true.mp bit_three d mem
  simp only [checkThree,hc,if_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at hb
  obtain ⟨hf,i,hi,hed⟩:=hb
  refine ⟨hf,i,hi,?_⟩
  unfold edgeDetect at hed;split at hed
  next a b ha hb =>
    obtain ⟨hra,ea⟩:=hit_correct (fun _ h=>stepBound mem h) (by omega : i < 12) ha
    obtain ⟨hrb,eb⟩:=hit_correct (fun _ h=>stepBound mem h) (rotBound (m:=3) (by omega)) hb
    exact ⟨a,hra,b,hrb,by simpa using hed,ea,eb⟩
  next => contradiction
lemma face_cases_two {d : Diagram} (h : d∈diagrams 2) : faces 8 d=2 ∨ faces 8 d=4 := by
  simpa only [Bool.or_eq_true,beq_iff_eq] using List.all_eq_true.mp bit_two d h
lemma face_cases_three {d : Diagram} (h : d∈diagrams 3) : faces 12 d=1 ∨ faces 12 d=3 ∨ faces 12 d=5 := by
  by_cases e:faces 12 d=3
  · exact Or.inr (Or.inl e)
  · have hh:=List.all_eq_true.mp bit_three d h;simpa [checkThree,e] using hh

def q (u : ℕ→ℝ) (i : ℕ) := localizedEdge 0 (u i-u (rot i))
def edgeK (u : ℕ→ℝ) (i : ℕ) := K (u i-u (rot i))
lemma q_nonneg (u : ℕ→ℝ) (i : ℕ) : 0≤q u i := by unfold q;rw [localized_edge_kernel];exact mul_nonneg (exp_pos _).le (K_pos _).le
lemma q_le (u : ℕ→ℝ) (i : ℕ) : q u i ≤ 2 := by
  simp [q,localizedEdge];linarith [Real.tanh_lt_one (π*(u i-u (rot i)))]
lemma prod_bounds (l : List α) (f : α→ℝ) {B : ℝ} (hb : 0≤B) (h : ∀ i,0≤f i ∧ f i≤B) :
    0≤(l.map f).prod ∧ (l.map f).prod≤B^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    exact ⟨mul_nonneg (h a).1 ih.1,(mul_le_mul (h a).2 ih.2 ih.1 hb).trans_eq (mul_comm _ _)⟩

lemma first_cycle (u : ℕ→ℝ) : ([0,1,2,3].map (q u)).prod=([0,1,2,3].map (edgeK u)).prod := by
  simp only [List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,q,localized_edge_kernel,sub_zero,edgeK]
  have e : π*(u 0-u (rot 0)) + π*(u 1-u (rot 1)) + π*(u 2-u (rot 2)) + π*(u 3-u (rot 3))=0 := by norm_num [rot];ring
  calc
    _ = exp (π*(u 0-u (rot 0)) + π*(u 1-u (rot 1)) + π*(u 2-u (rot 2)) + π*(u 3-u (rot 3)))*
       (K (u 0-u (rot 0))*(K (u 1-u (rot 1))*(K (u 2-u (rot 2))*K (u 3-u (rot 3))))) := by simp only [exp_add];ring
    _ = _ := by rw [e,exp_zero,one_mul]

lemma product_le_member (l : List α) [DecidableEq α] (f : α→ℝ) (hf : ∀i,0≤f i ∧ f i≤1) {i:α} (hi : i∈l) :
    (l.map f).prod ≤ f i := by
  rw [((List.perm_cons_erase hi).map f).prod_eq,List.map_cons,List.prod_cons]
  have h:=(prod_bounds (l.erase i) f zero_le_one hf).2
  simpa using mul_le_mul_of_nonneg_left (by simpa using h : ((l.erase i).map f).prod≤1) (hf i).1

lemma all_weight_bound {m : ℕ} [NeZero (4*m)] {d : Diagram} (hd : d∈diagrams m) {I : Type*} (σ:I→ℝ)
    (c : Colors (faceStep (4*m) d) I) (t : ℕ→ℝ) :
    0≤wickWeight d (liftColor σ c.1) t ∧ wickWeight d (liftColor σ c.1) t≤2^d.length := by
  rw [chamber_cancel hd σ c t]
  have H:=prod_bounds (d.map Prod.fst) (q (liftColor σ c.1)) (by norm_num : (0:ℝ)≤2) (fun i=>⟨q_nonneg _ i,q_le _ i⟩)
  simpa [wickWeight,List.map_map,Function.comp_def,q] using H

lemma cycle_bound {d : Diagram} (hd : d∈diagrams 3) (front : (sources d).take 4=[0,1,2,3]) {i : ℕ} (hi : i<4)
    {I : Type*} (σ:I→ℝ) (c : Colors (faceStep 12 d) I) (t : ℕ→ℝ) :
    wickWeight d (liftColor σ c.1) t ≤ 2^d.length * edgeK (liftColor σ c.1) i := by
  let u:=liftColor σ c.1
  rw [chamber_cancel hd σ c t]
  have eq : wickWeight d u (fun _=>0)=((sources d).map (q u)).prod := by simp [wickWeight,sources,q,List.map_map,Function.comp_def]
  rw [eq,←List.take_append_drop 4 (sources d),List.map_append,List.prod_append,front,first_cycle]
  have he : ([0,1,2,3].map (edgeK u)).prod≤edgeK u i :=
    product_le_member _ _ (fun j=>⟨(K_pos _).le,K_le _⟩) (by change i∈List.range 4;exact List.mem_range.mpr hi)
  have ht:=prod_bounds ((sources d).drop 4) (q u) (by norm_num : (0:ℝ)≤2) (fun i=>⟨q_nonneg _ i,q_le _ i⟩)
  rw [mul_comm (2^d.length)]
  apply mul_le_mul he _ ht.1 (K_pos _).le
  apply ht.2.trans;apply pow_le_pow_right₀ (by norm_num);simp [sources]

theorem matrix_uniform {m : ℕ} [NeZero (4*m)] {d : Diagram} (hd : d∈diagrams m) (N : ℕ) (σ:Fin N→ℝ) (t : ℕ→ℝ) :
    0≤matrixSum (n:=4*m) d σ t ∧ matrixSum (n:=4*m) d σ t ≤ 2^d.length*(N:ℝ)^(faces (4*m) d) := by
  constructor
  · apply Finset.sum_nonneg;intro c _;exact (all_weight_bound hd σ c t).1
  · calc
      _ ≤ ∑ _c:Colors (faceStep (4*m) d) (Fin N),(2:ℝ)^d.length := Finset.sum_le_sum fun c _=>(all_weight_bound hd σ c t).2
      _ = (2:ℝ)^d.length*Fintype.card (Colors (faceStep (4*m) d) (Fin N)) := by simp [mul_comm]
      _ ≤ _ := by gcongr;exact_mod_cast matrix_card_le hd N

lemma injection_sum {A B : Type*} [Fintype A] [Fintype B] (e : A→B) (inj : Function.Injective e) (f : B→ℝ) (hf : ∀b,0≤f b) :
    (∑a,f (e a))≤∑b,f b := by
  classical
  calc
    _ = ∑ b∈Finset.univ.image e,f b := (Finset.sum_image (fun _ _ _ _ h=>inj h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _=>hf z)

/-- Independently summing any three color labels while testing two of them
produces the actual N-fold degeneracy, not an independence postulate. -/
lemma sum_two_labels {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (ha : Fintype.card A=3) {r s : A} (hs : r≠s) (f:I→I→ℝ) :
    (∑g:A→I,f (g r) (g s))=(Fintype.card I:ℝ)*∑x,∑y,f x y := by
  classical
  let B:={j:A // j≠r}
  let ss:B:=⟨s,hs.symm⟩
  let D:={j:B // j≠ss}
  have hB : Fintype.card B=2:=by
    change Fintype.card {j:A // ¬ j=r}=2
    rw [Fintype.card_subtype_compl];simp [ha]
  have hD : Fintype.card D=1:=by
    change Fintype.card {j:B // ¬j=ss}=1
    rw [Fintype.card_subtype_compl];simp [hB]
  let e := Equiv.funSplitAt r I
  let e' := Equiv.funSplitAt ss I
  have ev (z:I×(B→I)) : f ((e.symm z) r) ((e.symm z) s)=f z.1 (z.2 ss) := by
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt,hs.symm,ss]
  have ev' (x:I) (z:I×(D→I)) : f x ((e'.symm z) ss)=f x z.1 := by
    simp [e',Equiv.funSplitAt,Equiv.piSplitAt]
  rw [←Equiv.sum_comp e.symm (fun g=>f (g r) (g s))]
  simp_rw [ev,Fintype.sum_prod_type]
  have inner (x:I) : (∑g:B→I,f x (g ss))=(Fintype.card I:ℝ)*∑y,f x y := by
    rw [←Equiv.sum_comp e'.symm (fun g=>f x (g ss))]
    simp_rw [ev',Fintype.sum_prod_type]
    simp [Fintype.card_fun,hD,hB,Finset.mul_sum]
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;exact inner x

theorem genus1_three_bound {d : Diagram} (hd : d∈diagrams 3) (hg : faces 12 d=3)
    (N : ℕ) (σ : Fin N→ℝ) (t : ℕ→ℝ) :
    matrixSum (n:=12) d σ t ≤ 2^d.length*(N:ℝ)*∑ a,∑ b,K (σ a-σ b) := by
  classical
  obtain ⟨front,i,hi,r,hr,s,hs,hne,⟨ka,hka⟩,⟨kb,hkb⟩⟩:=witnesses hd hg
  let R : roots 12 d:=⟨r,hr⟩
  let S : roots 12 d:=⟨s,hs⟩
  let f (g : roots 12 d→Fin N) := K (σ (g R)-σ (g S))
  have inj:=toRoots_injective d (fun _ h=>stepBound hd h) (Fin N)
  have hc : Fintype.card (roots 12 d)=3:=by rw [Fintype.card_coe,root_card,hg]
  have eq (c : Colors (faceStep 12 d) (Fin N)) : edgeK (liftColor σ c.1) i=f (toRoots d (Fin N) c) := by
    have a:=iterate_color (fun _ h=>stepBound hd h) c (by omega : i < 12) ka
    have b:=iterate_color (fun _ h=>stepBound hd h) c (rotBound (m:=3) (i:=i) (by omega)) kb
    rw [hka] at a;rw [hkb] at b
    change K (σ (atDart c.1 i)-σ (atDart c.1 (rot i)))=K (σ (atDart c.1 r)-σ (atDart c.1 s))
    rw [a,b]
  calc
    _ ≤ ∑ c:Colors (faceStep 12 d) (Fin N),2^d.length*f (toRoots d (Fin N) c) :=
      Finset.sum_le_sum fun c _=>by rw [←eq];exact cycle_bound hd front hi σ c t
    _ = 2^d.length*∑c,f (toRoots d (Fin N) c) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2^d.length*∑g,f g := by gcongr;exact injection_sum _ inj f fun g=>(K_pos _).le
    _ = _ := by
      have hh:=sum_two_labels (I:=Fin N) hc (r:=R) (s:=S) (fun H=>hne (congrArg Subtype.val H)) (fun a b=>K (σ a-σ b))
      change (2:ℝ)^d.length*_=_;rw [show (∑g,f g)=_ from hh,Fintype.card_fin];ring
/-- Positive integer rank indexed from one; avoids the nonexistent rank-zero
empirical probability measure. -/
def R (n : ℕ) : ℝ := (n+1:ℕ)
lemma R_pos (n : ℕ) : 0<R n:=by unfold R;positivity
lemma rank_atTop : Tendsto R atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
lemma inv_sqrt_rank : Tendsto (fun n=>(sqrt (R n))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp rank_atTop)
lemma inv_rank_square : Tendsto (fun n=>(R n^2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide:2≠0)).comp rank_atTop)

/-- The genus-one two-trace sector is already o(N^{5/2}) for arbitrary rank-N
eigenvalues, without a density, rigidity assumption, or even a scaling law. -/
lemma two_small {d : Diagram} (hd : d∈diagrams 2) (hg : faces 8 d=2)
    (σ : ∀n,Fin (n+1)→ℝ) (t : ℕ→ℝ) :
    Tendsto (fun n=>matrixSum (n:=8) d (σ n) t/(R n^2*sqrt (R n))) atTop (𝓝 0) := by
  have h := inv_sqrt_rank.const_mul ((2:ℝ)^d.length)
  simp only [mul_zero] at h
  apply squeeze_zero (fun n=>div_nonneg (matrix_uniform hd _ _ _).1 (by positivity [R_pos n])) _ h
  intro n
  have hc:=(matrix_uniform hd _ (σ n) t).2
  rw [hg] at hc
  calc
    _ ≤ (2^d.length*R n^2)/(R n^2*sqrt (R n)) := div_le_div_of_nonneg_right hc (by positivity [R_pos n])
    _ = _ := by field_simp [(R_pos n).ne',(sqrt_pos.mpr (R_pos n)).ne']

lemma one_face_small {d : Diagram} (hd : d∈diagrams 3) (hg : faces 12 d=1)
    (σ : ∀n,Fin (n+1)→ℝ) (t : ℕ→ℝ) :
    Tendsto (fun n=>matrixSum (n:=12) d (σ n) t/R n^3) atTop (𝓝 0) := by
  have h:=inv_rank_square.const_mul ((2:ℝ)^d.length)
  simp only [mul_zero] at h
  apply squeeze_zero (fun n=>div_nonneg (matrix_uniform hd _ _ _).1 (by positivity [R_pos n])) _ h
  intro n;have hc:=(matrix_uniform hd _ (σ n) t).2;rw [hg,pow_one] at hc
  calc
    _ ≤ (2^d.length*R n)/R n^3 := div_le_div_of_nonneg_right hc (by positivity [R_pos n])
    _ = _ := by field_simp [(R_pos n).ne']

lemma three_small {d : Diagram} (hd : d∈diagrams 3) (hg : faces 12 d=3)
    (X : ∀n,Fin (n+1)→ℝ) {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)]
    (weak : Tendsto (fun n=>empirical (X n)) atTop (𝓝 μ)) {L : ℕ→ℝ} (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) :
    Tendsto (fun n=>matrixSum (n:=12) d (fun i=>L n*X n i) t/R n^3) atTop (𝓝 0) := by
  have H:=(empirical_pair_suppression X weak hL).const_mul ((2:ℝ)^d.length)
  simp only [mul_zero] at H
  apply squeeze_zero (fun n=>div_nonneg (matrix_uniform hd _ _ _).1 (by positivity [R_pos n])) _ H
  intro n;have hb:=genus1_three_bound hd hg (n+1) (fun i=>L n*X n i) t
  simp_rw [←mul_sub] at hb
  calc
    _ ≤ (2^d.length*R n*∑a,∑b,K (L n*(X n a-X n b)))/R n^3 := div_le_div_of_nonneg_right hb (by positivity [R_pos n])
    _ = _ := by change _=(2:ℝ)^d.length*((R n)⁻¹^2*_);field_simp [(R_pos n).ne'] <;> ring

lemma list_small {α : Type*} (ds : List α) (f : α→ℕ→ℝ) (h : ∀x∈ds,Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun n=>(ds.map (fun x=>f x n)).sum) atTop (𝓝 0) := by
  induction ds with
  | nil => change Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0);exact tendsto_const_nhds
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons,add_zero] using (h x List.mem_cons_self).add (ih fun a ha=>h a (List.mem_cons_of_mem _ ha))

def omitted (m F : ℕ) := (diagrams m).filter (fun d=>faces (4*m) d != F)
def omittedSum {m : ℕ} [NeZero (4*m)] (F : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I→ℝ) (t : ℕ→ℝ) := ((omitted m F).map (fun d=>matrixSum (n:=4*m) d σ t)).sum
lemma sum_div_map (ds : List α) (f : α→ℝ) (B : ℝ) : (ds.map f).sum/B=(ds.map (fun d=>f d/B)).sum := by
  induction ds with | nil => simp | cons d ds ih => simp [add_div,ih]
theorem nonplanar_two (σ : ∀n,Fin (n+1)→ℝ) (t : ℕ→ℝ) :
    Tendsto (fun n=>omittedSum (m:=2) 4 (σ n) t/(R n^2*sqrt (R n))) atTop (𝓝 0) := by
  simp only [omittedSum,sum_div_map]
  apply list_small;intro d hd
  obtain ⟨mem,ne⟩:=List.mem_filter.mp hd
  exact two_small mem ((face_cases_two mem).resolve_right (by simpa only [bne_iff_ne] using ne)) σ t

/-- Summed over all 1664 nonplanar labelled contractions. Ordinary macroscopic
weak convergence is enough; the finer planar N³ coefficient still does not
follow from weak convergence. -/
theorem nonplanar_three (X : ∀n,Fin (n+1)→ℝ) {μ : ProbabilityMeasure ℝ} [NullSingletonClass (μ : Measure ℝ)]
    (weak : Tendsto (fun n=>empirical (X n)) atTop (𝓝 μ)) {L : ℕ→ℝ} (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) :
    Tendsto (fun n=>omittedSum (m:=3) 5 (fun i=>L n*X n i) t/R n^3) atTop (𝓝 0) := by
  simp only [omittedSum,sum_div_map]
  apply list_small;intro d hd
  obtain ⟨mem,ne⟩:=List.mem_filter.mp hd
  rcases face_cases_three mem with h|h|h
  · exact one_face_small mem h (fun n i=>L n*X n i) t
  · exact three_small mem h X weak hL t
  · simp [h] at ne
end
#print axioms nonplanar_two
#print axioms nonplanar_three
end AdS4CFT3.M2Nonplanar
