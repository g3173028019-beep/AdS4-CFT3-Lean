import AdS4CFT3.TwistedVacuumTranslate
import AdS4CFT3.TwistedVacuumMarkedLaw
import AdS4CFT3.TwistedVectorRepulsion
/-! # Uniform exponential radial tails and control of the local crowd
The estimate sums the translated one-cell count, uniformly in rank.
In particular the vector secant crowd has bounded total on the actual
saddle scale, and marked vanishing populations have vanishing full
exponentially weighted two-point mass. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Filter
open scoped Topology
def cloudFactor (a:ℝ):ℝ:=2/(1-Real.exp (-a))
theorem exp_cloud_bound {N:ℕ}(r:Fin N→ℝ){a:ℝ}(ap:0<a):
    (∑i,∑j,Real.exp (-a*|r i-r j|))≤cloudFactor a*(∑i,∑j,probe 3 |r i-r j|):=by
  let q:=Real.exp (-a);let d:=fun i j:Fin N=>|r i-r j|;let Q:=∑i,∑j,probe 3 (d i j)
  have qp:0<q:=Real.exp_pos _;have q1:q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have Q0:0≤Q:=sum_nonneg fun i _=>sum_nonneg fun j _=>probe_nonneg (by norm_num) (abs_nonneg _)
  obtain ⟨K,hK⟩:=exists_nat_gt (2*∑i,|r i|)
  have h1(i:Fin N):|r i|≤∑j,|r j|:=single_le_sum (fun j _=>abs_nonneg (r j)) (mem_univ i)
  have p(i j:Fin N):exp (-a*d i j)≤∑n∈range K,q^n*strip n (d i j):=by
    let n:=⌊d i j⌋₊;have sp:0≤d i j:=abs_nonneg _
    have lower:(n:ℝ)≤d i j:=Nat.floor_le sp;have upper:d i j<(n:ℝ)+1:=Nat.lt_floor_add_one _
    have hi:d i j<(K:ℝ):=by dsimp only [d];linarith only [abs_sub (r i) (r j),h1 i,h1 j,hK]
    have nk:n∈range K:=mem_range.mpr (by exact_mod_cast lower.trans_lt hi)
    have b:=single_le_sum (s:=range K) (f:=fun n:ℕ=>q^n*strip n (d i j)) (fun n _=>mul_nonneg (pow_nonneg qp.le _) (strip_nonneg ..)) nk
    have eq:q^n=exp (-a*n):=by unfold q;rw [←Real.exp_nat_mul];congr 1;ring
    have z:strip n (d i j)=1:=if_pos ⟨lower,upper⟩
    rw [eq,z,mul_one] at b;exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left lower (by linarith))).trans b
  have e:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>p i j))
  have ex:(∑i,∑j,∑n∈range K,q^n*strip n (d i j))=∑n∈range K,q^n*(∑i,∑j,strip n (d i j)):=by
    calc
      _=∑i,∑n∈range K,∑j,q^n*strip n (d i j):=sum_congr rfl (fun i _=>sum_comm)
      _=∑n∈range K,∑i,∑j,q^n*strip n (d i j):=sum_comm
      _=_:=by simp only [mul_sum]
  have c:=sum_le_sum (s:=range K) (fun (n:ℕ) _=>mul_le_mul_of_nonneg_left (strip_total r (n:ℝ)) (pow_nonneg qp.le n))
  change (∑n∈range K,q^n*(∑i,∑j,strip n (d i j)))≤∑n∈range K,q^n*(2*Q) at c
  rw [←sum_mul] at c;rw [ex] at e
  have summ:=summable_geometric_of_lt_one qp.le q1
  have geo:(∑n∈range K,q^n)≤(1-q)⁻¹:=by rw [←tsum_geometric_of_lt_one qp.le q1];exact summ.sum_le_tsum _ (fun n _=>pow_nonneg qp.le _)
  apply (e.trans c).trans;apply (mul_le_mul_of_nonneg_right geo (by positivity : 0≤2*Q)).trans_eq
  unfold cloudFactor;change (1-q)⁻¹*(2*Q)=(2/(1-q))*Q;ring
def cloudBound (a:ℝ):ℝ:=cloudFactor a*probeBound 3
theorem actual_exp_bound {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N){a:ℝ}(ap:0<a):
    (∑i,∑j,exp (-a*|rpart w i-rpart w j|))/((N:ℝ)*sqrt N)≤cloudBound a:=by
  have h:=div_le_div_of_nonneg_right (exp_cloud_bound (rpart w) ap) (show 0≤(N:ℝ)*sqrt N by positivity)
  have e:=all_pair_bound S np (show 0<(3:ℝ) by norm_num)
  unfold pairObservable at e;simp only [one_mul] at e
  rw [mul_div_assoc] at h;apply h.trans;apply mul_le_mul_of_nonneg_left e
  unfold cloudFactor;exact div_nonneg (by norm_num) (sub_nonneg.mpr ((Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ap)).le))
theorem actual_total_crowd {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N):
    (∑i,localCrowd w i)/((N:ℝ)*sqrt N)≤1+cloudBound 1:=by
  have H:=actual_exp_bound S np (a:=1) (by norm_num)
  simp only [neg_mul,one_mul] at H
  have nr:0<(N:ℝ):=by exact_mod_cast np
  have o:1≤sqrt (N:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast np)
  unfold localCrowd;rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,add_div]
  apply add_le_add _ H;apply (div_le_iff₀ (mul_pos nr (Real.sqrt_pos.mpr nr))).mpr
  nlinarith [mul_le_mul_of_nonneg_left o nr.le]
def markExp {N:ℕ}(U:Finset (Fin N))(w:Point N):ℝ:=(∑i,∑j,if i∈U then exp (-|rpart w i-rpart w j|) else 0)/((N:ℝ)*sqrt N)
theorem mark_exp_truncate {N:ℕ}{w:Point N}(S:State 1 w)(np:0<N)(U:Finset (Fin N)){R:ℝ}(rp:0≤R):
    markExp U w≤markNeighbors U w R+exp (-R/2)*cloudBound (1/2):=by
  let d:=fun i j:Fin N=>|rpart w i-rpart w j|
  have p(i j:Fin N):(if i∈U then exp (-d i j) else 0)≤(if i∈U ∧ d i j≤R then (1:ℝ) else 0)+exp (-R/2)*exp (-(1/2)*d i j):=by
    by_cases h:i∈U
    · simp only [h,true_and,ite_true];split_ifs with q
      · have b:exp (-d i j)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _));linarith [mul_pos (exp_pos (-R/2)) (exp_pos (-(1/2)*d i j))]
      · rw [zero_add,←Real.exp_add];apply exp_le_exp.mpr;linarith
    · simp [h] <;>positivity
  have e:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>p i j))
  simp only [sum_add_distrib,←mul_sum] at e
  have h:=div_le_div_of_nonneg_right e (show 0≤(N:ℝ)*sqrt N by positivity)
  rw [add_div,mul_div_assoc] at h
  apply h.trans;apply add_le_add le_rfl;exact mul_le_mul_of_nonneg_left (actual_exp_bound S np (by norm_num : 0<(1/2:ℝ))) (exp_pos _).le
theorem sparse_exp_limit (w:(N:ℕ)→Point N)(S:∀N,State 1 (w N))(U:(N:ℕ)→Finset (Fin N))(van:Tendsto (fun N=>markMass (U N)) atTop (𝓝 0)):
    Tendsto (fun N=>markExp (U N) (w N)) atTop (𝓝 0):=by
  have decay:Tendsto (fun R:ℝ=>exp (-R/2)*cloudBound (1/2)) atTop (𝓝 0):=by
    have h:Tendsto (fun R:ℝ=>-(R/2)) atTop atBot:=tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num:0<(2:ℝ)))
    simpa [neg_div] using (Real.tendsto_exp_atBot.comp h).mul_const (cloudBound (1/2))
  rw [Metric.tendsto_nhds];intro ε ep;obtain ⟨R,r0,sm⟩:=((eventually_ge_atTop (0:ℝ)).and (decay.eventually_lt_const (half_pos ep))).exists
  filter_upwards [eventually_gt_atTop (0:ℕ),(sparse_neighbor_limit w S U van r0).eventually_lt_const (half_pos ep)] with N np near
  have h:=mark_exp_truncate (S N) np (U N) r0
  have z:0≤markExp (U N) (w N):=by apply div_nonneg _ (by positivity);apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;split <;>positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z];linarith
#print axioms actual_total_crowd
#print axioms sparse_exp_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

