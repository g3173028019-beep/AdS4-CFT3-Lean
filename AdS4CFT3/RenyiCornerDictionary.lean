import AdS4CFT3.RenyiCornerCusp
import AdS4CFT3.RenyiCornerModes
import AdS4CFT3.RenyiCornerLog
import AdS4CFT3.RenyiRNPhase
/-! # Charged smooth-corner Rényi coefficient from actual regulated curves
Take the quadratic displacement variation on each finite Fourier projection
of |sin(φ/2)|, remove the Abel contact regulator, then extract the logarithmic
UV harmonic cutoff. No interchange of a finite-angle limit and the replica
limit is asserted. The shape-Ward map and the FG dictionary remain explicit. -/
noncomputable section
namespace AdS4CFT3.Renyi.Corner
open Disk.Fourier Real Filter Set
open scoped Topology
def coeff(n:ℕ):ℂ:=((if n=0 then amp n/2 else amp n:ℝ):ℂ)
def raw(a:ℝ)(N:ℕ):=pairCurve a (Finset.range (N+1)) coeff
def ward(q CD a:ℝ)(N:ℕ):=CD/(2*(1-q))*(raw a N).re
def sigma(q CD:ℝ):=CD/(12*(q-1))
def BPS(q L G:ℝ):=L^2*(q+1)/(16*π*G*q)
lemma single(n:ℕ):Tendsto (fun a=>paired a (n:ℤ) (coeff n)) (𝓝[<] (1:ℝ)) (𝓝 ((kernel n/6:ℝ):ℂ)):=by
  by_cases z:n=0
  · subst n;have e:kernel 0=0:=by norm_num [kernel]
    simp only [Nat.cast_zero,e,zero_div,Complex.ofReal_zero];apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with a h1 h0
    exact (scale_zero (le_of_lt h0) h1 _).symm
  · have l:=limit_pair (Nat.pos_of_ne_zero z) (coeff n)
    have t:(2*π)^2*(|amp n|^2/2)*weight n=kernel n/6:=by
      rw [sq_abs];unfold kernel amp weight
      set d:ℝ:=4*(n:ℝ)^2-1;have d0:d≠0:=(denominators n).2.2;field_simp [pi_ne_zero,d0] <;> ring
    have c:(2*(π:ℂ))^2*((‖coeff n‖:ℂ)^2/2)*(weight n:ℂ)=((kernel n/6:ℝ):ℂ):=by
      rw [coeff,if_neg z,Complex.norm_real,Real.norm_eq_abs];exact_mod_cast t
    rwa [c] at l
lemma sum_kernel(N:ℕ):∑n∈Finset.range (N+1),(kernel n/6:ℝ)=S N/6:=by
  induction N with
  | zero=>norm_num [S,kernel]
  | succ n ih=>rw [Finset.sum_range_succ,ih,show S (n+1)=S n+kernel ((n:ℝ)+1) from Finset.sum_range_succ ..];push_cast;ring
theorem true_cutoff(N:ℕ):Tendsto (fun a=>raw a N) (𝓝[<] (1:ℝ)) (𝓝 ((S N/6:ℝ):ℂ)):=by
  have s:=tendsto_finsetSum (Finset.range (N+1)) (fun i _=>single i)
  have eq:(∑i∈Finset.range (N+1),((kernel i/6:ℝ):ℂ))=((S N/6:ℝ):ℂ):=by exact_mod_cast sum_kernel N
  rw [eq] at s;apply s.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with a h1 h0
  exact (finite_projection (le_of_lt h0) h1 _ _).symm
theorem regulated(q CD:ℝ)(N:ℕ):Tendsto (fun a=>ward q CD a N) (𝓝[<] (1:ℝ)) (𝓝 (-(sigma q CD)*S N)):=by
  have l:=(Complex.continuous_re.continuousAt.tendsto.comp (true_cutoff N)).const_mul (CD/(2*(1-q)))
  have e:CD/(2*(1-q))*(S N/6)= -(sigma q CD)*S N:=by
    unfold sigma;by_cases z:q=1
    · simp [z]
    · field_simp [sub_ne_zero.mpr z,sub_ne_zero.mpr (Ne.symm z)] <;> ring
  change Tendsto (fun a=>CD/(2*(1-q))*(raw a N).re) _ _
  simpa only [Function.comp_apply,Complex.ofReal_re,e] using l
/-- Finite constant pertains only to this Fourier cutoff, not a CFT universal term. -/
theorem smooth_corner(q CD:ℝ):
    (∀N:ℕ,Tendsto (fun a=>ward q CD a N) (𝓝[<] (1:ℝ)) (𝓝 (-(sigma q CD)*S N))) ∧
    Tendsto (fun n:ℕ=> -(sigma q CD)*S n+sigma q CD*log n) atTop
      (𝓝 (-(sigma q CD)*(eulerMascheroniConstant+2*log 2-5/2))) ∧
    Tendsto (fun n:ℕ=> (-(sigma q CD)*S n)/log n) atTop (𝓝 (-(sigma q CD))):=by
  refine ⟨regulated q CD,?_,?_⟩
  · apply (log_offset.const_mul (-(sigma q CD))).congr;intro n;ring
  · have h:=log_coefficient.const_mul (-(sigma q CD));rw [mul_one] at h
    apply h.congr;intro n;ring
theorem bps {q L G:ℝ}(hq:0<q)(h1:q≠1)(hG:0<G):sigma q (12*Twist.bps q L G/π)=BPS q L G:=by
  rw [(Twist.weights hq L G).2];unfold sigma BPS
  field_simp [hq.ne',hG.ne',pi_ne_zero,sub_ne_zero.mpr h1];ring
theorem entanglement {L G:ℝ}(hG:0<G):Tendsto (fun q=>BPS q L G) (𝓝 1) (𝓝 (π^2*CFT.Stress.central L G/24)):=by
  have c:ContinuousAt (fun q=>BPS q L G) 1:=by unfold BPS;fun_prop (disch:=positivity)
  have e:BPS 1 L G=π^2*CFT.Stress.central L G/24:=by unfold BPS CFT.Stress.central;field_simp [pi_ne_zero,hG.ne'];ring
  rw [←e];exact c.tendsto
theorem neutral_violation {q L G:ℝ}(hq:1<q)(hL:L≠0)(hG:0<G):
    ∃β:ℝ,Shape.UVcoefficient (Shape.Neutral.mode q (zero_lt_one.trans hq)) β ∧
      Twist.neutral q L G/(π*(q-1))<sigma q (Shape.General.FGgeneral q L G (Ordinary.mass (Ordinary.root q)) β):=by
  obtain ⟨β,u,h⟩:=Shape.Neutral.all_replica (zero_lt_one.trans hq) (ne_of_gt hq) hL hG
  refine ⟨β,u,?_⟩;unfold sigma
  have c:Twist.neutral q L G/(π*(q-1))=(12*Twist.neutral q L G/π)/(12*(q-1)):=by field_simp [pi_ne_zero,(sub_pos.mpr hq).ne'] <;> ring
  rw [c];exact div_lt_div_of_pos_right h (by linarith)
/-- Independent entropy at q=1: renormalized geometric RT quadratic form of finitely many Jacobi modes. -/
def rtWard(x L G:ℝ)(N:ℕ):=∑i∈Finset.range N,(amp (i+1))^2*(π*L^2/(8*G)*(Disk.endFlux (i+1:ℝ) x-Disk.perimeter (i+1:ℝ) x))
theorem rt_regulated(N:ℕ)(L:ℝ){G:ℝ}(hG:0<G):
    Tendsto (fun x=>rtWard x L G N) (𝓝[>] 0) (𝓝 (-(L^2/(8*π*G))*S N)):=by
  have h:=tendsto_finsetSum (Finset.range N) (fun i _=>(Disk.renormalized_RT (i+1:ℝ) L G).const_mul ((amp (i+1))^2))
  have e:(∑i∈Finset.range N,(amp (i+1))^2*Disk.rtCoefficient (i+1:ℝ) L G)= -(L^2/(8*π*G))*S N:=by
    unfold S;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    unfold amp Disk.rtCoefficient kernel;push_cast
    have d:4*((i:ℝ)+1)^2-1≠0:=by exact_mod_cast (denominators (i+1)).2.2
    field_simp [pi_ne_zero,hG.ne',d] <;> ring
  rw [e] at h;exact h
theorem rt_log(L:ℝ){G:ℝ}(hG:0<G):Tendsto (fun N:ℕ=> (-(L^2/(8*π*G))*S N)/log N) atTop
    (𝓝 (-(π^2*CFT.Stress.central L G/24))):=by
  have l:=log_coefficient.const_mul (-(L^2/(8*π*G)))
  have e:-(L^2/(8*π*G))*1= -(π^2*CFT.Stress.central L G/24):=by
    unfold CFT.Stress.central;field_simp [pi_ne_zero,hG.ne'] <;> ring
  rw [e] at l;apply l.congr;intro n;ring
end AdS4CFT3.Renyi.Corner
