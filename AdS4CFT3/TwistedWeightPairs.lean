import AdS4CFT3.TwistedOrdinaryJacobian
/-! # Strict finite vector- and matter-pair sums on the open quantile trial
The pair series are inside the finite holonomy matrix. The omitted endpoint
row is bounded using a microscopic logarithmic row, including the vector
channel whose diagonal limiting phase is exactly zero. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Finset Filter Set MeasureTheory
open scoped Topology
def triangle (N:ℕ)(F:ℕ→ℕ→ℝ):ℝ:=∑i∈range N,∑l∈range (neighbours N i),F i (i+l+1)
def linLog (D a b:ℝ)(N i j:ℕ):ℝ:=realLog (a*origin N i+b*origin N j) (-D*Real.sqrt N*(origin N j-origin N i))
def openPairs (D a b:ℝ)(N:ℕ):ℝ:=triangle N (fun i j=>linLog D a b (N+1) (i+1) (j+1))
def scaleVol (N:ℕ):ℝ:=(N:ℝ)*Real.sqrt N
private theorem linCloud {D:ℝ}(hD:0<D):Cloud (fun q=>D*q) (fun _=>D) D 0:=by
  refine ⟨hD,le_rfl,fun _ _=>le_rfl,?_,continuousOn_const⟩
  intro q h;constructor
  · intro r _;apply le_of_eq;ring
  · intro r _;rw [show D*(q+r)-D*q-D*r=0 by ring];simp
theorem lin_full {D a b:ℝ}(hD:0<D)(hw:∀q∈Set.Ico (0:ℝ) 1,(a+b)*q∈Set.Icc 0 (2*Real.pi)):
    Tendsto (fun N=>triangle N (linLog D a b N)/scaleVol N) atTop
      (𝓝 (∫q:ℝ in Set.Ico 0 1,gp 1 Real.pi ((a+b)*q)/(2*D))):=by
  let X:=fun q:ℝ=>D*q
  let H:=fun n:ℕ=>fun q r:ℝ=>Real.cos (n*(a*q+b*r))
  have F:PairFields H 1:=by
    refine ⟨by norm_num,fun n q r _ _=>Real.abs_cos_le_one _,?_,?_⟩
    · intro n;refine ⟨n*|b|,by positivity,?_⟩;intro q r hq hr
      apply (Real.abs_cos_sub_cos_le _ _).trans
      rw [show (n:ℝ)*(a*q+b*(q+r))-(n:ℝ)*(a*q+b*q)=n*b*r by ring,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ :0≤(n:ℝ)),abs_of_nonneg hr.1]
    · intro n;dsimp [H];fun_prop
  have E:=microscopic_pair_limit (X:=X) (linCloud hD) F (by norm_num:0<1)
  have eval (q:ℝ)(hq:q∈Set.Ico 0 1):(∑'n:ℕ,H n q q/(n:ℝ)^(1+1))=gp 1 Real.pi ((a+b)*q)/2:=by
    dsimp only [H];rw [←add_mul];exact (di_fourier (hw q hq).1 (hw q hq).2).tsum_eq
  have vint:(∫q:ℝ in Set.Ico 0 1,1/D*(∑'n:ℕ,H n q q/(n:ℝ)^(1+1)))=∫q:ℝ in Set.Ico 0 1,gp 1 Real.pi ((a+b)*q)/(2*D):=by
    apply setIntegral_congr_fun measurableSet_Ico;intro q hq;change 1/D*(∑'n:ℕ,H n q q/(n:ℝ)^(1+1))=_;rw [eval q hq];ring
  rw [vint] at E;apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold microPairs triangle scaleVol;rw [one_div,div_eq_inv_mul];congr 1
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl
  let j:=i+l+1
  have qlt:origin N i<origin N j:=by unfold origin;apply (div_lt_div_iff_of_pos_right hn).mpr;exact_mod_cast (show i<j by dsimp [j];omega)
  have hneg:-D*Real.sqrt N*(origin N j-origin N i)<0:=mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hD) (by positivity)) (sub_pos.mpr qlt)
  have s:=real_log_series (θ:=a*origin N i+b*origin N j) hneg
  have mn (n:ℕ):microMode 1 X H N i j n=Real.cos ((n:ℝ)*(a*origin N i+b*origin N j))/(n:ℝ)*Real.exp ((n:ℝ)*(-D*Real.sqrt N*(origin N j-origin N i))):=by
    simp only [microMode,H,X,gap,pow_one];congr 2;ring
  exact (tsum_congr mn).trans s.tsum_eq
private theorem triangle_remove (F:ℕ→ℕ→ℝ)(N:ℕ):
    triangle (N+1) F=(∑l∈range N,F 0 (l+1))+triangle N (fun i j=>F (i+1) (j+1)):=by
  have en (i:ℕ):neighbours (N+1) (i+1)=neighbours N i:=by unfold neighbours;omega
  have e0:neighbours (N+1) 0=N:=by simp [neighbours]
  have pos(i l:ℕ):i+1+l+1=(i+l+1)+1:=by omega
  unfold triangle;rw [sum_range_succ',add_comm];simp only [en,e0,Nat.zero_add,pos]
private theorem deletedRow {D a b:ℝ}(hD:0<D):
    Tendsto (fun N=>(∑j∈range N,linLog D a b (N+1) 0 (j+1))/scaleVol (N+1)) atTop (𝓝 0):=by
  let h:=fun N=>scaleN (N+1)
  have hh:=scaleN_limit.comp (tendsto_add_atTop_nat 1)
  have hm:Tendsto (fun N=>h N*(N:ℝ)) atTop atTop:=by
    have H:=(window_limit (t:=0) (by constructor <;>norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [h,bin,neighbours,Function.comp_def] using H
  have er:=real_row_limit (D:=D) (κ:=b) (ψ:=fun _=>0) hD (by constructor <;>linarith [Real.pi_pos]) tendsto_const_nhds hh hm
  have hrep:=er.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply hrep.congr;intro N
  have hn:0<((N+1:ℕ):ℝ):=by positivity
  have hs:0<Real.sqrt ((N+1:ℕ):ℝ):=by positivity
  have C (j:ℕ):origin (N+1) (j+1)=h N*sample (h N) j:=by
    simpa only [origin,Nat.cast_zero,zero_div,zero_add] using (neighbour_coordinate (N:=N+1) (by omega) 0 j).symm
  change phaseRow realLog D b 0 (h N) N/((N+1:ℕ):ℝ)=_
  unfold phaseRow linLog scaleVol;simp only [origin,Nat.cast_zero,zero_div,mul_zero,zero_add,sub_zero]
  have E (j:ℕ): (↑(j+1):ℝ)/↑(N+1)=h N*sample (h N) j:=C j
  simp_rw [E];have Hs:Real.sqrt ((N+1:ℕ):ℝ)*h N=1:=mul_inv_cancel₀ hs.ne'
  have erow (j:ℕ):realLog (b*h N*sample (h N) j) (-D*sample (h N) j)=
      realLog (b*(h N*sample (h N) j)) (-D*Real.sqrt ((N+1:ℕ):ℝ)*(h N*sample (h N) j)):=by
    congr 1
    · ring
    · linear_combination D*sample (h N) j*Hs
  simp_rw [erow];dsimp only [h,scaleN];field_simp <;>simp [mul_comm]
theorem open_full_limit {D a b:ℝ}(hD:0<D)(hw:∀q∈Set.Ico (0:ℝ) 1,(a+b)*q∈Set.Icc 0 (2*Real.pi)):
    Tendsto (fun N=>openPairs D a b N/scaleVol (N+1)) atTop
      (𝓝 (∫q:ℝ in Set.Ico 0 1,gp 1 Real.pi ((a+b)*q)/(2*D))):=by
  have e:=((lin_full hD hw).comp (tendsto_add_atTop_nat 1)).sub (deletedRow (a:=a) (b:=b) hD)
  rw [sub_zero] at e;apply e.congr;intro N
  change triangle (N+1) (linLog D a b (N+1))/scaleVol (N+1)-_/scaleVol (N+1)=_
  rw [triangle_remove];unfold openPairs;ring
#print axioms open_full_limit
end AdS4CFT3.Twisted.RadialBethe
