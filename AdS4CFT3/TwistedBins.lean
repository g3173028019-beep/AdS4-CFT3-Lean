import AdS4CFT3.TwistedEmpirical
/-! # Quantile grid as an exact finite-volume quadrature
Averaging a finite row observable means exactly integrating its constant
cell interpolation. For interior quantiles we also prove that the available
blown-up right window goes to infinity, despite having a finite endpoint. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Finset Filter Set MeasureTheory
open scoped Topology
def bin (N:ℕ)(t:ℝ):ℕ:=⌊(N:ℝ)*t⌋₊
def origin (N i:ℕ):ℝ:=(i:ℝ)/N
def cell (N i:ℕ):Set ℝ:=Set.Ico (origin N i) (((i:ℝ)+1)/N)
def neighbours (N i:ℕ):ℕ:=N-(i+1)
def scaleN (N:ℕ):ℝ:=(Real.sqrt (N:ℝ))⁻¹
theorem bin_bounds {N:ℕ}{t:ℝ}(hN:0<N)(ht:t∈Set.Ico 0 1):
    bin N t<N ∧ origin N (bin N t)≤t ∧ t<origin N (bin N t)+1/N:=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hf:=Nat.floor_le (mul_nonneg hn.le ht.1)
  have hg:=Nat.lt_floor_add_one ((N:ℝ)*t)
  change (bin N t:ℝ)≤(N:ℝ)*t at hf;change (N:ℝ)*t<(bin N t:ℝ)+1 at hg
  refine ⟨?_,?_,?_⟩
  · have H:(bin N t:ℝ)<(N:ℝ):= hf.trans_lt (by simpa using mul_lt_mul_of_pos_left ht.2 hn)
    exact_mod_cast H
  · unfold origin;apply (div_le_iff₀ hn).2;linarith
  · unfold origin;rw [←add_div,lt_div_iff₀ hn];linarith
theorem cell_iff {N i:ℕ}(hN:0<N)(hi:i<N)(t:ℝ):
    t∈cell N i ↔ t∈Set.Ico 0 1 ∧ bin N t=i:=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hi':(i:ℝ)+1≤N:=by exact_mod_cast Nat.succ_le_of_lt hi
  change ((i:ℝ)/N≤t ∧ t<((i:ℝ)+1)/N)↔_
  rw [div_le_iff₀ hn,lt_div_iff₀ hn]
  constructor
  · rintro ⟨a,b⟩;have ht:0≤t:=by by_contra! h;have H:=mul_neg_of_neg_of_pos h hn;linarith [Nat.cast_nonneg (α:=ℝ) i]
    refine ⟨⟨ht,?_⟩,(Nat.floor_eq_iff (mul_nonneg hn.le ht)).2 ⟨by linarith,by linarith⟩⟩
    by_contra! h;have:=mul_le_mul_of_nonneg_right h hn.le;linarith
  · rintro ⟨ht,hb⟩;obtain ⟨a,b⟩:=(Nat.floor_eq_iff (mul_nonneg hn.le ht.1)).1 hb
    exact ⟨by linarith,by linarith⟩
theorem exact_cell_quadrature {N:ℕ}(hN:0<N)(row:ℕ→ℝ):
    (∫t:ℝ in Set.Ico 0 1,row (bin N t))=(1/(N:ℝ))*∑i∈range N,row i:=by
  classical
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hi:(Set.Ico (0:ℝ) 1).indicator (fun t=>row (bin N t))=
      fun t=>∑i∈range N,(cell N i).indicator (fun _=>row i) t:=by
    funext t;by_cases ht:t∈Set.Ico 0 1
    · rw [indicator_of_mem ht,Finset.sum_eq_single (bin N t),indicator_of_mem ((cell_iff hN (bin_bounds hN ht).1 _).2 ⟨ht,rfl⟩)]
      · intro i hi hn;apply indicator_of_notMem;intro hx;exact hn ((cell_iff hN (mem_range.mp hi) _).1 hx).2.symm
      · intro hh;exact (hh (mem_range.mpr (bin_bounds hN ht).1)).elim
    · rw [indicator_of_notMem ht,Finset.sum_eq_zero];intro i hi;apply indicator_of_notMem;intro hx
      exact ht ((cell_iff hN (mem_range.mp hi) _).1 hx).1
  rw [←integral_indicator measurableSet_Ico,hi,integral_finsetSum]
  · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi
    unfold cell;rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le
      (by unfold origin;gcongr;linarith : origin N i≤((i:ℝ)+1)/N)]
    unfold origin;rw [smul_eq_mul];ring
  · intro i hi;apply IntegrableOn.integrable_indicator _ measurableSet_Ico
    exact integrableOn_const (by finiteness)
theorem scaleN_limit:Tendsto scaleN atTop (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn;change 0<(Real.sqrt (N:ℝ))⁻¹;positivity
theorem origin_limit {t:ℝ}(ht:t∈Set.Ico 0 1):Tendsto (fun N=>origin N (bin N t)) atTop (𝓝 t):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  obtain ⟨_,hb,hc⟩:=bin_bounds hN ht
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hb)];linarith
theorem scaled_width {N i:ℕ}(hN:0<N)(hi:i<N):
    scaleN N*scaleN N*(neighbours N i:ℝ)=1-origin N i-1/(N:ℝ):=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hs:0<Real.sqrt N:=by positivity
  unfold scaleN neighbours origin
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,←mul_inv,←sq,Real.sq_sqrt hn.le]
  field_simp;ring
theorem window_limit {t:ℝ}(ht:t∈Set.Ico 0 1):Tendsto
    (fun N=>scaleN N*(neighbours N (bin N t):ℝ)) atTop atTop:=by
  have h1:Tendsto (fun N:ℕ=>1-origin N (bin N t)-1/(N:ℝ)) atTop (𝓝 (1-t)):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (origin_limit ht)).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply (h1.pos_mul_atTop (sub_pos.mpr ht.2) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [←scaled_width hN (bin_bounds hN ht).1]
  unfold scaleN;have hs:0<Real.sqrt N:=by positivity
  simp only [Function.comp_apply];field_simp <;>ring
#print axioms exact_cell_quadrature
#print axioms window_limit
end AdS4CFT3.Twisted

