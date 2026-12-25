import AdS4CFT3.TwistedVacuumTightness
/-! # A sharp finite-window Gram lower bound, without particle ordering
The triangular kernel (t−|x−y|)_+ is the exact L² inner product of
two interval indicators of length t. Testing their total occupancy against
the containing interval gives the sharp constant in the large cell limit. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open MeasureTheory Finset Set Real
def window (x t:ℝ):ℝ→ℝ:=(Ioc x (x+t)).indicator (fun _=>1)
def overlap (t s:ℝ):ℝ:=max (t-s) 0
private theorem window_int (x t:ℝ):Integrable (window x t):=by
  unfold window;rw [integrable_indicator_iff measurableSet_Ioc]
  exact (continuousOn_const.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self
private theorem window_mass (x:ℝ){t:ℝ}(h:0≤t):(∫z:ℝ,window x t z)=t:=by
  rw [window,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le (by linarith:x≤x+t),smul_eq_mul,mul_one];ring
private theorem product (x y t:ℝ):(fun z=>window x t z*window y t z)=(Ioc (max x y) (min (x+t) (y+t))).indicator (fun _=>1):=by
  funext z
  have iff':z∈Ioc (max x y) (min (x+t) (y+t)) ↔ z∈Ioc x (x+t) ∧ z∈Ioc y (y+t):=by
    simp only [Set.mem_Ioc,max_lt_iff,le_min_iff];tauto
  by_cases h:z∈Ioc x (x+t) <;>by_cases q:z∈Ioc y (y+t) <;>simp [window,Set.indicator,iff',h,q]
private theorem product_int (x y t:ℝ):Integrable (fun z=>window x t z*window y t z):=by
  rw [product,integrable_indicator_iff measurableSet_Ioc]
  exact (continuousOn_const.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self
theorem window_gram (x y t:ℝ):(∫z:ℝ,window x t z*window y t z)=overlap t |x-y|:=by
  rw [product,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_one]
  unfold overlap;congr 1;rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr h)];ring
  · rw [max_eq_left h,min_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr h)];ring
theorem window_cell_bound {ι:Type*}(J:Finset ι)(x:ι→ℝ){u W t:ℝ}(W0:0≤W)(t0:0<t)(cell:∀i∈J,x i∈Icc u (u+W)):
    ((J.card:ℝ)*t)^2≤(W+t)*(∑i∈J,∑j∈J,overlap t |x i-x j|):=by
  let f:=fun z=>∑i∈J,window (x i) t z
  let g:=window u (W+t)
  let c:ℝ:=(J.card:ℝ)*t/(W+t)
  have pos:0<W+t:=by linarith
  have fi:Integrable f:=integrable_finsetSum _ (fun i _=>window_int (x i) t)
  have gi:Integrable g:=window_int u (W+t)
  have hsq(z:ℝ):f z^2=∑i∈J,∑j∈J,window (x i) t z*window (x j) t z:=by unfold f;rw [pow_two,Finset.sum_mul_sum]
  have fs:Integrable (fun z=>f z^2):=by
    simp_rw [hsq];exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>product_int (x i) (x j) t))
  have hf:(∫z:ℝ,f z)=(J.card:ℝ)*t:=by
    dsimp only [f];rw [integral_finsetSum _ (fun i _=>window_int (x i) t)];simp only [window_mass _ t0.le,sum_const,nsmul_eq_mul]
  have hg:(∫z:ℝ,g z)=W+t:=window_mass u pos.le
  have int_sq:(∫z:ℝ,f z^2)=∑i∈J,∑j∈J,overlap t |x i-x j|:=by
    simp_rw [hsq];rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>product_int (x i) (x j) t))]
    simp_rw [integral_finsetSum _ (fun j _=>product_int _ (x j) t),window_gram]
  have p(z:ℝ):0≤(f z^2-2*c*f z)+c^2*g z:=by
    by_cases mem:z∈Ioc u (u+(W+t))
    · have e:g z=1:=Set.indicator_of_mem mem _;rw [e];nlinarith [sq_nonneg (f z-c)]
    · have e:g z=0:=Set.indicator_of_notMem mem _
      have fz:f z=0:=by
        apply sum_eq_zero;intro i hi;apply Set.indicator_of_notMem;intro M
        exact mem ⟨(cell i hi).1.trans_lt M.1,by linarith [M.2,(cell i hi).2]⟩
      rw [e,fz];norm_num
  have z:0≤∫z:ℝ,(f z^2-2*c*f z)+c^2*g z:=integral_nonneg p
  have fi2:Integrable (fun z=>f z^2-2*c*f z):=fs.sub (fi.const_mul (2*c))
  rw [integral_add fi2 (gi.const_mul (c^2)),integral_sub fs (fi.const_mul (2*c)),
    integral_const_mul,integral_const_mul,int_sq,hf,hg] at z
  let b:ℝ:=J.card*t;let T:=W+t;let P:=∑i∈J,∑j∈J,overlap t |x i-x j|
  change 0≤P-2*(b/T)*b+(b/T)^2*T at z
  have e:P-2*(b/T)*b+(b/T)^2*T=P-b^2/T:=by field_simp [show T≠0 from pos.ne'];ring
  rw [e] at z
  change b^2≤T*P
  rw [mul_comm];exact (div_le_iff₀ pos).mp (sub_nonneg.mp z)
#print axioms window_cell_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

