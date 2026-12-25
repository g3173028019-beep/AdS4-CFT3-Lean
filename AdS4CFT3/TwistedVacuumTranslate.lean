import AdS4CFT3.TwistedVacuumProbeMesh
/-! # Uniform translated microscopic strip bounds
The translated triangular kernel pairs the two shifted window density
profiles in L². Translation leaves each squared norm invariant; therefore
every near-neighbor shell, however far from the origin, is bounded by
the same zero-separation pair statistic. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset MeasureTheory Set Real
def crossWindow {N:ℕ}(x y:Fin N→ℝ)(t:ℝ):ℝ:=∑i,∑j,overlap t |x i-y j|
private theorem winInt(x t:ℝ):Integrable (window x t):=by unfold window;rw [integrable_indicator_iff measurableSet_Ioc];exact (continuousOn_const.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self
private theorem winProdInt(x y t:ℝ):Integrable (fun z=>window x t z*window y t z):=by
  have e:(fun z=>window x t z*window y t z)=(Ioc x (x+t)).indicator (window y t):=by funext z;by_cases h:z∈Ioc x (x+t) <;>simp [window,Set.indicator,h]
  rw [e];exact (winInt y t).indicator measurableSet_Ioc
private theorem winCross {N:ℕ}(x y:Fin N→ℝ)(t:ℝ):
    Integrable (fun z=>(∑i,window (x i) t z)*(∑j,window (y j) t z)) ∧
    (∫z:ℝ,(∑i,window (x i) t z)*(∑j,window (y j) t z))=crossWindow x y t:=by
  let F:=fun z:ℝ=>∑i:Fin N,∑j:Fin N,window (x i) t z*window (y j) t z
  have e:(fun z=>(∑i,window (x i) t z)*(∑j,window (y j) t z))=F:=by funext z;exact Finset.sum_mul_sum ..
  rw [e];constructor
  · exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>winProdInt _ _ _))
  unfold F crossWindow;rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>winProdInt (x i) (y j) t))]
  simp_rw [integral_finsetSum _ (fun j _=>winProdInt _ (y j) t),window_gram]
theorem translated_window {N:ℕ}(r:Fin N→ℝ)(c t:ℝ):crossWindow r (fun j=>r j+c) t≤crossWindow r r t:=by
  let y:=fun j=>r j+c;let f:=fun z=>∑i,window (r i) t z;let g:=fun z=>∑i,window (y i) t z
  have a:=winCross r r t;have b:=winCross y y t;have d:=winCross r y t
  have op:(fun z:ℝ=>2*(f z*g z))≤(fun z=>f z*f z+g z*g z):=fun z=>by nlinarith only [sq_nonneg (f z-g z)]
  have ineq:=integral_mono (d.1.const_mul 2) (a.1.add b.1) op
  change (∫z:ℝ,2*(f z*g z))≤∫z:ℝ,f z*f z+g z*g z at ineq
  rw [integral_const_mul,integral_add a.1 b.1,d.2,a.2,b.2] at ineq
  have tr:crossWindow y y t=crossWindow r r t:=by unfold crossWindow;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp [y];rw [add_sub_add_right_eq_sub]
  rw [tr] at ineq;linarith
def strip (m s:ℝ):ℝ:=if m≤s ∧ s<m+1 then 1 else 0
theorem strip_nonneg (m s:ℝ):0≤strip m s:=by unfold strip;split <;>norm_num
theorem strip_total {N:ℕ}(r:Fin N→ℝ)(m:ℝ):(∑i,∑j,strip m |r i-r j|)≤2*(∑i,∑j,probe 3 |r i-r j|):=by
  have point(i j:Fin N):strip m |r i-r j|≤overlap 2 |r i-(r j+m)|+overlap 2 |r i-(r j+(-m))|:=by
    unfold strip;split_ifs with h
    · rcases le_or_gt 0 (r i-r j) with a|a
      · rw [abs_of_nonneg a] at h
        have v:|r i-(r j+m)|≤1:=abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
        unfold overlap;linarith [le_max_left (2-|r i-(r j+m)|) 0,le_max_right (2-|r i-(r j+-m)|) 0]
      · rw [abs_of_neg a] at h
        have v:|r i-(r j+-m)|≤1:=abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
        unfold overlap;linarith [le_max_right (2-|r i-(r j+m)|) 0,le_max_left (2-|r i-(r j+-m)|) 0]
    · exact add_nonneg (le_max_right ..) (le_max_right ..)
  have D:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>point i j))
  simp only [sum_add_distrib] at D
  have p(s:ℝ)(sp:0≤s):overlap 2 s≤probe 3 s:=by
    rw [probe_eval (by norm_num) sp];unfold overlap
    by_cases h:s≤2
    · rw [max_eq_left (by linarith:0≤2-s),max_eq_left (by linarith:0≤3-s)];nlinarith only [sq_nonneg (2-s)]
    · rw [max_eq_right (by linarith:2-s≤0)];positivity
  have c:crossWindow r r 2≤∑i,∑j,probe 3 |r i-r j|:=sum_le_sum (fun i _=>sum_le_sum (fun j _=>p _ (abs_nonneg _)))
  change _≤crossWindow r (fun j=>r j+m) 2+crossWindow r (fun j=>r j+-m) 2 at D
  linarith only [D,(translated_window r m 2).trans c,(translated_window r (-m) 2).trans c]
#print axioms strip_total
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

