import AdS4CFT3.MellinScalarTower
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic regular part and genuine residues of the Mellin tower
The values assigned by Lean's total division exactly at poles are irrelevant:
all residues are punctured-neighborhood limits of the actual infinite sums. -/
namespace AdS4CFT3.MellinPole
open MellinScalarTower Real Set Filter
open scoped Topology
noncomputable section

theorem far_bound (s:ℂ) (m:ℕ) (h:2*‖s‖<pole m) :
    ‖term s m‖≤2*(weight m/pole m) := by
  have hp:=pole_pos m
  have hd : pole m-‖s‖≤‖s-(pole m:ℂ)‖ :=by
    have e:=norm_sub_norm_le (pole m:ℂ) s
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_sub_rev] at e
  have hn : 0<‖s-(pole m:ℂ)‖:=by linarith
  rw [term,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos m)]
  rw [←mul_div_assoc,div_le_div_iff₀ hn hp]
  have h' : pole m≤2*‖s-(pole m:ℂ)‖:=by linarith
  nlinarith [mul_le_mul_of_nonneg_left h' (weight_pos m).le]

theorem summable (s:ℂ) : Summable (term s) := by
  apply Summable.of_norm_bounded_eventually_nat (moment₁.summable.mul_left 2)
  obtain ⟨N,hN⟩:=exists_nat_gt ‖s‖
  filter_upwards [eventually_ge_atTop N] with m hm
  apply far_bound
  unfold pole;have : (N:ℝ)≤m:=by exact_mod_cast hm
  linarith

def select (P:ℕ→Prop) [DecidablePred P] (s:ℂ) (m:ℕ) := if P m then term s m else 0
def series (P:ℕ→Prop) [DecidablePred P] (s:ℂ) := ∑' m,select P s m
theorem sel_summable (P:ℕ→Prop) [DecidablePred P] (s:ℂ) : Summable (select P s) := by
  apply Summable.of_norm_bounded (summable s).norm
  intro m;unfold select;split_ifs <;>simp

theorem analytic (P:ℕ→Prop) [DecidablePred P] (s:ℂ) (reg:∀m,P m→s≠(pole m:ℂ)) :
    DifferentiableAt ℂ (series P) s := by
  obtain ⟨N,hN⟩:=exists_nat_gt (‖s‖+1)
  have hrep : series P = fun z=>∑m∈Finset.range N,select P z m+∑'m,select P z (m+N) := by
    funext z;exact ((sel_summable P z).sum_add_tsum_nat_add N).symm
  rw [hrep]
  apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum;intro m _
    by_cases hp:P m
    · simp only [select,if_pos hp,term];fun_prop (disch:=exact sub_ne_zero.mpr (reg m hp))
    · simp only [select,if_neg hp];fun_prop
  · have htail (z:ℂ) (hz:z∈Metric.ball s 1) (m:ℕ) : 2*‖z‖<pole (m+N) :=by
      have hh:=norm_sub_norm_le z s
      rw [Metric.mem_ball,dist_eq_norm] at hz
      unfold pole;push_cast;have:=Nat.cast_nonneg (α:=ℝ) m;linarith
    let B:=Metric.ball s 1
    have hanalytic: DifferentiableOn ℂ (fun z=>∑'m,select P z (m+N)) B:=by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((moment₁.summable.mul_left 2).comp_injective (i:=fun m:ℕ=>m+N) (by intro a b h;change a+N=b+N at h;omega)) ?_ Metric.isOpen_ball ?_
      · intro m
        by_cases hp:P (m+N)
        · simp only [select,if_pos hp,term]
          intro z hz
          apply DifferentiableWithinAt.div (differentiableWithinAt_const _) (differentiableWithinAt_id.sub_const _)
          apply sub_ne_zero.mpr;intro he
          have hh:=htail z hz m
          rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pole_pos _)] at hh
          linarith [pole_pos (m+N)]
        · simp only [select,if_neg hp];fun_prop
      · intro m z hz
        by_cases hp:P (m+N)
        · simpa only [select,if_pos hp,Function.comp_apply] using far_bound z (m+N) (htail z hz m)
        · simp only [select,if_neg hp,norm_zero];exact mul_nonneg (by norm_num) (div_nonneg (weight_pos _).le (pole_pos _).le)
    exact hanalytic.differentiableAt (Metric.ball_mem_nhds _ (by norm_num))

theorem F_holomorphic {s:ℂ} (hs:∀m,s≠(pole m:ℂ)) : DifferentiableAt ℂ F s := by
  have hf:F=series (fun _=>True):= by funext z;simp [F,series,select]
  rw [hf];exact analytic (fun _=>True) s (fun m _=>hs m)

def rem (n:ℕ) := series (fun m=>m≠n)
theorem same (m n:ℕ) : (pole m:ℂ)=(pole n:ℂ) ↔ m=n := by
  rw [Complex.ofReal_inj];unfold pole;constructor
  · intro h;exact_mod_cast (show (m:ℝ)=n by linarith)
  · rintro rfl;rfl

theorem rem_holomorphic (n:ℕ) : DifferentiableAt ℂ (rem n) (pole n) :=
  analytic (fun m=>m≠n) _ (fun m h he=>h ((same _ _).mp he.symm))

theorem principal (n:ℕ) (s:ℂ) : F s=term s n+rem n s :=by
  simpa only [F,rem,series,select,ite_not] using (summable s).tsum_eq_add_tsum_ite n

theorem residue (n:ℕ) : Tendsto (fun s:ℂ=>(s-(pole n:ℂ))*F s) (𝓝[≠] (pole n:ℂ)) (𝓝 (weight n:ℂ)) := by
  have hc: ContinuousAt (fun z:ℂ=>(z-(pole n:ℂ))*rem n z) (pole n):=(continuousAt_id.sub continuousAt_const).mul (rem_holomorphic n).continuousAt
  have H':Tendsto (fun z:ℂ=>(z-(pole n:ℂ))*rem n z) (𝓝[≠] (pole n:ℂ)) (𝓝 0):=by simpa using hc.continuousWithinAt.tendsto (s:={((pole n:ℝ):ℂ)}ᶜ)
  have H'':=H'.const_add (weight n:ℂ)
  rw [add_zero] at H''
  apply H''.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h:z-(pole n:ℂ)≠0:=sub_ne_zero.mpr hz
  rw [principal n,term,mul_add];field_simp [h]

#print axioms residue
end
end AdS4CFT3.MellinPole
