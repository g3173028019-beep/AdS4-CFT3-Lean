import AdS4CFT3.MellinOddRROddSevenWeight
/-!
# Three exactly summed signed moments of the true odd double-pole weight

A rational telescoper for each of 1,k,k(k−1) is derived by
the exact Gamma ratio and ends in the same Wallis boundary.
This treats the negative first Gamma weight separately,
and proves the infinite sum rather than just extrapolating
a rapidly convergent numerical sample.
-/
namespace AdS4CFT3.MellinOddRROddSevenGaussMoments
open Real Filter Finset
open MellinOddRROddSevenWeight (w)
open MellinOddRROddAnalyticInputs (WallisInput)
open scoped Topology
noncomputable section

def g0 (k:ℚ):ℚ:=128/315*k^4+32/15*k^3+124/45*k^2+4/105*k
def g1 (k:ℚ):ℚ:=-16/105*k^4-4/5*k^3-8/15*k^2+52/35*k
def g2 (k:ℚ):ℚ:=-4/21*k^4+4/3*k^2-8/7*k

theorem telescope0 (k:ℕ):g0 k*w k-g0 (k+1:ℕ)*w (k+1)=w k:=by
  rw [MellinOddRROddSevenWeight.step]
  unfold g0;push_cast
  field_simp (disch:=positivity) <;> ring

theorem telescope1 (k:ℕ):g1 k*w k-g1 (k+1:ℕ)*w (k+1)=k*w k:=by
  rw [MellinOddRROddSevenWeight.step]
  unfold g1;push_cast
  field_simp (disch:=positivity) <;> ring

theorem telescope2 (k:ℕ):g2 k*w k-g2 (k+1:ℕ)*w (k+1)=k*((k:ℚ)-1)*w k:=by
  rw [MellinOddRROddSevenWeight.step]
  unfold g2;push_cast
  field_simp (disch:=positivity) <;> ring

theorem boundary0 (W:WallisInput):Tendsto (fun k:ℕ=>((g0 k*w k:ℚ):ℝ)) atTop (𝓝 (128/(315*π))) :=by
  have E:(fun k:ℕ=>((g0 k*w k:ℚ):ℝ))=fun k:ℕ=>
    (128/315:ℝ)*((k:ℝ)^4*(w k:ℝ))+(32/15:ℝ)*((k:ℝ)^3*(w k:ℝ))+
      (124/45:ℝ)*((k:ℝ)^2*(w k:ℝ))+(4/105:ℝ)*((k:ℝ)*(w k:ℝ)):=by
    funext k;unfold g0;push_cast;ring
  rw [E]
  have T:=((((MellinOddRROddSevenWeight.boundary W).const_mul (128/315:ℝ)).add
    ((MellinOddRROddSevenWeight.lower_boundary W 3 (by decide)).const_mul (32/15:ℝ))).add
    ((MellinOddRROddSevenWeight.lower_boundary W 2 (by decide)).const_mul (124/45:ℝ))).add
    ((MellinOddRROddSevenWeight.lower_boundary W 1 (by decide)).const_mul (4/105:ℝ))
  norm_num only [pow_one,mul_zero,add_zero] at T
  convert T using 1 <;> ring

theorem boundary1 (W:WallisInput):Tendsto (fun k:ℕ=>((g1 k*w k:ℚ):ℝ)) atTop (𝓝 (-16/(105*π))) :=by
  have E:(fun k:ℕ=>((g1 k*w k:ℚ):ℝ))=fun k:ℕ=>
    (-16/105:ℝ)*((k:ℝ)^4*(w k:ℝ))+(-4/5:ℝ)*((k:ℝ)^3*(w k:ℝ))+
      (-8/15:ℝ)*((k:ℝ)^2*(w k:ℝ))+(52/35:ℝ)*((k:ℝ)*(w k:ℝ)):=by
    funext k;unfold g1;push_cast;ring
  rw [E]
  have T:=((((MellinOddRROddSevenWeight.boundary W).const_mul (-16/105:ℝ)).add
    ((MellinOddRROddSevenWeight.lower_boundary W 3 (by decide)).const_mul (-4/5:ℝ))).add
    ((MellinOddRROddSevenWeight.lower_boundary W 2 (by decide)).const_mul (-8/15:ℝ))).add
    ((MellinOddRROddSevenWeight.lower_boundary W 1 (by decide)).const_mul (52/35:ℝ))
  norm_num only [pow_one,mul_zero,add_zero] at T
  convert T using 1 <;> ring

theorem boundary2 (W:WallisInput):Tendsto (fun k:ℕ=>((g2 k*w k:ℚ):ℝ)) atTop (𝓝 (-4/(21*π))) :=by
  have E:(fun k:ℕ=>((g2 k*w k:ℚ):ℝ))=fun k:ℕ=>
    (-4/21:ℝ)*((k:ℝ)^4*(w k:ℝ))+(4/3:ℝ)*((k:ℝ)^2*(w k:ℝ))+
      (-8/7:ℝ)*((k:ℝ)*(w k:ℝ)):=by
    funext k;unfold g2;push_cast;ring
  rw [E]
  have T:=(((MellinOddRROddSevenWeight.boundary W).const_mul (-4/21:ℝ)).add
    ((MellinOddRROddSevenWeight.lower_boundary W 2 (by decide)).const_mul (4/3:ℝ))).add
    ((MellinOddRROddSevenWeight.lower_boundary W 1 (by decide)).const_mul (-8/7:ℝ))
  norm_num only [pow_one,mul_zero,add_zero] at T
  convert T using 1 <;> ring

theorem telescoped {f g:ℕ→ℝ} {v:ℝ}
    (E:∀k,f k=g k-g (k+1)) (P:∀k,0≤f (k+1))
    (B:Tendsto g atTop (𝓝 v)):HasSum f (g 0-v):=by
  have T (N:ℕ):(∑k∈range N,f (k+1))=g 1-g (N+1):=by
    induction N with
    | zero=>simp
    | succ N ih=>rw [sum_range_succ,ih,E];ring
  have H:HasSum (fun k=>f (k+1)) (g 1-v):=by
    apply (hasSum_iff_tendsto_nat_of_nonneg P _).2
    simp only [T]
    exact (tendsto_const_nhds (x:=g 1)).sub (B.comp (tendsto_add_atTop_nat 1))
  convert H.zero_add using 1
  rw [E];ring

theorem gaussian0 (W:WallisInput):HasSum (fun k:ℕ=>(w k:ℝ)) (-128/(315*π)):=by
  have H:=telescoped (f:=fun k=>(w k:ℝ)) (g:=fun k=>((g0 k*w k:ℚ):ℝ))
    (fun k=>by exact_mod_cast (telescope0 k).symm)
    (fun k=>by exact_mod_cast MellinOddRROddSevenWeight.positive k) (boundary0 W)
  simpa [g0,neg_div] using H

theorem gaussian1 (W:WallisInput):HasSum (fun k:ℕ=>(k:ℝ)*(w k:ℝ)) (16/(105*π)):=by
  have H:=telescoped (f:=fun k=>(k:ℝ)*(w k:ℝ)) (g:=fun k=>((g1 k*w k:ℚ):ℝ))
    (fun k=>by exact_mod_cast (telescope1 k).symm)
    (fun k=>mul_nonneg (by positivity) (by exact_mod_cast MellinOddRROddSevenWeight.positive k)) (boundary1 W)
  simpa [g1,neg_div] using H

theorem gaussian2 (W:WallisInput):HasSum (fun k:ℕ=>(k:ℝ)*((k:ℝ)-1)*(w k:ℝ)) (4/(21*π)):=by
  have H:=telescoped (f:=fun k=>(k:ℝ)*((k:ℝ)-1)*(w k:ℝ)) (g:=fun k=>((g2 k*w k:ℚ):ℝ))
    (fun k=>by exact_mod_cast (telescope2 k).symm)
    (fun k=>by
      have K:0≤((k+1:ℕ):ℝ)-1:=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
      exact mul_nonneg (mul_nonneg (by positivity) K)
        (by exact_mod_cast MellinOddRROddSevenWeight.positive k)) (boundary2 W)
  simpa [g2,neg_div] using H

#print axioms gaussian0
#print axioms gaussian1
#print axioms gaussian2
end
end AdS4CFT3.MellinOddRROddSevenGaussMoments
