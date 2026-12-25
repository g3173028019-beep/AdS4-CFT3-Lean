import AdS4CFT3.MellinFlatBranch
/-! # Real-energy flat-space limit of the strictly discrete AdS pole kernel -/
namespace AdS4CFT3.MellinFlatReal
open Real MeasureTheory Set Filter MellinFlatPoleMaster MellinFlatBranch
open scoped Topology
noncomputable section
theorem nonneg {X:ℝ}(hx:0≤X)(m:ℕ):0≤term X m:=by unfold term;positivity [w_pos m]
theorem term_anti {X Y:ℝ}(hx:0≤X)(hp:X≤Y)(m:ℕ):term Y m≤term X m:=by
  unfold term;gcongr;exact w_pos m
theorem sums {X:ℝ}(hx:0≤X):Summable (term X):=by
  exact Summable.of_nonneg_of_le (nonneg hx) (term_anti (by norm_num) hx) (by simpa using (angular 0).summable)
theorem anti {X Y:ℝ}(hx:0≤X)(h:X≤Y):master Y≤master X:=
  Summable.tsum_le_tsum (term_anti hx h) (sums (hx.trans h)) (sums hx)
theorem ratio (k:ℝ)(hk:0<k):Tendsto (fun x:ℝ=>sqrt x/sqrt ((⌊x⌋₊:ℝ)+k)) atTop (𝓝 1):=by
  have f:=tendsto_nat_floor_div_atTop (R:=ℝ)
  have h:=f.add (tendsto_inv_atTop_zero.const_mul k)
  have a:Tendsto (fun x:ℝ=>((⌊x⌋₊:ℝ)+k)/x) atTop (𝓝 1):=by
    convert! h using 1
    · funext x;ring
    · ring
  have b:=a.inv₀ (by norm_num:(1:ℝ)≠0) |>.sqrt
  apply Filter.Tendsto.congr' (f₁:=fun x:ℝ=>sqrt (((⌊x⌋₊:ℝ)+k)/x)⁻¹) _ (by simpa using b)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [inv_div,sqrt_div hx.le]
theorem alternate (k:ℕ):Tendsto (fun x:ℝ=>sqrt x*master ((⌊x⌋₊+k:ℕ):ℝ)) atTop (𝓝 C):=by
  have m:=discrete.comp ((tendsto_add_atTop_nat k).comp (tendsto_nat_floor_atTop (α:=ℝ)))
  have r:=ratio ((k:ℝ)+1) (by positivity)
  have u:=r.mul m
  apply Filter.Tendsto.congr' (f₁:=fun x:ℝ=>(sqrt x/sqrt ((⌊x⌋₊:ℝ)+((k:ℝ)+1)))*(sqrt (((⌊x⌋₊+k:ℕ):ℝ)+1)*master ((⌊x⌋₊+k:ℕ):ℝ))) _ (by simpa using u)
  filter_upwards with x
  push_cast;rw [add_assoc]
  field_simp [(sqrt_pos.2 (by positivity:0<(⌊x⌋₊:ℝ)+(k+1))).ne']
theorem physical:Tendsto (fun X:ℝ=>sqrt X*master X) atTop (𝓝 C):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (alternate 1) (alternate 0)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply anti hx;push_cast;exact (Nat.lt_floor_add_one x).le
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    simp only [Nat.add_zero];exact anti (by positivity) (Nat.floor_le hx)
/-- In the Mellin convention (-s) = u rather than 2X, with u positive. -/
theorem mellin_ray:Tendsto (fun u:ℝ=>sqrt u*master (u/2)) atTop (𝓝 (sqrt 2*C)):=by
  have q:=physical.comp (tendsto_id.atTop_div_const (by norm_num:0<(2:ℝ)))
  apply Filter.Tendsto.congr' (f₁:=fun u:ℝ=>sqrt 2*(sqrt (u/2)*master (u/2))) _ (q.const_mul _)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [sqrt_div hu];field_simp
#print axioms physical
#print axioms mellin_ray
end
end AdS4CFT3.MellinFlatReal
