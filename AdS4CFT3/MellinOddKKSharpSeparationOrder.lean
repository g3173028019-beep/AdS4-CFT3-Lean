import AdS4CFT3.MellinOddKKTwoComponentClosure
/-!
# Sharp resolution order of a two-component spin/radial fit

Normalize the boundary row and column to one. A two-component fit
then has one freely separable departure uᵢvⱼ from that unit baseline.
Matching eight entries exactly attains a ninth-entry error of order
1/p². No competing separable departure can match *all four* interior
entries with little-o(1/p²) accuracy, even with arbitrary charge-
dependent row/column vectors. This is a physical obstruction from the
actual three-channel CFT determinant, not a parameter-count heuristic.
-/
namespace AdS4CFT3.MellinOddKKSharpSeparationOrder
open Filter Real
open scoped Topology
open MellinOddKKTwoComponentClosure (pivot predicted missed telescope)
open MellinOddKKResolvedMixingInvariants (regular weighted_positive mixed_square determinant_limit invariant)
open MellinOddKKLargeChargePlaquette (square corr)
open MellinOddKKLargeChargeObservables (charge charge_positive inverse_charge)
open MellinOddKKPhysicalBlockRecovery (Expansion)
open MellinOddKKChargeValuation (oddCharge)
noncomputable section

def HasFirst (X:ℕ→ℝ):Prop:=∃a:ℝ,Tendsto (fun b=>charge b*(X b-1)) atTop (𝓝 a)

theorem unit_limit {X:ℕ→ℝ} (A:HasFirst X):Tendsto X atTop (𝓝 1) := by
  obtain ⟨a,t⟩:=A
  have L:=(inverse_charge.mono_right nhdsWithin_le_nhds).mul t
  have e (b:ℕ):(charge b)⁻¹*(charge b*(X b-1))=X b-1:=by
    rw [←mul_assoc,inv_mul_cancel₀ (charge_positive b).ne',one_mul]
  have s:Tendsto (fun b=>X b-1) atTop (𝓝 0):=by simpa only [e,zero_mul] using L
  simpa only [sub_add_cancel,zero_add] using s.add_const (1:ℝ)

theorem product {X Y:ℕ→ℝ} (A:HasFirst X) (B:HasFirst Y):HasFirst (fun b=>X b*Y b) := by
  have unit:=unit_limit B
  obtain ⟨a,x⟩:=A;obtain ⟨c,y⟩:=B
  refine ⟨a+c,?_⟩
  have t:=(x.mul unit).add y
  rw [mul_one] at t
  exact t.congr' (.of_forall (fun b=>by change charge b*(X b-1)*Y b + charge b*(Y b-1)=charge b*(X b*Y b-1);ring))

theorem side_pivots {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):
    pivot g 1 2=square g 0 0*square g 0 1 ∧ pivot g 2 1=square g 0 0*square g 1 0 := by
  have z (i j:ℕ) (d:i+j ≤ 4):g i j≠0:=(weighted_positive hp H d).ne'
  constructor <;> norm_num [pivot,square] <;>
    field_simp [z 0 1 (by decide),z 1 0 (by decide),z 1 1 (by decide)] <;> ring

theorem physical_first {G:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (G b))
    {i j:ℕ} (i0:1 ≤ i) (i2:i ≤ 2) (j0:1 ≤ j) (j2:j ≤ 2):HasFirst (fun b=>pivot (G b) i j) := by
  have u (q l:ℕ) (d:q+l ≤ 2):HasFirst (fun b=>square (G b) q l):=⟨corr l,mixed_square d H⟩
  have e (b:ℕ):=side_pivots (regular b) (H b)
  rcases (by omega : i=1 ∨ i=2) with rfl|rfl <;> rcases (by omega : j=1 ∨ j=2) with rfl|rfl
  · exact u 0 0 (by decide)
  · simpa only [(e _).1] using product (u 0 0 (by decide)) (u 0 1 (by decide))
  · simpa only [(e _).2] using product (u 0 0 (by decide)) (u 1 0 (by decide))
  · simpa only [telescope (regular _) (H _)] using
      product (product (product (u 0 0 (by decide)) (u 0 1 (by decide))) (u 1 0 (by decide))) (u 1 1 (by decide))

def finer (X Y:ℕ→ℝ):Prop:=Tendsto (fun b=>charge b^2*(X b-Y b)) atTop (𝓝 0)

theorem inherit_first {X Y:ℕ→ℝ} (original:HasFirst X) (err:finer X Y):HasFirst Y := by
  obtain ⟨a,A⟩:=original
  have diff:=(inverse_charge.mono_right nhdsWithin_le_nhds).mul err
  have v (b:ℕ):(charge b)⁻¹*(charge b^2*(X b-Y b))=charge b*(X b-Y b):=by
    field_simp [(charge_positive b).ne']
  have d:Tendsto (fun b=>charge b*(X b-Y b)) atTop (𝓝 0):=by simpa only [v,mul_zero] using diff
  refine ⟨a,?_⟩
  have w:=A.sub d
  rw [sub_zero] at w
  exact w.congr' (.of_forall (fun b=>by dsimp only;ring))

theorem product_difference {X Y U V:ℕ→ℝ} (x:HasFirst X) (u:HasFirst U)
    (XY:finer X Y) (UV:finer U V):
    Tendsto (fun b=>charge b^3*((X b-1)*(U b-1)-(Y b-1)*(V b-1))) atTop (𝓝 0) := by
  obtain ⟨a,A⟩:=u
  obtain ⟨c,C⟩:=inherit_first x XY
  have z:=(XY.mul A).add (C.mul UV)
  rw [zero_mul,mul_zero,add_zero] at z
  exact z.congr' (.of_forall (fun b=>by dsimp only;ring))

/-- The comparison class may vary arbitrarily with charge. It must use
one common pair of residual vectors for all four physical observations. -/
theorem impossible_finer {G:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (G b))
    (u v:ℕ→ℕ→ℝ):
    ¬(∀i j,1 ≤ i→i ≤ 2→1 ≤ j→j ≤ 2→finer (fun b=>pivot (G b) i j) (fun b=>1+u b i*v b j)) := by
  intro fits
  let X:=fun i j b=>pivot (G b) i j
  let Y:=fun i j b=>1+u b i*v b j
  have f (i j:ℕ) (lo:1 ≤ i) (hi:i ≤ 2) (a:1 ≤ j) (z:j ≤ 2):finer (X i j) (Y i j):=fits i j lo hi a z
  have k (i j:ℕ) (lo:1 ≤ i) (hi:i ≤ 2) (a:1 ≤ j) (z:j ≤ 2):HasFirst (X i j):=physical_first H lo hi a z
  have d:=product_difference (k 1 1 (by decide) (by decide) (by decide) (by decide))
    (k 2 2 (by decide) (by decide) (by decide) (by decide))
    (f 1 1 (by decide) (by decide) (by decide) (by decide))
    (f 2 2 (by decide) (by decide) (by decide) (by decide))
  have e:=product_difference (k 2 1 (by decide) (by decide) (by decide) (by decide))
    (k 1 2 (by decide) (by decide) (by decide) (by decide))
    (f 2 1 (by decide) (by decide) (by decide) (by decide))
    (f 1 2 (by decide) (by decide) (by decide) (by decide))
  let observable:=fun b=>charge b^3*invariant (G b)*X 1 1 b*X 2 2 b
  have Z:Tendsto observable atTop (𝓝 0):=by
    have z:=d.sub e;simp only [sub_zero] at z
    apply z.congr';filter_upwards with b
    have r:=MellinOddKKTwoComponentClosure.determinant_identity (regular b) (H b)
    unfold observable X Y;try dsimp only
    linear_combination -(charge b)^3*r
  have T:Tendsto observable atTop (𝓝 (16/15015)):=by
    have h:=((determinant_limit H).mul (unit_limit (k 1 1 (by decide) (by decide) (by decide) (by decide)))).mul
      (unit_limit (k 2 2 (by decide) (by decide) (by decide) (by decide)))
    simpa only [mul_one] using h
  have ne:=tendsto_nhds_unique Z T
  norm_num at ne

#print axioms impossible_finer
end
end AdS4CFT3.MellinOddKKSharpSeparationOrder
