import AdS4CFT3.MellinOddRROddAnalyticInputs
/-!
# Exact signed double-pole radial weight at the first odd R|R shell

For m=7/2 and n=k+3/2 the actual independent Gamma ladder,
excluding its common pi, is
 (1/2)_k²/[k!(k+3)!] (k+1/2)/(k-1/2).
The first term is negative. The remaining terms are positive
and its true Wallis boundary is k⁴ w_k → 1/pi. Thus the
polynomial moments can be evaluated without truncation.
-/
namespace AdS4CFT3.MellinOddRROddSevenWeight
open Real Filter Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddRROddAnalyticInputs (WallisInput)
private abbrev gaussRow (t k:ℕ) : ℚ :=
  poch (1/2) k^2/((k.factorial:ℚ)*((k+t).factorial:ℚ))
open scoped Topology
noncomputable section

def w (k:ℕ):ℚ:=gaussRow 3 k*((k:ℚ)+1/2)/((k:ℚ)-1/2)

theorem denominator (k:ℕ):((k:ℚ)-1/2)≠0:=by
  cases k with
  | zero=>norm_num
  | succ k=>
    have N:(1:ℚ)≤((k+1:ℕ):ℚ):=by exact_mod_cast Nat.zero_lt_succ k
    linarith

theorem step (k:ℕ):
    w (k+1)=w k*((k:ℚ)+3/2)*((k:ℚ)-1/2)/(((k:ℚ)+1)*((k:ℚ)+4)):=by
  unfold w
  unfold gaussRow
  rw [poch,Nat.factorial_succ,show k+1+3=(k+3)+1 by omega,Nat.factorial_succ (k+3)]
  push_cast
  have P:((k:ℚ)-1/2)≠0:=denominator k
  have Q:((k:ℚ)+1-1/2)≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) k]
  have R:1+(k:ℚ)*2≠0:=by positivity
  have T:-1+(k:ℚ)*2≠0:=by intro E;apply P;linarith
  field_simp [P,Q,R,T]
  ring_nf
  field_simp [R,T] <;> ring

theorem first : w 0= -1/6:=by norm_num [w,gaussRow,poch,Nat.factorial]

theorem positive (k:ℕ):0≤w (k+1):=by
  unfold w gaussRow
  have E:0<(k:ℚ)+1-1/2:=by linarith [Nat.cast_nonneg (α:=ℚ) k]
  have P:0<poch (1/2) (k+1):=MellinOddKKPrimaryAngularNormalization.positive (by norm_num) _
  push_cast
  positivity

theorem reduce (k:ℕ):
    gaussRow 3 k=gaussRow 0 k/(((k:ℚ)+1)*((k:ℚ)+2)*((k:ℚ)+3)):=by
  unfold gaussRow
  simp only [Nat.add_zero,show k+3=k+2+1 by omega,Nat.factorial_succ (k+2),
    show k+2=k+1+1 by omega,Nat.factorial_succ (k+1),Nat.factorial_succ k]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem negative_ratio:
    Tendsto (fun k:ℕ=>((k:ℝ)+1/2)/((k:ℝ)-1/2)) atTop (𝓝 1):=by
  have D:Tendsto (fun k:ℕ=>(k:ℝ)-1/2) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  have E:(fun k:ℕ=>((k:ℝ)+1/2)/((k:ℝ)-1/2))=
      fun k:ℕ=>1+1/((k:ℝ)-1/2):=by
    funext k
    have Z:((k:ℝ)-1/2)≠0:=by
      cases k with
      | zero=>norm_num
      | succ k=>push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
    apply (div_eq_iff Z).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ Z]
    ring
  rw [E]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop D)

theorem pos_ratio (b:ℝ) (hb:0<b):
    Tendsto (fun k:ℕ=>(k:ℝ)/((k:ℝ)+b)) atTop (𝓝 1):=by
  have D:Tendsto (fun k:ℕ=>(k:ℝ)+b) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=b))
  have E:(fun k:ℕ=>(k:ℝ)/((k:ℝ)+b))=fun k:ℕ=>1+(-b)/((k:ℝ)+b):=by
    funext k;field_simp (disch:=positivity);ring
  rw [E]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=-b)).div_atTop D)

theorem boundary (W:WallisInput):Tendsto (fun k:ℕ=>(k:ℝ)^4*(w k:ℝ)) atTop (𝓝 (1/π)):=by
  have E:(fun k:ℕ=>(k:ℝ)^4*(w k:ℝ))=fun k:ℕ=>
    ((k:ℝ)*(gaussRow 0 k:ℝ))*((k:ℝ)/(k+1))*((k:ℝ)/(k+2))*
      ((k:ℝ)/(k+3))*(((k:ℝ)+1/2)/((k:ℝ)-1/2)):=by
    funext k;unfold w
    rw [reduce k]
    unfold gaussRow
    push_cast
    simp only [add_zero,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [E]
  have W':Tendsto (fun k:ℕ=>(k:ℝ)*(gaussRow 0 k:ℝ)) atTop (𝓝 (1/π)):=by
    unfold WallisInput at W
    unfold gaussRow
    norm_num at W ⊢
    convert W using 1
    funext k;ring
  have L:=(((W'.mul (pos_ratio 1 (by norm_num))).mul
    (pos_ratio 2 (by norm_num))).mul (pos_ratio 3 (by norm_num))).mul negative_ratio
  simpa using L

theorem lower_boundary (W:WallisInput) (j:ℕ) (J:j<4):
    Tendsto (fun k:ℕ=>(k:ℝ)^j*(w k:ℝ)) atTop (𝓝 0):=by
  have E:(fun k:ℕ=>(k:ℝ)^j*(w k:ℝ)) =ᶠ[atTop]
      (fun k=>(k:ℝ)^4*(w k:ℝ)/(k:ℝ)^(4-j)):=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have K:(k:ℝ)≠0:=by exact_mod_cast (show k≠0 by omega)
    have H:(k:ℝ)^4=(k:ℝ)^j*(k:ℝ)^(4-j):=by rw [←pow_add,show j+(4-j)=4 by omega]
    rw [H];field_simp [K] <;> ring
  exact (((boundary W).div_atTop ((tendsto_pow_atTop (by omega:4-j≠0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).congr' E.symm)

#print axioms boundary
#print axioms lower_boundary
end
end AdS4CFT3.MellinOddRROddSevenWeight
