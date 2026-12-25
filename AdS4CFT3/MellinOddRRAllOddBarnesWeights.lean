import AdS4CFT3.MellinOddRRAllOddWeight
import AdS4CFT3.MellinOddKKPrimaryAngularNormalization
/-!
# The exact extra-denominator ladder of the all-odd RR Barnes columns

At odd shell s=7+2r the Barnes exchange parameter is
x=k+r+4. An extra Barnes mode j inserts (x)_(j+1)
in the denominator. Its rational weights are generated
without truncating either infinite summation.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesWeights
open Real Filter
open scoped Topology
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddRRAllOddWeight (weight)
noncomputable section

def W (r:ℕ):ℕ→ℕ→ℚ
  | 0=>weight r
  | j+1=>fun k=>W r j k/((k:ℚ)+r+4+j)

theorem divide (r j k:ℕ):W r j k=weight r k/poch ((k:ℚ)+r+4) j:=by
  induction j with
  | zero=>simp [W,poch]
  | succ j ih=>
    simp only [W]
    rw [ih,poch]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem radial_step (r j k:ℕ):
    W r j (k+1)=W r j k*((k:ℚ)+3/2)*((k:ℚ)+r-1/2)/
      (((k:ℚ)+1)*((k:ℚ)+r+4+j)):=by
  induction j with
  | zero=>simpa only [W,Nat.cast_zero,add_zero] using MellinOddRRAllOddWeight.radial_step r k
  | succ j ih=>
    simp only [W]
    rw [ih]
    push_cast
    field_simp (disch:=positivity) <;> ring

theorem tail_nonnegative (r j k:ℕ):0≤W r j (k+1):=by
  rw [divide]
  exact div_nonneg (MellinOddRRAllOddWeight.tail_nonnegative r k)
    (positive (by positivity) _).le

theorem nonnegative (r j k:ℕ):0≤W (r+1) j k:=by
  rw [divide]
  exact div_nonneg (MellinOddRRAllOddWeight.nonnegative r k)
    (positive (by positivity) _).le

theorem lower (r j k:ℕ):((k:ℚ)+r+4+j)*W r (j+1) k=W r j k:=by
  rw [W]
  field_simp (disch:=positivity) <;> ring

theorem lower_real (r j k:ℕ):((k:ℝ)+r+4+j)*(W r (j+1) k:ℝ)=(W r j k:ℝ):=by
  exact_mod_cast lower r j k

theorem boundary (r j:ℕ):
    Tendsto (fun k:ℕ=>(k:ℝ)*(W r j k:ℝ)) atTop (𝓝 0):=by
  induction j with
  | zero=>simpa only [W,pow_one] using MellinOddRRAllOddWeight.lower_boundary r 1 (by decide)
  | succ j ih=>
    have H:Tendsto (fun k:ℕ=>(k:ℝ)+r+4+j) atTop atTop:=
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(r:ℝ)))).atTop_add
      (tendsto_const_nhds (x:=(4:ℝ)))).atTop_add (tendsto_const_nhds (x:=(j:ℝ)))
    have E:(fun k:ℕ=>(k:ℝ)*(W r (j+1) k:ℝ))=
        fun k:ℕ=>((k:ℝ)*(W r j k:ℝ))/((k:ℝ)+r+4+j):=by
      funext k;rw [W];push_cast;ring
    rw [E]
    exact ih.div_atTop H

#print axioms divide
#print axioms boundary
end
end AdS4CFT3.MellinOddRRAllOddBarnesWeights
