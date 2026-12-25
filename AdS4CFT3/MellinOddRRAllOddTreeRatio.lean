import AdS4CFT3.MellinOddRRAllOddTreeNormRatios
/-!
# Exact independent two-charge pure Einstein-square ratio at τ9

Both physical p=3 depth-one and p=5 leading vertices
are the original named all-spin tree OPE theorems.
Their squared insertions use the independently normalized
spinning Gram matrix. The result is a closed rational
ratio to the τ7 pure Einstein cut at every even spin.
-/
namespace AdS4CFT3.MellinOddRRAllOddTreeRatio
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddTreeNormRatios (L N₀ N₁ gravity0 gravity1 spin10 spin11)
open MellinOddKKFirstRadialPublishedFactor (published)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSpinningFreeNorm (spin)
noncomputable section

def polynomial (J:ℚ):ℚ:=3*J^4+48*J^3+424*J^2+1856*J+1977
def ratio (J:ℚ):ℚ:=20*(J+5)*polynomial J/
    (3*(J+2)^2*(J+6)*(J+7)*(2*J+13))

theorem coefficients {J:ℚ} (H:0≤J):
    (published J 3)^2/N₀ J+(625/9)*(L J)^2/N₁ J=ratio J:=by
  unfold published N₀ N₁ L ratio polynomial
  field_simp (disch:=positivity) <;> ring

theorem actual (l:ℕ):prediction 1 l=prediction 0 l*ratio (2*l:ℕ):=by
  rw [MellinOddRRAllOddTreeCut.one,MellinOddRRAllOddTreeCut.zero,
    MellinOddRRAllOddTreeCut.vertex3_first,MellinOddRRAllOddTreeNormRatios.leading_actual,
    gravity0,gravity1,spin10,spin11]
  have H:=coefficients (J:=((2*l:ℕ):ℚ)) (by positivity)
  have E:2*(((-576:ℚ)*(spectrum 3 0 l*published (2*l:ℕ) 3))^2/
      (spin 0 0 (2*l)*N₀ (2*l:ℕ))+
      (4800*(spectrum 3 0 l*L (2*l:ℕ)))^2/(spin 0 0 (2*l)*N₁ (2*l:ℕ)))=
      (2*((-576:ℚ)*spectrum 3 0 l)^2/spin 0 0 (2*l))*
      ((published (2*l:ℕ) 3)^2/N₀ (2*l:ℕ)+(625/9)*(L (2*l:ℕ))^2/N₁ (2*l:ℕ)):=by
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    ring
  rw [E,H]

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddTreeRatio
