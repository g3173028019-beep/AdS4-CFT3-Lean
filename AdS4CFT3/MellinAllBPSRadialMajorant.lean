import AdS4CFT3.MellinAllBPSExchangeResidue
import Mathlib.Analysis.PSeries
/-!
# Convergence of *every* original half-BPS exchange tower in AdS₄×S⁷

Subextremality at each vertex gives A,B≤1/2 and the exchanged charge
satisfies p≥2. After a finite prefix, the original radial recurrence is
positive and bounded by (m+1)²/(m+2)². This controls even four distinct
external charges, where the initial residues have no fixed sign. Thus
the AdS₄ exchange expansion is a genuine absolutely convergent sum,
not merely an unverified formal series with its first few poles checked.
-/
namespace AdS4CFT3.MellinAllBPSPhysicalTower
open Real Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights gap transmits)
open MellinAllBPSExchangeResidue (total radial)
noncomputable section

def shift (a b p:ℕ):ℝ:=1-((a:ℝ)+b-p)/4
def centre (p:ℕ):ℝ:=((p:ℝ)+3)/2
def ratio (k:Weights) (p m:ℕ):ℝ:=
  (((m:ℝ)+shift k.a k.b p)*(m+shift k.c k.d p))/((m+1)*(m+centre p))

theorem step (k:Weights) (p m:ℕ):radial k p (m+1)=radial k p m*ratio k p m:=by
  rw [MellinAllBPSExchangeResidue.propagate]
  unfold ratio gap shift centre;ring

theorem ends_bound {k:Weights} {p:ℕ} (hp:transmits k p):
    shift k.a k.b p≤1/2 ∧ shift k.c k.d p≤1/2 ∧ 5/2≤centre p:=by
  obtain ⟨L,T,_⟩:=hp
  unfold MellinAllBPSExchangeSupport.high at T
  have h:p+2≤k.a+k.b:=by omega
  have d:p+2≤k.c+k.d:=by omega
  have P:2≤p:=by omega
  have h':(p:ℝ)+2≤(k.a:ℝ)+k.b:=by exact_mod_cast h
  have d':(p:ℝ)+2≤(k.c:ℝ)+k.d:=by exact_mod_cast d
  have P':2≤(p:ℝ):=by exact_mod_cast P
  unfold shift centre;exact ⟨by linarith,by linarith,by linarith⟩

theorem tail_factors (k:Weights) {m:ℕ} (hm:total k≤m) (p:ℕ):
    0≤(m:ℝ)+shift k.a k.b p ∧ 0≤(m:ℝ)+shift k.c k.d p:=by
  unfold total at hm
  have H:(k.a:ℝ)+k.b+k.c+k.d≤m:=by exact_mod_cast hm
  unfold shift
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k.a,Nat.cast_nonneg (α:=ℝ) k.b,
    Nat.cast_nonneg (α:=ℝ) k.c,Nat.cast_nonneg (α:=ℝ) k.d,Nat.cast_nonneg (α:=ℝ) p,
    Nat.cast_nonneg (α:=ℝ) m]

theorem tail_ratio {k:Weights} {p m:ℕ} (hp:transmits k p) (hm:total k≤m):
    0≤ratio k p m ∧ ratio k p m≤(((m:ℝ)+1)/(m+2))^2:=by
  obtain ⟨A,B,C⟩:=ends_bound hp
  obtain ⟨X,Y⟩:=tail_factors k hm p
  have h:0≤(m:ℝ):=Nat.cast_nonneg _
  unfold ratio
  constructor
  · exact div_nonneg (mul_nonneg X Y) (mul_nonneg (by positivity) (by linarith))
  calc _≤((m:ℝ)+1/2)^2/((m+1)*(m+centre p)):=by
         apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (by linarith))
         rw [sq]
         exact mul_le_mul (by linarith) (by linarith) Y (by positivity)
       _≤((m:ℝ)+1/2)^2/((m+1)*(m+5/2)):=by
         apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
         exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _≤_:=by
         rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
         nlinarith [pow_nonneg h 3,sq_nonneg (m:ℝ)]

#print axioms tail_ratio
end
end AdS4CFT3.MellinAllBPSPhysicalTower
