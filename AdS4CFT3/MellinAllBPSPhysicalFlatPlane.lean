import AdS4CFT3.MellinAllBPSFlatNumerator
import AdS4CFT3.MellinAllBPSHighEnergyRay
/-!
# Complete leading fixed-angle limit on the actual Mellin constraint

Every original radial tower is summed before taking the limit. The
remaining sum is finite in genuine supermultiplets and SO(8) tensor
labels. The unamputated correlator scales like one power of energy;
all three allowed channels use complex directions away from real rays.
-/
namespace AdS4CFT3.MellinAllBPSPhysicalFlatPlane
open Filter Finset
open scoped Topology
open MellinAllBPSExchangeSupport (Weights pair low)
open MellinAllBPSExchangeResidue (scale ends total)
open MellinAllBPSComplexShell (Label vertex labels full pane partner)
open MellinAllBPSChannelKinematics (degree color)
open MellinAllBPSFlatNumerator (homogeneous symbol_limit)
open MellinAllBPSHighEnergyRay (mass physical_ray)
noncomputable section

def pref (N:ℝ) (k:Weights) (a:Label) (X Y Z:ℂ):ℂ:=
  let i:=a.1;let j:=a.2.1;let p:=a.2.2
  X^(degree k-i-j)*Y^i*Z^j*
  (scale N k*color k (degree k) p i j*((-1:ℝ)^(i+j+(p-low k)/2)/
      ((i.factorial:ℝ)*j.factorial*ends k p)):ℝ)

theorem polar (N:ℝ) (k:Weights) (a:Label) (X Y Z t u:ℂ):
    vertex N k a X Y Z t u=pref N k a X Y Z*MellinAllBPSComplexShell.lifted k a.2.2 a.1 a.2.1 t u:=rfl

def direct (N:ℝ) (k:Weights) (s t u X Y Z:ℂ):ℂ:=
  ∑a∈labels k,pref N k a X Y Z*homogeneous k a.2.2 a.1 a.2.1 t u*(mass k a.2.2:ℂ)/s

theorem limit_channel (N:ℝ) (k:Weights) {s:ℂ} (h:s.im≠0) (t u X Y Z:ℂ) (s₀ t₀ u₀:ℝ):
    Tendsto (fun e:ℝ=>(e:ℂ)*pane N k (s/e+s₀) (t/e+t₀) (u/e+u₀) X Y Z)
      (𝓝[≠] 0) (𝓝 (direct N k s t u X Y Z)):=by
  unfold pane direct;simp only [mul_sum]
  apply tendsto_finsetSum;intro a ha
  have A:=symbol_limit k a.2.2 a.1 a.2.1 t u t₀ u₀
  have B:=physical_ray (MellinAllBPSComplexShell.physical ha) h s₀
  have T:=(A.mul B).const_mul (pref N k a X Y Z)
  rw [show pref N k a X Y Z*(homogeneous k a.2.2 a.1 a.2.1 t u*((mass k a.2.2:ℂ)/s))=
      pref N k a X Y Z*homogeneous k a.2.2 a.1 a.2.1 t u*(mass k a.2.2:ℂ)/s by ring] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have E:(e:ℂ)≠0:=by exact_mod_cast (show e≠0 from he)
  rw [polar];field_simp [E] <;> ring

def leading (N:ℝ) (k:Weights) (s t u X Y Z:ℂ):ℂ:=
  direct N k s t u X Y Z+direct N (pair k .t) t u s Z X Y+direct N (pair k .u) u t s Y X Z

/-- s+t+u=0 holds for directions. The exact physical energy of the
third channel remains Σ/2−s/e−t/e at each nonzero scale. -/
theorem original (N:ℝ) (k:Weights) {s t u:ℂ} (h:s+t+u=0)
    (S:s.im≠0) (T:t.im≠0) (U:u.im≠0) (X Y Z:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N k (s/e) (t/e) X Y Z) (𝓝[≠] 0)
      (𝓝 (leading N k s t u X Y Z)):=by
  let c:ℝ:=(total k:ℝ)/2
  have A:=limit_channel N k S t u X Y Z 0 0 c
  have B:=limit_channel N (pair k .t) T u s Z X Y 0 c 0
  have C:=limit_channel N (pair k .u) U t s Y X Z c 0 0
  apply ((A.add B).add C).congr'
  filter_upwards with e
  have K:partner k (t/e) (s/e)=u/e+(c:ℂ):=by
    rw [show u= -s-t by linear_combination h]
    unfold partner c;push_cast;ring
  simp only [Complex.ofReal_zero,add_zero,full,K,mul_add]

#print axioms limit_channel
#print axioms original
end
end AdS4CFT3.MellinAllBPSPhysicalFlatPlane
