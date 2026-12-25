import AdS4CFT3.MellinOddKKSpinningFreeRational
import AdS4CFT3.MellinOddKKSpinningEinsteinCut
/-!
# First three complete physical odd-twist Einstein optical towers

Precisely six charge rows enter τ=3,5,7 at any fixed even J. At these
three twists the original ACR ancillary supplies an explicit Einstein
vertex for *every* allowed charge and spin. Combining its inputs with
the true spinning free norm gives simple rational functions of J
without pretending that its tree amplitudes have been independently
re-derived at arbitrarily high spin. On the low-spin Ward wedge the
latter rederivation is explicitly joined.
-/
namespace AdS4CFT3.MellinOddKKFirstThreeEinsteinTowers
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddKKSpinningFreeRational (newFactor)
open MellinOddKKFiniteTwistSpinWedge (resolved)
open MellinOddKKFiniteTwistCutFrame (free gravity)
open MellinOddKKSpinningEinsteinCut (row pure)
open MellinOddKKCompositionQuadrature (poch)
open Finset

/-- Channel labels in shell order, then in increasing physical charge. -/
def m:Fin 6→ℕ:=![0,1,1,2,2,2]
def b:Fin 6→ℕ:=![0,0,1,0,1,2]
def scalarGram:Fin 6→ℚ:=![8/7,64/39,64/21,2048/935,10240/561,2048/165]
def vertex (j:ℚ):Fin 6→ℚ:=![
  576*(2*j+1)/(j+1),
  1920*(2*j+1)*(2*j^2+16*j+19)/((j+1)*(j+2)*(2*j+13)),
  -3200*(2*j+1)*(2*j+3)/((j+1)*(j+2)),
  768*(2*j+1)*(24*j^4+480*j^3+3140*j^2+7400*j+5451)/
    ((j+1)*(j+2)*(j+3)*(2*j+15)*(2*j+17)),
  -17920*(2*j+1)*(2*j+5)*(2*j^2+20*j+25)/((j+1)*(j+2)*(j+3)*(2*j+17)),
  12544*(2*j+1)*(2*j+3)*(2*j+5)/((j+1)*(j+2)*(j+3))]
def metric (j:ℚ):Fin 6→ℚ:=![
  8*(j+5)*(2*j+1)/35,
  32*(j+6)*(j+7)*(2*j+1)/(63*(2*j+13)),
  32*(j+6)*(j+7)*(2*j+1)*(2*j+3)/1323,
  256*(j+7)*(j+8)*(j+9)*(2*j+1)/(231*(2*j+15)*(2*j+17)),
  256*(j+7)*(j+8)*(j+9)*(2*j+1)*(2*j+5)/(2079*(2*j+17)),
  256*(j+7)*(j+8)*(j+9)*(2*j+1)*(2*j+3)*(2*j+5)/155925]
theorem labels:∀c:Fin 6,b c≤m c ∧ free (m c) (b c)=scalarGram c:=by decide +kernel
theorem full_metric (c:Fin 6) (J:ℕ):spin (m c) (b c) J=metric J c:=by
  rw [MellinOddKKSpinningFreeRational.metric (labels c).1,(labels c).2]
  fin_cases c <;> norm_num [newFactor,MellinOddKKSpinningFreeRational.lower,
    MellinOddKKSpinningFreeRational.middle,MellinOddKKSpinningFreeRational.upper,
    m,b,scalarGram,metric,poch]
  all_goals field_simp (disch:=positivity) <;> ring

def channel (j:ℚ) (c:Fin 6):ℚ:=2*vertex j c^2/metric j c
theorem paper (c:Fin 6) (j:ℕ):channel j c=2*vertex j c^2/spin (m c) (b c) j:=by
  rw [full_metric,channel]
theorem checked_wedge:∀c:Fin 6,∀l:Fin (8-m c),
    vertex (2*l.val:ℕ) c= -(gravity (b c)*resolved (m c) l (b c)):=by decide +kernel
theorem identified (c:Fin 6) (l:ℕ) (small:m c+l≤7):
    channel (2*l:ℕ) c=row (m c) l (b c):=by
  rw [paper,checked_wedge c (⟨l,by omega⟩:Fin (8-m c))]
  unfold row;ring

def total (j:ℚ):Fin 3→ℚ:=![channel j 0,channel j 1+channel j 2,
    channel j 3+channel j 4+channel j 5]
theorem all_bins (t:Fin 3) (l:ℕ) (bound:t.val+l≤7):total (2*l:ℕ) t=pure t.val l:=by
  fin_cases t
  · change channel (2*l:ℕ) 0=∑x∈range 1,row 0 l x
    simp only [range_one,sum_singleton];exact identified 0 l bound
  · change channel (2*l:ℕ) 1+channel (2*l:ℕ) 2=∑x∈range 2,row 1 l x
    simp only [sum_range_succ,sum_range_zero,zero_add]
    exact congrArg₂ (·+·) (identified 1 l bound) (identified 2 l bound)
  · change channel (2*l:ℕ) 3+channel (2*l:ℕ) 4+channel (2*l:ℕ) 5=∑x∈range 3,row 2 l x
    simp only [sum_range_succ,sum_range_zero,zero_add]
    exact congrArg₂ (·+·) (congrArg₂ (·+·) (identified 3 l bound) (identified 4 l bound)) (identified 5 l bound)
theorem anchors:total 0 0=580608 ∧ total 0 1=227750400/13 ∧ total 0 2=55627016192/255 ∧
    total 2 0=230400 ∧ total 2 1=218876000/51 ∧ total 2 2=736946176/19:=by decide +kernel
#print axioms paper
#print axioms all_bins
end AdS4CFT3.MellinOddKKFirstThreeEinsteinTowers
