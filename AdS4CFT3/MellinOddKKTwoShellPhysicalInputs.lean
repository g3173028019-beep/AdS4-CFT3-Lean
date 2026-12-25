import AdS4CFT3.MellinOddKKFourthUniversalPrimary
import AdS4CFT3.MellinMixedKKTwoShellDetectors
/-!
# Constructing the two-shell detector from actual CFT primary rows

A single shell m requires primary charge p=2(m−i)+3 at its i-th
inward sample. Using one external charge at every sample would give
a different observable. This file restores the correct product of
i charge-changing Einstein/contact vertex ratios and identifies the
first five difference estimates with the calibrated optical coordinates.
Consequently the finite-shell acceptance bound is a theorem about
values computed from the Barnes/Mack spectrum, with no finite-data
closeness conjecture or unknown input-error parameter.
-/
namespace AdS4CFT3.MellinOddKKTwoShellPhysicalInputs
open Finset Real
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFourthTriangle (table scalar)
open MellinOddKKThirdEdgeShape (thresholdStep contactStep H1 H2 H3 thirdPrimary)
open MellinOddKKFourthEdgeDrift (H4)
open MellinOddKKTwoShellReadout (read extrap)
open MellinMixedKKPhysicalDetectors (Response observe)
open MellinMixedKKPhysicalChargeDensity (predicted physical)
set_option maxHeartbeats 3000000

def vertices:ℕ→ℚ→ℚ|0,_=>1|n+1,b=>(thresholdStep b/contactStep b n)*vertices n (b+1)
def raw (b k:ℕ):ℚ:=spectrum (oddCharge b) k 0*vertices k b
def oneShell (m i:ℕ):ℚ:=raw (m-i) i
def analytic:ℕ→ℚ→ℚ|0,_=>1|1,m=>H1 m|2,m=>H2 m|3,m=>H3 m|4,m=>H4 m|_,_=>0

theorem converted (b:ℕ) {k:ℕ} (ku:k≤4):raw b k=analytic k ((b:ℚ)+k) := by
  have reg:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  unfold raw
  rw [MellinOddKKFourthUniversalPrimary.complete reg k 0 (by omega)]
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (norm_num [table,MellinOddKKTriangularReplay.proposed,scalar,
    thirdPrimary,analytic,vertices,thresholdStep,contactStep,H1,H2,H3,H4,oddCharge]
    <;> field_simp (disch:=first|positivity|linarith [(Nat.cast_nonneg b:0≤(b:ℚ))]) <;> ring)

theorem shell_identity {m i:ℕ} (hm:4≤m) (hi:i≤4):oneShell m i=analytic i m := by
  unfold oneShell;rw [converted _ hi,Nat.cast_sub (by omega : i≤m)];congr 1;ring

def measured (m k:ℕ):ℚ:=((m:ℚ)+2)^k*(∑i∈range (k+1),
  (-1:ℚ)^(k-i)*(k.choose i:ℚ)*oneShell m i)/(k.factorial:ℚ)

theorem single {m k:ℕ} (hm:4≤m) (hk:k≤4):measured m k=MellinOddKKTwoShellReadout.read k m := by
  have e:(∑i∈range (k+1),(-1:ℚ)^(k-i)*(k.choose i:ℚ)*oneShell m i)=
    ∑i∈range (k+1),(-1:ℚ)^(k-i)*(k.choose i:ℚ)*analytic i m:=by
    apply sum_congr rfl;intro i hi;rw [shell_identity hm (by have:=mem_range.mp hi;omega)]
  unfold measured;rw [e]
  rcases k with _|_|_|_|_|k
  all_goals first | omega | (norm_num [MellinOddKKTwoShellReadout.read,analytic,sum_range_succ,Nat.choose,Nat.factorial] <;> ring <;> simp)

def pair (m k:ℕ):ℚ:=2*measured (2*m) k-measured m k

theorem two {m k:ℕ} (hm:4≤m) (hk:k≤4):pair m k=extrap k m:=by
  unfold pair extrap;rw [single (by omega : 4≤2*m) hk,single hm hk];push_cast;rfl

theorem restored_density {m:ℕ} (hm:4≤m) :
    predicted (fun i=>(pair m i:ℝ)) 5=predicted (MellinMixedKKTwoShellDetectors.data m) 5 := by
  funext x;unfold predicted MellinMixedKKPhysicalChargeDensity.seriesPart;congr 1
  apply sum_congr rfl;intro i hi
  dsimp only
  rw [two hm (by have:=mem_range.mp hi;omega)]
  rfl

theorem all_selections (F:Response) {m:ℕ} (hm:4≤m) :
    |observe F (predicted (fun i=>(pair m i:ℝ)) 5) 0 1-observe F physical 0 1|≤
      1168/(343035*π)+1051/(2475*π*(m:ℝ)^2) := by
  rw [restored_density hm];exact MellinMixedKKTwoShellDetectors.physical_error F hm

theorem finite_resolution (F:Response) {m:ℕ} (hm:12≤m) :
    |observe F (predicted (fun i=>(pair m i:ℝ)) 5) 0 1-observe F physical 0 1|<1/490 := by
  rw [restored_density (by omega : 4≤m)];exact MellinMixedKKTwoShellDetectors.twelve_shells F hm

#print axioms single
#print axioms finite_resolution
end AdS4CFT3.MellinOddKKTwoShellPhysicalInputs
