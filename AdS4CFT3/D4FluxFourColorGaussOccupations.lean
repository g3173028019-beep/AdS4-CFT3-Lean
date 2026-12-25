import AdS4CFT3.D4FluxFourColorAxialCurrents
import AdS4CFT3.D4FluxNonuniformMonopoleCharges

/-! # The radial Gauss laws give a continuous four-color transport table

For the axial two-flavor ansatz with arbitrary four nonblank tiles
and diagonal gauge connections, integrate the genuine S² currents
to get one population per color pair. At each node their row/column
sum is the level times its specified magnetic flux. The total flux
equality follows; no independent Weyl matching of the eigenvalues
is imposed. The signs or integrality of individual classical
populations are *not* built into this theorem. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorGaussOccupations
open MeasureTheory Set
open D4FluxFourColorAxialCurrents (C Tile)
open D4FluxNonuniformMonopoleBPS (I w)
open D4FluxNonuniformMonopoleCharges (interval)
abbrev Profile:=C→ℝ→ℝ
abbrev MatrixProfile:=C→C→ℝ→ℝ
def diff (a b:Profile) (i j:C) (x:ℝ):ℝ:=a i x-b j x
def temporal (g G:Profile) (ω:Tile ℝ):MatrixProfile:=fun i j x=>diff g G i j x-ω i j
def spatial (h H:Profile) (m:Tile ℝ):MatrixProfile:=fun i j x=>diff h H i j x+m i j
def current (v f:MatrixProfile):MatrixProfile:=fun i j x=>2*v i j x*f i j x
def occ (k:ℝ) (T:MatrixProfile) (i j:C):ℝ:= -k*(∫x in (-1:ℝ)..1,T i j x)
def flux (A:Profile) (i:C):ℝ:=A i (-1)-A i 1
structure System (h H:Profile) (T:MatrixProfile):Prop where
  left:∀i x,x∈I→HasDerivAt (h i) (∑j:C,T i j x) x
  right:∀j x,x∈I→HasDerivAt (H j) (∑i:C,T i j x) x
  ch:∀i,ContinuousOn (h i) interval
  cH:∀j,ContinuousOn (H j) interval
  cT:∀i j,ContinuousOn (T i j) interval
theorem integrable {v:ℝ→ℝ} (p:ContinuousOn v interval):IntervalIntegrable v volume (-1:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable;simpa [interval,Set.uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] using p
theorem node {a b c:ℝ→ℝ} (A:ContinuousOn a interval) (B:ContinuousOn b interval)
    (C0:ContinuousOn c interval) (H:∀x,x∈I→HasDerivAt c (a x+b x) x) (k:ℝ):
    -k*(∫x in (-1:ℝ)..1,a x)+ -k*(∫x in (-1:ℝ)..1,b x)=k*(c (-1)-c 1) := by
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=c) (f':=fun x=>a x+b x)
    (show (-1:ℝ)≤1 by norm_num) C0 H (integrable (A.add B))
  rw [intervalIntegral.integral_add (integrable A) (integrable B)] at q
  linear_combination -k*q
theorem left_flux {h H:Profile} {T:MatrixProfile} (S:System h H T) (k:ℝ) (i:C):
    ∑j:C,occ k T i j=k*flux h i := by
  rw [Fin.sum_univ_two];exact node (S.cT i 0) (S.cT i 1) (S.ch i)
    (fun x px=>by simpa [Fin.sum_univ_two] using S.left i x px) k
theorem right_flux {h H:Profile} {T:MatrixProfile} (S:System h H T) (k:ℝ) (j:C):
    ∑i:C,occ k T i j=k*flux H j := by
  rw [Fin.sum_univ_two];exact node (S.cT 0 j) (S.cT 1 j) (S.cH j)
    (fun x px=>by simpa [Fin.sum_univ_two] using S.right j x px) k
theorem trace_flux {h H:Profile} {T:MatrixProfile} (S:System h H T):
    flux h 0+flux h 1=flux H 0+flux H 1 := by
  have a:=left_flux S 1 0;have b:=left_flux S 1 1;have c:=right_flux S 1 0;have d:=right_flux S 1 1
  simp only [Fin.sum_univ_two,one_mul] at *;linarith
theorem transport {h H:Profile} {T:MatrixProfile} (S:System h H T) (k:ℝ):
    let z:=occ k T 1 0
    occ k T 0 0=k*flux H 0-z ∧ occ k T 0 1=k*(flux h 0-flux H 0)+z ∧
    occ k T 1 1=k*flux h 1-z := by
  dsimp only
  have a:=left_flux S k 0;have b:=left_flux S k 1;have c:=right_flux S k 0
  simp only [Fin.sum_univ_two] at *;constructor
  · linarith
  · constructor <;>linarith
def noether (k:ℝ) (T:MatrixProfile):ℝ:=(∑i:C,∑j:C,occ k T i j)/2
theorem charge {h H:Profile} {T:MatrixProfile} (S:System h H T) (k:ℝ):
    noether k T=k*(flux h 0+flux h 1)/2 := by
  simp only [noether,left_flux S,Fin.sum_univ_two];ring
end AdS4CFT3.D4FluxFourColorGaussOccupations
#print axioms AdS4CFT3.D4FluxFourColorGaussOccupations.transport
