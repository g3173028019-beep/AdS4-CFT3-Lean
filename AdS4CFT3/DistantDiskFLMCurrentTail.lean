import AdS4CFT3.DistantDiskFLMVectorOrientation
import AdS4CFT3.DistantDiskFLMGamma

/-!
# Order-G⁰ conserved-current tail for distant AdS₄/CFT₃ disks

A Dirichlet Maxwell field supplies a spin-one boundary primary of
dimension 2. The separated replica coefficient is the standard
leading-vector modular-flow input of arXiv:2103.15847. Its scalar
modular integral has already been computed; its orientation trace
has now been independently contracted. A single current gives
64/105 (R_A R_B / D²)^4 at equal time, not the coefficient of a
hypothetical scalar or twice the electric/magnetic polarizations.
This is a channel contribution; other lighter ABJM primaries can
dominate the full mutual information. Gauge contact terms are not
included in the separated two-point function.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.Vector

def sep : V := ![0,1,0]
def future (n : V) : Prop := pair n n= -1 ∧ 0<n 0

theorem separation_orientation (n m : V) :
    orientation n m sep=n 0*m 0+n 1*m 1-n 2*m 2 := by unfold sep orientation pair; simp; ring

theorem orientation_ge_one {n m : V} (N : future n) (M : future m) :
    1≤orientation n m sep := by
  have a : (n 0)^2=1+(n 1)^2+(n 2)^2 := by
    have E:=N.1; unfold pair at E; nlinarith only [E]
  have b : (m 0)^2=1+(m 1)^2+(m 2)^2 := by
    have E:=M.1; unfold pair at E; nlinarith only [E]
  have na : 1≤n 0 := by nlinarith only [a,N.2,sq_nonneg (n 1),sq_nonneg (n 2)]
  have ma : 1≤m 0 := by nlinarith only [b,M.2,sq_nonneg (m 1),sq_nonneg (m 2)]
  have U : 0≤n 0*m 0-1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr na) (sub_nonneg.mpr ma),na,ma]
  have C : (n 1*m 1-n 2*m 2)^2≤((n 0)^2-1)*((m 0)^2-1) := by
    rw [a,b]
    nlinarith only [sq_nonneg (n 1*m 2+n 2*m 1)]
  have D : ((n 0)^2-1)*((m 0)^2-1)≤(n 0*m 0-1)^2 := by
    nlinarith only [sq_nonneg (n 0-m 0)]
  have E:=sq_le_sq.mp (C.trans D); rw [abs_of_nonneg U] at E
  have K:=neg_abs_le (n 1*m 1-n 2*m 2)
  rw [separation_orientation]; linarith only [E,K]

def currentExchange (r R x : ℝ) (n m l : V) :=
  coefficient 2*(r*R)^4*x^8*trace n m l

theorem current_coefficient (r R x : ℝ) {n m l : V} (N : pair n n= -1) (M : pair m m= -1) (L : pair l l=1) :
    currentExchange r R x n m l=64/315*(4*orientation n m l^2-1)*(r*R)^4*x^8 := by
  unfold currentExchange; rw [m2_minus_two.2,orientation_trace N M L]; ring

theorem equal_time_current (r R x : ℝ) :
    currentExchange r R x ![1,0,0] ![1,0,0] sep=64/105*(r*R)^4*x^8 := by
  unfold currentExchange sep; rw [m2_minus_two.2,equal_time_trace]; ring

theorem orientation_enhancement {r R x : ℝ} (rp : 0<r) (Rp : 0<R) (xp : 0<x) {n m : V} (N : future n) (M : future m) :
    currentExchange r R x ![1,0,0] ![1,0,0] sep≤currentExchange r R x n m sep := by
  rw [equal_time_current,current_coefficient r R x N.1 M.1 (by norm_num [sep,pair])]
  have H:=orientation_ge_one N M
  have T : 3≤4*(orientation n m sep)^2-1 := by nlinarith only [H,sq_nonneg (orientation n m sep-1)]
  have Z : 0≤(64/315:ℝ)*(r*R)^4*x^8 := by positivity
  have K:=mul_le_mul_of_nonneg_right T Z
  nlinarith only [K]

theorem actual_separated_tail {r R : ℝ} (rp : 0<r) (Rp : 0<R) {I : ℝ→ℝ} {n m l : V}
    (N : pair n n= -1) (M : pair m m= -1) (L : pair l l=1)
    (OPE : Tendsto (fun x=>(I x-currentExchange r R x n m l)/x^8) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun x=>I x/x^8) (𝓝[>] (0:ℝ)) (𝓝 (64/315*(4*orientation n m l^2-1)*(r*R)^4)) := by
  have K:=OPE.add_const (64/315*(4*orientation n m l^2-1)*(r*R)^4)
  rw [zero_add] at K; apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  rw [current_coefficient r R x N M L]; field_simp [X.ne'] <;> ring

#print axioms orientation_ge_one
#print axioms equal_time_current
#print axioms actual_separated_tail
end AdS4CFT3.DistantDiskFLM.Vector
