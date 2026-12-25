import AdS4CFT3.MellinOddKKChargeVertexProduct
import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinMixedKKPositiveEdgeData
/-!
# A physical fixed-shell seventh normal derivative with all eight charges restored

The innermost row uses its own odd external charge; the six-radial
ancestor uses p+2, the fifth p+4, and so on. The last two inputs can't
be substituted at a common charge. Known fifth-and-lower data leave
an exactly affine dependence on the next sixth scalar, even if the
seventh point is measured. The bulk limit at the end is independent.
-/
namespace AdS4CFT3.MellinOddKKSeventhStaggeredReadout
open Finset Filter
open scoped Topology
open MellinOddKKChargeVertexProduct (vertex)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

def stencil (g:ℕ→ℕ→ℚ) (b r:ℕ):ℚ:=
  ((b:ℚ)+r+2)^r * ∑j ∈ range (r+1), (-1:ℚ)^(r-j)*(r.choose j:ℚ)*
    (g (b+(r-j)) j*vertex j ((b+(r-j):ℕ):ℚ))
def cft (b:ℕ):ℚ:=stencil (fun k j=>spectrum (oddCharge k) j 0) b 7
def inner (x y:ℚ) (k j:ℕ):ℚ:=
  if j=7 then x else if j=6 then y else MellinOddKKFifthTriangle.table (oddCharge k) j 0
def fixed (b:ℕ) (x y:ℚ):ℚ:=stencil (inner x y) b 7

theorem locality {b r:ℕ} {g f:ℕ→ℕ→ℚ} (H:∀j,j≤r→g (b+(r-j)) j=f (b+(r-j)) j):
    stencil g b r=stencil f b r :=by
  unfold stencil;congr 1;apply sum_congr rfl
  intro j m;rw [H j (by have:=mem_range.mp m;omega)]

theorem realize {b:ℕ} {x y:ℚ} (top:spectrum (oddCharge b) 7 0=x)
    (near:spectrum (oddCharge (b+1)) 6 0=y)
    (low:∀ k j,j≤5→spectrum (oddCharge k) j 0=MellinOddKKFifthTriangle.table (oddCharge k) j 0):
    cft b=fixed b x y :=by
  apply locality
  intro j h
  by_cases A:j=7
  · subst j;simpa [inner] using top
  by_cases B:j=6
  · subst j;simpa [inner] using near
  rw [inner,if_neg A,if_neg B,low _ _ (by omega)]

theorem p3_readout : fixed 0 (12608026259/356745675) (24712361347/118915225)
    =70623526109184/1920672325 :=by decide +kernel
theorem p47_readout : fixed 22 (3742284603609337996/24596017875) (496427358215400592/19468824375)
    =55125608324735352832/32116011589203003 :=by decide +kernel

/-- Contrasts are exactly linear in the residual error of the adjacent
charge. This prevents misreading a finite stencil as a single-row OPE. -/
theorem sensitivity (b:ℕ) (x y₁ y₂:ℚ):
    fixed b x y₁-fixed b x y₂= -7*((b:ℚ)+9)^7*vertex 6 ((b+1:ℕ):ℚ)*(y₁-y₂) :=by
  unfold fixed stencil
  norm_num [sum_range_succ,Nat.choose,inner] <;> ring

theorem optical_data : jet 7=952/6435 :=by
  obtain ⟨_,_,_,_,_,w⟩:=MellinMixedKKInwardJets.first_six
  have U:=MellinMixedKKPositiveEdgeData.recurrence 5
  norm_num [w] at U
  have c:jet 6=523/3003:=by linarith only [U]
  have V:=MellinMixedKKPositiveEdgeData.recurrence 6
  norm_num [c] at V
  linarith only [V]

def optical (x:ℝ):ℝ:=5040*((ratio x/(7/8)-∑j ∈ range 7,jet j*(h x)^j)/(h x)^7)
theorem bulk : Tendsto optical (𝓝[<] 1) (𝓝 (106624/143)) :=by
  have H:=(MellinMixedKKInwardJets.inward 7).const_mul (5040:ℝ)
  rw [optical_data] at H
  convert! H using 1 <;> norm_num [optical]
#print axioms bulk
#print axioms realize
end
end AdS4CFT3.MellinOddKKSeventhStaggeredReadout
