import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-!
# Homogeneous complex Fourier sources have no intrinsic curvature tangent

At fixed cutoff, the induced 2+1 metric is constant in
background tangential coordinates, with a first-order
time-space shift B_i e^{s v}. Its actual intrinsic
linear connection has only two lower time indices.
The actual coordinate derivative of that connection
then cancels antisymmetrically in the curvature.
Consequently the intrinsic Einstein counterterm does
not contribute to the mixed thermal momentum, even
for arbitrary complex frequency and two sources.
-/
noncomputable section
open Matrix
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousBY

abbrev BIndex:=Fin 3
abbrev BMetric:=Matrix BIndex BIndex ℂ
def inducedFourierShift (u x y:ℂ):BMetric:=!![0,x/u^2,y/u^2;x/u^2,0,0;y/u^2,0,0]
def inducedBaseInv (u f:ℂ):BMetric:=!![-u^2/f,0,0;0,u^2,0;0,0,u^2]
def boundaryPartial (u s x y:ℂ) (a:BIndex):BMetric:=
  if a=0 then s•inducedFourierShift u x y else 0

def intrinsicLower (u s x y:ℂ) (a i j:BIndex):ℂ:=
  (boundaryPartial u s x y i a j+boundaryPartial u s x y j a i-
    boundaryPartial u s x y a i j)/2
def intrinsicGamma (u f s x y:ℂ) (a i j:BIndex):ℂ:=
  ∑k:BIndex,inducedBaseInv u f a k*intrinsicLower u s x y k i j
def intrinsicGammaD (u f s x y:ℂ) (d a i j:BIndex):ℂ:=
  if d=0 then s*intrinsicGamma u f s x y a i j else 0

theorem intrinsic_lower_support (u s x y:ℂ) (a i j:BIndex):
    intrinsicLower u s x y a i j=if i=0∧j=0 then s*inducedFourierShift u x y a 0 else 0:=by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>
    norm_num [intrinsicLower,boundaryPartial,inducedFourierShift] <;>ring

theorem intrinsic_gamma_support (u f s x y:ℂ) (a i j:BIndex):
    intrinsicGamma u f s x y a i j=if i=0∧j=0 then
      ∑k:BIndex,inducedBaseInv u f a k*s*inducedFourierShift u x y k 0 else 0:=by
  unfold intrinsicGamma
  simp only [intrinsic_lower_support]
  by_cases H:i=0∧j=0
  · simp [H]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [H]

def intrinsicRiemannVar (u f s x y:ℂ) (a b c d:BIndex):ℂ:=
  intrinsicGammaD u f s x y c a d b-intrinsicGammaD u f s x y d a c b

theorem intrinsic_Riemann_tangent_zero (u f s x y:ℂ) (a b c d:BIndex):
    intrinsicRiemannVar u f s x y a b c d=0:=by
  unfold intrinsicRiemannVar intrinsicGammaD
  simp only [intrinsic_gamma_support]
  by_cases B:b=0 <;>by_cases C:c=0 <;>by_cases D:d=0 <;>simp [B,C,D]

def intrinsicRicciVar (u f s x y:ℂ) (i j:BIndex):ℂ:=
  ∑a:BIndex,intrinsicRiemannVar u f s x y a i a j
theorem intrinsic_Ricci_tangent_zero (u f s x y:ℂ) (i j:BIndex):
    intrinsicRicciVar u f s x y i j=0:=by simp [intrinsicRicciVar,intrinsic_Riemann_tangent_zero]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousBY
