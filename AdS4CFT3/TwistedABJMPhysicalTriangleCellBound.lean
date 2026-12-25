import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! # Sharp triangular short-range energy lower bound in an arbitrary finite cell

For arbitrary real particles inside [a,b], the triangular overlap
(h-|xi-xj|)_+ is the exact length of intersection of their two
translated windows [xi,xi+h]. Square the moving-window occupation
and integrate over [a,b+h]. Nonnegative variance then proves
  sum_{ij}(h-|xi-xj|)_+ >= (m*h)^2/(b-a+h).
There is no microscopic lattice, root spacing, or probabilistic
independence assumption. This is the positive mixture building block
for the exact continuum energy of convex short-range ABJM kernels.
-/
noncomputable section
open scoped Classical ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory

def actualTriangleOverlap(h x y:ℝ):ℝ:=max (h-|x-y|) 0

def actualParticleWindow(h x:ℝ):ℝ→ℝ:= (Set.Icc x (x+h)).indicator (fun _=>1)

theorem actual_particle_window_inter(h x y:ℝ)(c:ℝ):
    actualParticleWindow h x c*actualParticleWindow h y c=
      (Set.Icc x (x+h) ∩ Set.Icc y (y+h)).indicator (fun _=>1) c:=by
  unfold actualParticleWindow
  by_cases X:c∈Set.Icc x (x+h) <;> by_cases Y:c∈Set.Icc y (y+h) <;> simp [X,Y,Set.indicator_apply]

theorem actual_particle_window_volume(h x y:ℝ):
    volume.real (Set.Icc x (x+h)∩Set.Icc y (y+h))=actualTriangleOverlap h x y:=by
  rw [Set.Icc_inter_Icc,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal']
  unfold actualTriangleOverlap
  rcases le_total x y with H|H
  · rw [sup_of_le_right H,inf_of_le_left (show x+h≤y+h by linarith),abs_of_nonpos (sub_nonpos.mpr H)]
    congr 1;ring
  · rw [sup_of_le_left H,inf_of_le_right (show y+h≤x+h by linarith),abs_of_nonneg (sub_nonneg.mpr H)]
    congr 1;ring

theorem actual_triangle_cell_lower {I:Type*}(J:Finset I)(x:I→ℝ){a b h:ℝ}
    (ab:a≤b)(h0:0<h)(M:∀i∈J,x i∈Set.Icc a b):
    ((J.card:ℝ)*h)^2/(b-a+h)≤∑i∈J,∑j∈J,actualTriangleOverlap h (x i) (x j):=by
  let U:=Set.Icc a (b+h)
  let ν:=volume.restrict U
  let f(i:I):ℝ→ℝ:=actualParticleWindow h (x i)
  let w:ℝ→ℝ:=fun c=>∑i∈J,f i c
  let L:=b-a+h
  let z:ℝ:=(J.card:ℝ)*h/L
  have L0:0<L:=by dsimp [L];linarith
  have A:∀i∈J,Set.Icc (x i) (x i+h)⊆U:=by
    intro i hi c hc
    exact ⟨(M i hi).1.trans hc.1,hc.2.trans (by linarith [(M i hi).2])⟩
  have V:ν.real Set.univ=L:=by
    unfold ν U L
    rw [measureReal_restrict_apply_univ,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  have Fi(i:I):Integrable (f i) ν:=by
    unfold f actualParticleWindow
    exact (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have Fij(i j:I):Integrable (fun c=>f i c*f j c) ν:=by
    simp_rw [f,actual_particle_window_inter]
    exact (integrable_const (1:ℝ)).indicator (measurableSet_Icc.inter measurableSet_Icc)
  have Ii(i:I)(hi:i∈J):(∫c,f i c ∂ν)=h:=by
    unfold f actualParticleWindow
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_one]
    unfold ν
    rw [measureReal_restrict_apply measurableSet_Icc,Set.inter_eq_left.mpr (A i hi),Measure.real,
      Real.volume_Icc,add_sub_cancel_left,ENNReal.toReal_ofReal h0.le]
  have Iij(i j:I)(hi:i∈J)(hj:j∈J):(∫c,f i c*f j c ∂ν)=actualTriangleOverlap h (x i) (x j):=by
    simp_rw [f,actual_particle_window_inter]
    rw [integral_indicator_const _ (measurableSet_Icc.inter measurableSet_Icc),smul_eq_mul,mul_one]
    unfold ν
    rw [measureReal_restrict_apply (measurableSet_Icc.inter measurableSet_Icc),
      Set.inter_eq_left.mpr (Set.inter_subset_left.trans (A i hi)),actual_particle_window_volume]
  have Wi:Integrable w ν:=integrable_finsetSum _ (fun i _=>Fi i)
  have W2(c:ℝ):w c^2=∑i∈J,∑j∈J,f i c*f j c:=by
    unfold w
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have W2i:Integrable (fun c=>w c^2) ν:=by
    simp_rw [W2]
    exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Fij i j))
  have Wmass:(∫c,w c ∂ν)=(J.card:ℝ)*h:=by
    unfold w
    rw [integral_finsetSum _ (fun i _=>Fi i)]
    calc
      _=∑i∈J,h:=Finset.sum_congr rfl Ii
      _=_:=by simp [nsmul_eq_mul]
  have Wmass2:(∫c,w c^2 ∂ν)=∑i∈J,∑j∈J,actualTriangleOverlap h (x i) (x j):=by
    simp_rw [W2]
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Fij i j))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fun j _=>Fij i j)]
    exact Finset.sum_congr rfl (fun j hj=>Iij i j hi hj)
  have H:0≤∫c,(w c-z)^2 ∂ν:=integral_nonneg (fun c=>sq_nonneg _)
  simp_rw [show ∀c:ℝ,(w c-z)^2=w c^2-2*z*w c+z^2 from fun _=>by ring] at H
  have Wsub:Integrable (fun c=>w c^2-2*z*w c) ν:=W2i.sub (Wi.const_mul (2*z))
  rw [integral_add Wsub (integrable_const (z^2)),
    integral_sub W2i (Wi.const_mul (2*z)),integral_const_mul,integral_const,V,Wmass,Wmass2,smul_eq_mul] at H
  have R: 2*z*((J.card:ℝ)*h)-L*z^2=((J.card:ℝ)*h)^2/L:=by
    unfold z;field_simp [L0.ne'];ring
  change ((J.card:ℝ)*h)^2/L≤_
  rw [←R]
  linarith

#print axioms actual_triangle_cell_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
