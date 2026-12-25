import AdS4CFT3.LensCover
import AdS4CFT3.RankOneBFHaar
import Mathlib.Topology.Homotopy.Lifting
/-! An explicit based Hopf-fiber loop on the geometric lens space and
its deck monodromy. The loop is the integral wrapping of the internal
Hopf fibre, *not* a character defined from the boundary charge. -/
noncomputable section
namespace AdS4CFT3.LensWinding
open Gravity LensCover Complex RankOneBF
open scoped unitInterval Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
def axis (a:Circle):SevenSphere:=⟨EuclideanSpace.single 0 (a:ℂ),by simp [mem_sphere_zero_iff_norm]⟩
theorem axis_smul (k:ℕ) (g:HopfGroup k):g • axis 1=axis g.val:=by
  apply Subtype.ext;ext i
  change (g.val:ℂ)*(EuclideanSpace.single 0 (1:ℂ):Transverse) i=(EuclideanSpace.single 0 (g.val:ℂ):Transverse) i
  by_cases e:i=0 <;>simp [EuclideanSpace.single,PiLp.single_apply,e,eq_comm]
theorem cont_axis:Continuous axis:=by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi;intro i;by_cases e:i=0 <;>simp [EuclideanSpace.single,PiLp.single,Pi.single_apply,e] <;>fun_prop
def spin (k:ℕ) (q:ℤ) (t:I):Circle:=Circle.exp (2*Real.pi*q*(t:ℝ)/k)
theorem spin_zero (k:ℕ) (q:ℤ):spin k q 0=1:=by simp [spin]
theorem end_char (k:ℕ) (q:ℤ):((spin k q 1:Circle):ℂ)=unitRoot k^q:=by
  rw [spin,Circle.coe_exp,unitRoot,←exp_int_mul];congr 1;push_cast;ring
def deck (k:ℕ) [NeZero k] (q:ℤ):HopfGroup k:=⟨spin k q 1,by
  change (spin k q 1)^k=1;apply Circle.ext;rw [Circle.coe_pow,end_char]
  change (unitRoot k^q)^k=1
  rw [←zpow_natCast,←zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast,show unitRoot k^k=1 from (Complex.isPrimitiveRoot_exp k (NeZero.ne k)).pow_eq_one,one_zpow]⟩
theorem deck_one (k:ℕ) [NeZero k] (q:ℤ):deck k q=1 ↔ (k:ℤ)∣q:=by
  have A:= (Complex.isPrimitiveRoot_exp k (NeZero.ne k)).zpow_eq_one_iff_dvd q
  change unitRoot k^q=1 ↔ _ at A;rw [←A,←end_char]
  constructor
  · intro e;exact congrArg (fun g:HopfGroup k=>(g.val:ℂ)) e
  · intro e;apply Subtype.ext;apply Circle.ext;exact e
def lift (k:ℕ) (q:ℤ):C(I,SevenSphere) where
  toFun t:=axis (spin k q t)
  continuous_toFun:=cont_axis.comp (by unfold spin;fun_prop)
def point (k:ℕ):Lens k:=projection k (axis 1)
def based (k:ℕ):(projection k) ⁻¹' {point k}:=⟨axis 1,rfl⟩
theorem lift_zero (k:ℕ) (q:ℤ):lift k q 0=axis 1:=by change axis (spin k q 0)=_;rw [spin_zero]
theorem lift_one (k:ℕ) [NeZero k] (q:ℤ):lift k q 1=deck k q • axis 1:=(axis_smul k (deck k q)).symm
def loop (k:ℕ) [NeZero k] (q:ℤ):Path (point k) (point k) where
  toFun t:=projection k (lift k q t)
  continuous_toFun:=(lens_cover k).continuous.comp (lift k q).continuous
  source':=by rw [lift_zero];rfl
  target':=by rw [lift_one];exact Quotient.sound ⟨deck k q,rfl⟩
theorem monodromy (k:ℕ) [NeZero k] (q:ℤ):
    (lens_quotient_cover k).fundamentalGroupToMulOpposite (based k) (.of (.mk (loop k q)))=MulOpposite.op (deck k q):=by
  apply (lens_quotient_cover k).fundamentalGroupToMulOpposite_apply_mk_eq (Γ:=lift k q)
  · rfl
  · exact lift_zero k q
  · exact lift_one k q
theorem detects (k:ℕ) [NeZero k] (q:ℤ) (H:(loop k q).Homotopic (Path.refl (point k))):(k:ℤ)∣q:=by
  have h:Path.Homotopic.Quotient.mk (loop k q)=.refl (point k):=Quotient.sound H
  have d:=monodromy k q;rw [h] at d
  change (lens_quotient_cover k).fundamentalGroupToMulOpposite (based k) 1=_ at d
  rw [map_one] at d;apply (deck_one k q).mp;exact congrArg MulOpposite.unop d.symm
end AdS4CFT3.LensWinding
#print axioms AdS4CFT3.LensWinding.monodromy
#print axioms AdS4CFT3.LensWinding.detects
