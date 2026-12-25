import AdS4CFT3.MellinD6TwistFourElastic
import AdS4CFT3.MellinD6TwistTwo
import AdS4CFT3.MellinR4Cut
/-! # The single missing finite-AdS mixed tree datum per twist-four spin

No arbitrary 2244 matrix element is assigned a numerical value. After
using the two *measured* Einstein trees and the elastic D⁶R⁴ tree, the
remaining dependence of the one-loop highest logarithm is exactly affine
and its coefficient is strictly positive. -/
namespace AdS4CFT3.MellinD6TwistFourCut
open Real MellinMixedPair MellinMixedPhysical MellinMatrixCut MellinTwistFourOPE
open MellinD6TwistFourElastic MellinD6Spectrum
noncomputable section
structure Frame (j:ℕ)(x y:Vec)(A H:Mat):Prop where
  ortho:dot x y=0
  freeX:dot x x=(a4 j:ℝ)
  freeY:dot y y=(a44 j:ℝ)
  gravity:(-32:ℝ)*(MellinTwistFour.block4 j:ℝ)=(w j:ℝ)*dot x (A.mulVec x)+
       (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)
  gravityMixed:integrated j=(π:ℂ)*(w j:ℂ)*(dot y (A.mulVec x):ℝ)
  elastic:(MellinD6TwistFourTree.raw j:ℝ)=(w j:ℝ)*dot x (H.mulVec x)+
      (d j:ℝ)*(shift j:ℝ)-(e j:ℝ)*(shift (j+2):ℝ)
def base (j:ℕ):ℚ:=(w j*mean₄ j*diag j+d j*long₂ j*shift j-e j*long₂ (j+2)*shift (j+2))/2
def slope (j:ℕ):ℝ:=(w j:ℝ)*matrix j/(2*(a44 j:ℝ))
def mixed (j:ℕ)(b:ℝ):ℝ:=(base j:ℝ)+slope j*b
theorem cross (j:ℕ)(hj:Even j)(x y:Vec)(A H:Mat)(F:Frame j x y A H):
    dot (A.mulVec x) (H.mulVec x)=(mean₄ j:ℝ)*(diag j:ℝ)+matrix j*dot y (H.mulVec x)/(a44 j:ℝ):=by
  have h:=MellinTwistFourSpectrum.positive j
  have ha:0<(a4 j:ℝ):=by exact_mod_cast h.2
  have hb:0<(a44 j:ℝ):=by rw [ff_ratio];push_cast;positivity
  have ht:=congrArg (fun c:ℚ=>(c:ℝ)) (MellinTwistFourSpectrum.extracted j hj);push_cast at ht
  have z:=congrArg (fun c:ℚ=>(c:ℝ)) (matched j hj);push_cast at z
  have e₁:dot x (A.mulVec x)=(a4 j:ℝ)*(mean₄ j:ℝ):=by
    apply mul_left_cancel₀ (a:=(w j:ℝ)) (by exact_mod_cast h.1.ne');linear_combination ht-F.gravity
  have e₂:dot x (H.mulVec x)=(diag j:ℝ):=by
    apply mul_left_cancel₀ (a:=(w j:ℝ)) (by exact_mod_cast h.1.ne');linear_combination z-F.elastic
  have e₃:=infer j hj _ F.gravityMixed
  rw [polar x y _ _ F.ortho (F.freeX.trans_ne ha.ne') (F.freeY.trans_ne hb.ne'),F.freeX,F.freeY,e₁,e₂,e₃]
  field_simp [ha.ne',hb.ne'] <;>ring
theorem physical (j:ℕ)(hj:Even j)(x y:Vec)(A H:Mat)(F:Frame j x y A H)(sa:sym A)(sh:sym H)(L:ℝ):
    2*(w j:ℝ)*dot x ((jet (A+H) L-jet A L-jet H L).mulVec x)+
      L^2/2*((d j:ℝ)*(long₂ j:ℝ)*(shift j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)*(shift (j+2):ℝ))
    =L^2*mixed j (dot y (H.mulVec x)):=by
  rw [metric A H sa sh x L,cross j hj x y A H F]
  unfold mixed base slope;push_cast;ring
theorem slope_pos (j:ℕ):0<slope j:=by
  have h:=MellinTwistFourSpectrum.positive j
  have hw:0<(w j:ℝ):=by exact_mod_cast h.1
  have ha:0<(a4 j:ℝ):=by exact_mod_cast h.2
  have hb:0<(a44 j:ℝ):=by rw [ff_ratio];push_cast;positivity
  unfold slope matrix mixing;positivity
theorem identifiable (j:ℕ):Function.Injective (mixed j):=by
  intro a b h;apply mul_left_cancel₀ (a:=slope j) (slope_pos j).ne';exact add_left_cancel h
theorem two_rows (b:ℝ):mixed 0 b=11878793216/45+(21/10)*b ∧ mixed 2 b= -1375731712/9+(13/1536)*b:=by
  norm_num [mixed,base,slope,diag,shift,w,d,e,long₂,mean₄,a4,a44,a2,matrix,mixing,hf,Nat.factorial,Nat.doubleFactorial]
theorem high {j:ℕ}(hj:4≤j)(b:ℝ):mixed j b=slope j*b:=by
  have a:j≠0:=by omega
  have c:j≠2:=by omega
  have z:j+2≠0:=by omega
  have t:j+2≠2:=by omega
  simp [mixed,base,diag,shift,a,c,z,t]
/-- The R⁴|R⁴ contribution is already independently measured, so at order
c_T^{-10/3} it adds a known intercept, not another unknown observable. -/
theorem combined_rows (b:ℝ):
    (MellinD6TwistTwo.K:ℝ)*MellinR4Cut.quarticLog 0+mixed 0 b=156823453696/9+(21/10)*b ∧
    (MellinD6TwistTwo.K:ℝ)*MellinR4Cut.quarticLog 2+mixed 2 b= -1375731712/9+(13/1536)*b:=by
  rw [(two_rows b).1,(two_rows b).2,MellinR4Cut.scalars.2,(MellinR4Cut.higher_spins 2 (by decide)).2]
  unfold MellinD6TwistTwo.K;push_cast;constructor <;>ring
#print axioms physical
#print axioms identifiable
#print axioms combined_rows
end
end AdS4CFT3.MellinD6TwistFourCut
