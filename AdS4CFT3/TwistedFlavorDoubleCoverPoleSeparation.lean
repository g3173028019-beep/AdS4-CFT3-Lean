import AdS4CFT3.TwistedFlavorDoubleCoverEdges
import AdS4CFT3.TwistedFlavorPhysicalAntiEdges
/-! # A single unbounded chiral channel per sheet pair
The four original pole locations are Y0,Y1,Y2⁻¹,Y3⁻¹. If there are no
antipodal poles, the scores of r and −r cannot be simultaneously large,
on any complex holonomy ratio. This is what lets one extract each
microscopic self-pole only once in the odd Jacobian. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def poles (Y:Four):Fin 4→ℂ:=![Y 0,Y 1,(Y 2)⁻¹,(Y 3)⁻¹]
def PoleClear (Y:Four)(δ:ℝ):Prop:=∀i j,2*δ≤‖poles Y i+poles Y j‖
def NoAntipodes (Y:Four):Prop:=∀i j,poles Y i+poles Y j≠0

theorem exists_uniform_pole_clear {Y:Four}(h:NoAntipodes Y):
    ∃δ:ℝ,0<δ ∧ PoleClear Y δ:=by
  let f:=fun ij:Fin 4×Fin 4=>‖poles Y ij.1+poles Y ij.2‖
  obtain ⟨a,_,least⟩:=Finset.exists_min_image (univ:Finset (Fin 4×Fin 4)) f univ_nonempty
  refine ⟨f a/2,div_pos (norm_pos_iff.mpr (h _ _)) (by norm_num),?_⟩
  intro i j;have e:=least (i,j) (mem_univ _);dsimp only [f] at e ⊢;linarith only [e]

theorem at_least_one_sheet_clear {Y:Four}{δ:ℝ}(c:PoleClear Y δ)(r:ℂ):
    (∀i,δ≤‖poles Y i-r‖) ∨ (∀j,δ≤‖poles Y j-(-r)‖):=by
  classical
  by_contra! h
  obtain ⟨⟨i,hi⟩,j,hj⟩:=h
  have bound:‖poles Y i+poles Y j‖≤‖poles Y i-r‖+‖poles Y j-(-r)‖:=by
    convert norm_add_le (poles Y i-r) (poles Y j-(-r)) using 1 <;>ring_nf
  linarith only [hi,hj,bound,c i j]

theorem norm_physical_poles {Y:Four}(h:PhysicalPhase Y)(i:Fin 4):‖poles Y i‖=1:=by
  have n(j:Fin 4):‖Y j‖=1:=by
    have e:=congrArg norm (h.circle j)
    rw [norm_mul,Complex.norm_conj,norm_one] at e
    nlinarith only [e,norm_nonneg (Y j)]
  fin_cases i <;>simp [poles,n]

theorem score_by_poles {Y:Four}(h:∀j,Y j≠0)(r:ℂ):
    score Y r=r/(poles Y 0-r)+r/(poles Y 1-r)-r/(poles Y 2-r)-r/(poles Y 3-r):=by
  have frac(c:ℂ)(cn:c≠0):r/(c⁻¹-r)=c*r/(1-c*r):=by
    have den:c*(c⁻¹-r)=1-c*r:=by rw [mul_sub,mul_inv_cancel₀ cn]
    rw [←den,mul_div_mul_left _ _ cn]
  simp only [poles,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons,
    Matrix.head_fin_const,score,logPrime]
  change r*(_)=r/(Y 0-r)+r/(Y 1-r)-r/((Y 2)⁻¹-r)-r/((Y 3)⁻¹-r)
  rw [frac _ (h 2),frac _ (h 3)];ring

private theorem four_term_cap (a b c d:ℂ){B:ℝ}(A:‖a‖≤B)(H:‖b‖≤B)(C:‖c‖≤B)(D:‖d‖≤B):
    ‖a+b-c-d‖≤4*B:=by
  have x:=norm_add_le a b
  have y:=norm_sub_le (a+b) c
  have z:=norm_sub_le (a+b-c) d
  linarith only [A,H,C,D,x,y,z]

set_option maxHeartbeats 275000 in
theorem sheet_score_cap {Y:Four}(h:PhysicalPhase Y){δ:ℝ}(pos:0<δ){r:ℂ}
    (safe:∀i,δ≤‖poles Y i-r‖):‖score Y r‖≤4*(1+δ⁻¹):=by
  have single(i:Fin 4):‖r/(poles Y i-r)‖≤1+δ⁻¹:=by
    let a:=poles Y i-r
    have a0:0<‖a‖:=pos.trans_le (safe i)
    have split:r=poles Y i-a:=by change r = poles Y i - (poles Y i-r);abel
    have le:‖r‖≤1+‖a‖:=by
      calc _=‖poles Y i-a‖:=congrArg norm split
           _≤‖poles Y i‖+‖a‖:=norm_sub_le _ _
           _=_:=by rw [norm_physical_poles h]
    change ‖r/a‖≤_;rw [norm_div]
    calc _≤(1+‖a‖)/‖a‖:=div_le_div_of_nonneg_right le a0.le
         _=1+‖a‖⁻¹:=by rw [add_div,div_self a0.ne',one_div,add_comm]
         _≤_:=add_le_add le_rfl ((inv_le_inv₀ a0 pos).mpr (safe i))
  rw [score_by_poles (phase_nz h)]
  exact four_term_cap _ _ _ _ (single 0) (single 1) (single 2) (single 3)

theorem dichotomy_uniform {Y:Four}(h:PhysicalPhase Y){δ:ℝ}(pos:0<δ)(clear:PoleClear Y δ)(r:ℂ):
    ‖score Y r‖≤4*(1+δ⁻¹) ∨ ‖score Y (-r)‖≤4*(1+δ⁻¹):=by
  rcases at_least_one_sheet_clear clear r with a|b
  · exact Or.inl (sheet_score_cap h pos a)
  · exact Or.inr (sheet_score_cap h pos b)

theorem both_from_reduced {Y:Four}(h:PhysicalPhase Y){δ:ℝ}(pos:0<δ)(clear:PoleClear Y δ)
    {r:ℂ}(R:reg (squareY Y) (r^2)):
    ‖score Y r‖≤2*‖score (squareY Y) (r^2)‖+4*(1+δ⁻¹) ∧
    ‖score Y (-r)‖≤2*‖score (squareY Y) (r^2)‖+4*(1+δ⁻¹):=by
  have big:‖score Y r+score Y (-r)‖=2*‖score (squareY Y) (r^2)‖:=by rw [score_even R,norm_mul];norm_num
  have a:‖score Y r‖≤‖score Y r+score Y (-r)‖+‖score Y (-r)‖:=by
    simpa using norm_sub_le (score Y r+score Y (-r)) (score Y (-r))
  have b:‖score Y (-r)‖≤‖score Y r+score Y (-r)‖+‖score Y r‖:=by
    simpa using norm_sub_le (score Y r+score Y (-r)) (score Y r)
  rcases dichotomy_uniform h pos clear r with left|right
  · constructor <;>linarith only [big,a,b,norm_nonneg (score (squareY Y) (r^2)),left]
  · constructor <;>linarith only [big,a,b,norm_nonneg (score (squareY Y) (r^2)),right]

#print axioms dichotomy_uniform
#print axioms both_from_reduced
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

