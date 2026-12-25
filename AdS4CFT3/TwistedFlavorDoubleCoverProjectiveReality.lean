import AdS4CFT3.TwistedFlavorDoubleCoverFixedSum
import AdS4CFT3.TwistedFlavorAllOrbitReality
/-! # Antiunitary symmetry up to a common center phase
On an actual nonempty solution, an a priori arbitrary common dilation
intertwining node-conjugation must be a level-k center phase. Both the
original ordinary determinant and the complex handle are then real.
The symmetry lifts through the two-sheet Weyl quotient; no particular
square-root orientation needs to be chosen. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

def ProjectiveReal {m:ℕ}(z:Point m):Prop:=∃c:ℂ,c≠0 ∧ supportOrbit (anti z)=supportOrbit (dilate c z)
theorem anti_low_value {m:ℕ}(z:Point m)(i:Fin m):anti z (low i)=starRingEnd ℂ (z (high i)):=rfl
theorem anti_high_value {m:ℕ}(z:Point m)(i:Fin m):anti z (high i)=starRingEnd ℂ (z (low i)):=rfl

theorem anti_lifts {m:ℕ}(z:Point m):anti (liftPoint z)=liftPoint (anti z):=by
  funext u;cases u with
  | inl i=>
    change anti (liftPoint z) (low i)=liftPoint (anti z) (low i)
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [anti_low_value,lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,map_neg]
  | inr i=>
    change anti (liftPoint z) (high i)=liftPoint (anti z) (high i)
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [anti_high_value,lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,map_neg]
theorem anti_square {m:ℕ}(z:Point m):squarePoint (anti z)=anti (squarePoint z):=by
  funext u;cases u <;>simp [squarePoint,anti,map_pow]
theorem dilation_lifts {m:ℕ}(z:Point m)(c:ℂ):liftPoint (dilate c z)=dilate c (liftPoint z):=by
  funext u;cases u with
  | inl i=>
    change liftPoint (dilate c z) (low i)=c*liftPoint z (low i)
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [lift_plus_low,lift_minus_low,dilate,mul_neg]
  | inr i=>
    change liftPoint (dilate c z) (high i)=c*liftPoint z (high i)
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
      simp only [lift_plus_high,lift_minus_high,dilate,mul_neg]
theorem dilation_square {m:ℕ}(z:Point m)(c:ℂ):squarePoint (dilate c z)=dilate (c^2) (squarePoint z):=by
  funext u;exact mul_pow _ _ _
theorem dilation_separated {m:ℕ}{z:Point m}{c:ℂ}(cn:c≠0)(sep:separated z):separated (dilate c z):=by
  constructor
  · intro i j eq;exact sep.1 (mul_left_cancel₀ cn eq)
  · intro i j eq;exact sep.2 (mul_left_cancel₀ cn eq)

theorem projective_lift {m:ℕ}{z:Point m}(sep:separated (liftPoint z))(h:ProjectiveReal (squarePoint z)):
    ProjectiveReal (liftPoint z):=by
  obtain ⟨c,cn,on⟩:=h;obtain ⟨b,eq⟩:=IsAlgClosed.exists_pow_nat_eq c (by norm_num:0<2)
  have bn:b≠0:=by intro e;apply cn;rw [←eq,e];norm_num
  have se:separated (liftPoint (dilate b z)):=by rw [dilation_lifts];exact dilation_separated bn sep
  have sq:supportOrbit (squarePoint (anti z))=supportOrbit (squarePoint (dilate b z)):=by rw [anti_square,dilation_square,eq,on]
  refine ⟨b,bn,?_⟩
  rw [anti_lifts,←dilation_lifts];exact equivalent_square_implies_equivalent_cover se sq

theorem physical_projective_real {n k:ℕ}{Y:Four}{z:Point n}(hn:0<n)(h:PhysicalPhase Y)
    (nz:∀u,z u≠0)(R:regularFour Y z)(sol:∀u,fourRows k 1 Y z u=1)(projective:ProjectiveReal z):
    starRingEnd ℂ (fourHandle k 1 Y z)=fourHandle k 1 Y z ∧
    starRingEnd ℂ (ordinaryFour k 1 Y z).det=(ordinaryFour k 1 Y z).det:=by
  obtain ⟨c,cn,on⟩:=projective
  have own:=support_self (anti z);rw [on] at own;obtain ⟨g,eq⟩:=own
  change act g (dilate c z)=anti z at eq
  have antiSol(u:Cartan n):fourRows k 1 Y (anti z) u=1:=by
    have a:=anti_original_rows (k:=k) h nz ((exch n).symm u);rw [sol,map_one,Equiv.apply_symm_apply] at a;exact a.symm
  have ck:c^k=1:=by
    have t:=antiSol (low (⟨0,hn⟩:Fin n));rw [←eq,rows_weyl,rows_dilate _ _ _ cn,sol,mul_one] at t;exact t
  have ds(u:Cartan n):fourRows k 1 Y (dilate c z) u=1:=by rw [rows_dilate _ _ _ cn,sol,ck,mul_one]
  have scores:pairScore Y (dilate c z)=pairScore Y z:=by
    funext i j;unfold pairScore;rw [ratio_dilate cn]
  constructor
  · rw [four_anti_handle h nz R,←eq,full_handle_weyl,handle_dilate _ _ cn ck]
  · rw [anti_ordinary_det h nz R,←eq,ordinary_weyl,on_solution_jac ds,on_solution_jac sol,scores]

#print axioms projective_lift
#print axioms physical_projective_real
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

