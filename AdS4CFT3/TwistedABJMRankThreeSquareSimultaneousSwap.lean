import AdS4CFT3.TwistedABJMRankThreeReducedRegularity
import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
/-! # Two equivalent orientations of the isolated square
Simultaneously exchanging both chiral flavor pairs amounts to
picking the opposite zero edge as base. In the exact reduced
variables this is z'=z Y₀Y₂, r'=r. The four exterior coefficients
are exchanged in pairs with the same nonzero scaling factor
(Y₀Y₂)^k; the exterior scale transforms by that same factor,
and the balanced flavor K is unchanged. The two genuine
rational constraints therefore transfer exactly. This reduces
all four within-doublet orientations to two for exclusion
certificates without discarding either inequivalent orientation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem square_swap_reduced_algebra {a b c d S K:ℂ}
    (nc:c≠0)(P:a*b=c*d)(Q:S*(c-b)=K*b*(a-c)):
    b*a=d*c∧S*(d-a)=K*a*(b-d):=by
  refine ⟨by linear_combination P,?_⟩
  apply mul_left_cancel₀ nc
  linear_combination -S*P-a*Q-K*a*P

theorem orientDoublets_both_squareK(Y:Flavors):
    squareFlavorK (orientDoublets Y true true)=squareFlavorK Y:=by
  unfold squareFlavorK
  simp only [orientDoublets, Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change Y 1*Y 0*(Y 3-Y 2)/(Y 1-Y 0)=Y 0*Y 1*(Y 2-Y 3)/(Y 0-Y 1)
  rw [show Y 3-Y 2=-(Y 2-Y 3) by ring,show Y 1-Y 0=-(Y 0-Y 1) by ring,
    mul_neg,neg_div_neg_eq,mul_comm (Y 1)]

theorem both_swap_reduced_values (k:ℕ)(τ:ℂ){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y){z r:ℂ}(nz:z≠0):
    let V:=orientDoublets Y true true
    let t:=z*Y 0*Y 2
    let s:=(Y 0*Y 2)^k
    rankThreeReducedA V t=s*rankThreeReducedB k Y z∧
      rankThreeReducedB k V t=s*rankThreeReducedA Y z∧
      rankThreeReducedC k τ V t r=s*rankThreeReducedD k τ Y z r∧
      rankThreeReducedD k τ V t r=s*rankThreeReducedC k τ Y z r∧
      rankThreeReducedScale k τ V t r=s*rankThreeReducedScale k τ Y z r:=by
  let V:=orientDoublets Y true true
  let t:=z*Y 0*Y 2
  let s:=(Y 0*Y 2)^k
  have H:Y 0*Y 1*Y 2*Y 3=1:=by simpa [balanced,Fin.prod_univ_four] using B
  have J:Y 1*Y 3=(Y 0*Y 2)⁻¹:=by
    apply mul_left_cancel₀ (mul_ne_zero (ny 0) (ny 2))
    rw [mul_inv_cancel₀ (mul_ne_zero (ny 0) (ny 2))]
    linear_combination H
  have Z:t*Y 1*Y 3=z:=by unfold t;linear_combination z*H
  have U:r/(t*Y 3)=Y 1*r/z:=by
    unfold t
    field_simp [nz,ny 0,ny 2,ny 3]
    linear_combination -r*H
  have W:Y 0*r/t=r/(z*Y 2):=by unfold t;field_simp [nz,ny 0,ny 2]
  have C:(Y 3)⁻¹=(Y 0*Y 2)*Y 1:=by
    apply mul_right_cancel₀ (ny 3)
    rw [inv_mul_cancel₀ (ny 3)]
    linear_combination -H
  have D:(Y 0*Y 2)*(Y 2)⁻¹=Y 0:=by field_simp [ny 2]
  have s0:s≠0:=pow_ne_zero _ (mul_ne_zero (ny 0) (ny 2))
  have s1:s*((Y 0*Y 2)⁻¹)^k=1:=by
    unfold s;rw [←mul_pow,mul_inv_cancel₀ (mul_ne_zero (ny 0) (ny 2)),one_pow]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold rankThreeReducedA rankThreeReducedB
    rw [orientDoublets_matter,←mul_assoc,s1,one_mul]
  · unfold rankThreeReducedB rankThreeReducedA
    change ((Y 1*Y 3)⁻¹)^k*matter V (t*Y 1*Y 3)=s*matter Y z
    rw [J,inv_inv,Z,orientDoublets_matter]
  · unfold rankThreeReducedC rankThreeReducedD
    change τ*((Y 3)⁻¹)^k*matter V (r/(t*Y 3))=s*(τ*(Y 1)^k*matter Y (Y 1*r/z))
    rw [C,mul_pow,U,orientDoublets_matter]
    unfold s
    ring
  · unfold rankThreeReducedD rankThreeReducedC
    change τ*(Y 0)^k*matter V (Y 0*r/t)=s*(τ*((Y 2)⁻¹)^k*matter Y (r/(z*Y 2)))
    rw [W,orientDoublets_matter]
    unfold s
    have E:(Y 0*Y 2)^k*((Y 2)⁻¹)^k=(Y 0)^k:=by rw [←mul_pow,D]
    linear_combination -τ*matter Y (r/(z*Y 2))*E
  · unfold rankThreeReducedScale
    change τ*t^k*(matter V t*matter V (t*Y 1*Y 3)*matter V r)=
      s*(τ*z^k*(matter Y z*matter Y (z*Y 0*Y 2)*matter Y r))
    rw [Z,orientDoublets_matter,orientDoublets_matter,orientDoublets_matter]
    unfold t s
    simp only [mul_pow]
    ring

theorem both_swap_admissible {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y){z r:ℂ}
    (H:rankThreeAdmissibleRatios Y z r):
    rankThreeAdmissibleRatios (orientDoublets Y true true) (z*Y 0*Y 2) r:=by
  let V:=orientDoublets Y true true
  let t:=z*Y 0*Y 2
  have D:Y 0*Y 1*Y 2*Y 3=1:=by simpa [balanced,Fin.prod_univ_four] using B
  have Z:t*Y 1*Y 3=z:=by unfold t;linear_combination z*D
  have U:r/(t*Y 3)=Y 1*r/z:=by
    unfold t
    field_simp [H.1,ny 0,ny 2,ny 3]
    linear_combination -r*D
  have W:Y 0*r/t=r/(z*Y 2):=by unfold t;field_simp [H.1,ny 0,ny 2]
  change t≠0∧r≠0∧regular V t∧regular V (t*Y 1*Y 3)∧
    regular V (r/(t*Y 3))∧regular V (Y 0*r/t)∧regular V r
  rw [Z,U,W]
  simp only [V,orientDoublets_regular]
  exact ⟨mul_ne_zero (mul_ne_zero H.1 (ny 0)) (ny 2),H.2.1,H.2.2.2.1,
    H.2.2.1,H.2.2.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.2⟩

theorem both_swap_reduced_constraints(k:ℕ)(τ:ℂ)(nt:τ≠0){Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y){z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)
    (T:τ^3*(Y 0*Y 1)^k*r^k=1)
    (P:rankThreeReducedA Y z*rankThreeReducedB k Y z=
      rankThreeReducedC k τ Y z r*rankThreeReducedD k τ Y z r)
    (Q:rankThreeReducedScale k τ Y z r*(rankThreeReducedC k τ Y z r-rankThreeReducedB k Y z)=
      squareFlavorK Y*rankThreeReducedB k Y z*(rankThreeReducedA Y z-rankThreeReducedC k τ Y z r)):
    let V:=orientDoublets Y true true
    let t:=z*Y 0*Y 2
    rankThreeAdmissibleRatios V t r∧τ^3*(V 0*V 1)^k*r^k=1∧
      rankThreeReducedA V t*rankThreeReducedB k V t=
        rankThreeReducedC k τ V t r*rankThreeReducedD k τ V t r∧
      rankThreeReducedScale k τ V t r*(rankThreeReducedC k τ V t r-rankThreeReducedB k V t)=
        squareFlavorK V*rankThreeReducedB k V t*(rankThreeReducedA V t-rankThreeReducedC k τ V t r):=by
  obtain ⟨a,b,c,d,S⟩:=both_swap_reduced_values k τ ny B H.1
  have C:rankThreeReducedC k τ Y z r≠0:=
    mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ (inv_ne_zero (ny 2))))
      (torus_matter_nz Y _ H.2.2.2.2.1 ny)
  obtain ⟨P',Q'⟩:=square_swap_reduced_algebra C P Q
  refine ⟨both_swap_admissible ny B H,?_,?_,?_⟩
  · change τ^3*(Y 1*Y 0)^k*r^k=1
    rw [mul_comm (Y 1)];exact T
  · rw [a,b,c,d]
    linear_combination ((Y 0*Y 2)^k)^2*P'
  · rw [S,c,b,a,orientDoublets_both_squareK]
    linear_combination ((Y 0*Y 2)^k)^2*Q'

#print axioms both_swap_reduced_constraints
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
