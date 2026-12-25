import AdS4CFT3.TwistedFlavorWallComparison
import Mathlib.Analysis.Matrix.PosDef
/-! Normalize the angular stiffness by the actual self-scattering terms.
The spectral estimate for this block does not require local root spacing. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

def selfWeight {N:ℕ}(G:Fin N→Fin N→ℂ)(i:Fin N):ℝ:=2*pairDiss G i i
def offDiss {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>if i=j then 0 else pairDiss G i j
def angularOff {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (rowTotals (offDiss G))+offDiss G
def selfScale {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i=>(Real.sqrt (selfWeight G i))⁻¹)
def normalizedAngular {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ :=
  selfScale G * angularBlock G * selfScale G

theorem angular_split {N:ℕ}(G:Fin N→Fin N→ℂ):
    angularBlock G=Matrix.diagonal (selfWeight G)+angularOff G:=by
  have rows (i:Fin N):rowTotals (pairDiss G) i = pairDiss G i i+rowTotals (offDiss G) i:=by
    unfold rowTotals
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have z:offDiss G i i=0:=by simp [offDiss]
    rw [z,add_zero]
    have h:∑j∈(univ.erase i),pairDiss G i j=∑j∈(univ.erase i),offDiss G i j:=by
      apply sum_congr rfl
      intro j hj
      simp [offDiss,Ne.symm (mem_erase.mp hj).1]
    rw [h];ring
  ext i j
  by_cases h:i=j
  · subst j
    simp [angularBlock,angularOff,offDiss,selfWeight,rows]
    ring
  · simp [angularBlock,angularOff,offDiss,selfWeight,Matrix.diagonal_apply,h]

theorem angular_off_pos {N:ℕ}(G:Fin N→Fin N→ℂ)(h:∀i j,star (G i j)= -G j i)
    (hy:∀i j,0<pairDiss G i j):
    (angularOff G).PosSemidef:=by
  have sym (i j:Fin N):offDiss G j i=offDiss G i j:=by
    by_cases e:i=j <;>simp [offDiss,e,Ne.symm,(anti_conj_parts G h).2]
  have pos (i j:Fin N):0≤offDiss G i j:=by
    unfold offDiss;split_ifs; exact le_rfl; exact (hy i j).le
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    ext i j
    simp [angularOff,Matrix.diagonal_apply,sym,eq_comm]
    split_ifs with e <;>simp_all
  · intro x
    have e:star x=x:=by ext; simp
    rw [e]
    have F:=stiffness_energy (offDiss G) sym x 1 (by norm_num)
    simp only [one_smul,one_mul] at F
    rw [angularOff,F]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg (pos i j) (sq_nonneg _))))

theorem norm_angular_split {N:ℕ}(G:Fin N→Fin N→ℂ)(hy:∀i j,0<pairDiss G i j):
    normalizedAngular G=1+selfScale G*angularOff G*selfScale G:=by
  unfold normalizedAngular
  rw [angular_split,Matrix.mul_add,Matrix.add_mul]
  have E:selfScale G*Matrix.diagonal (selfWeight G)*selfScale G=1:=by
    unfold selfScale
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Pi.mul_apply,Matrix.one_apply_eq]
      have P:0<selfWeight G i:=by unfold selfWeight; exact mul_pos (by norm_num) (hy i i)
      have R:=Real.sq_sqrt P.le
      field_simp [Real.sqrt_ne_zero'.mpr P]
      nlinarith
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [E]

theorem normalized_det_exact {N:ℕ}(G:Fin N→Fin N→ℂ)(hy:∀i j,0<pairDiss G i j):
    (angularBlock G).det=(∏i,selfWeight G i)*(normalizedAngular G).det:=by
  unfold normalizedAngular
  rw [Matrix.det_mul,Matrix.det_mul]
  have E:(∏i,selfWeight G i)*(selfScale G).det*(selfScale G).det=1:=by
    unfold selfScale
    rw [Matrix.det_diagonal,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    have P:0<selfWeight G i:=by unfold selfWeight; exact mul_pos (by norm_num) (hy i i)
    have R:=Real.sq_sqrt P.le
    field_simp [Real.sqrt_ne_zero'.mpr P]
    nlinarith
  calc
    _=1*(angularBlock G).det:=by ring
    _=_:=by rw [←E];ring

#print axioms normalized_det_exact
#print axioms angular_off_pos
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
