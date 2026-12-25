import AdS4CFT3.TwistedFlavorPairedDet
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

theorem stiffness_energy {N:ℕ}(Y:Matrix (Fin N) (Fin N) ℝ)
    (hy:∀i j,Y j i=Y i j)(x:Fin N→ℝ)(s:ℝ)(hs:s^2=1):
    x ⬝ᵥ ((Matrix.diagonal (rowTotals Y)+s • Y)*ᵥ x) =
      (1/2:ℝ)*∑i,∑j,Y i j*(x i+s*x j)^2 := by
  have swap : (∑i,∑j,Y i j*x j^2) = ∑i,∑j,Y i j*x i^2 := by
    rw [Finset.sum_comm]
    simp_rw [hy]
  have id1 : (∑i,∑j,Y i j*(x i+s*x j)^2) =
      (∑i,∑j,Y i j*x i^2)+(∑i,∑j,Y i j*x j^2)+
        2*s*(∑i,∑j,x i*(Y i j*x j)) := by
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    linear_combination Y i j*x j^2*hs
  rw [id1,swap]
  have dh : Matrix.diagonal (rowTotals Y) *ᵥ x = (fun i => rowTotals Y i*x i) := by
    ext i
    exact Matrix.mulVec_diagonal _ _ _
  rw [Matrix.add_mulVec,dh, Matrix.smul_mulVec,dotProduct_add]
  have hd : x ⬝ᵥ (fun i => rowTotals Y i * x i) = ∑ i, ∑ j, Y i j * x i^2 := by
    unfold dotProduct rowTotals
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs' : x ⬝ᵥ (s • (Y *ᵥ x)) = s * ∑ i,∑ j,x i*(Y i j*x j) := by
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd,hs']
  ring

theorem angular_energy {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)(x:Fin N→ℝ):
    x ⬝ᵥ (angularBlock G *ᵥ x) = (1/2:ℝ)*∑i,∑j,pairDiss G i j*(x i+x j)^2 := by
  simpa [angularBlock] using stiffness_energy (pairDiss G) (anti_conj_parts G h).2 x 1 (by norm_num)

theorem radial_energy {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)(x:Fin N→ℝ):
    x ⬝ᵥ (radialBlock G *ᵥ x) = (1/2:ℝ)*∑i,∑j,pairDiss G i j*(x i-x j)^2 := by
  simpa [radialBlock,sub_eq_add_neg] using stiffness_energy (pairDiss G) (anti_conj_parts G h).2 x (-1) (by norm_num)

theorem angular_posDef {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)(hy:∀i j,0<pairDiss G i j):
    (angularBlock G).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    simp [angularBlock,Matrix.diagonal_apply,(anti_conj_parts G h).2,eq_comm]
    split_ifs with e <;> simp_all
  · intro x hx
    have e:star x=x:=by ext; simp
    rw [e,angular_energy G h]
    obtain ⟨i,hi⟩:∃i,x i≠0 := by
      by_contra! hn
      apply hx;ext i; exact hn i
    apply mul_pos (by norm_num)
    apply Finset.sum_pos' (fun j _=>Finset.sum_nonneg (fun l _=>mul_nonneg (hy j l).le (sq_nonneg _)))
    refine ⟨i,Finset.mem_univ _,?_⟩
    apply Finset.sum_pos' (fun j _=>mul_nonneg (hy i j).le (sq_nonneg _))
    exact ⟨i,Finset.mem_univ _,mul_pos (hy i i) (sq_pos_of_ne_zero (by intro hz;apply hi;linarith))⟩

theorem radial_posSemidef {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)(hy:∀i j,0<pairDiss G i j):
    (radialBlock G).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    ext i j
    simp [radialBlock,Matrix.diagonal_apply,(anti_conj_parts G h).2,eq_comm]
    split_ifs with e <;> simp_all
  · intro x
    have e:star x=x:=by ext; simp
    rw [e,radial_energy G h]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg (hy i j).le (sq_nonneg _))))

#print axioms angular_posDef
#print axioms radial_posSemidef
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
