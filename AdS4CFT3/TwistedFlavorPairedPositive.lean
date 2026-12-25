import AdS4CFT3.TwistedFlavorPairedEnergy
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic Physical
open scoped Matrix

theorem radialSchur_posDef {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ)
    (hk:k≠0)(h:∀i j,star (G i j)= -G j i)(hy:∀i j,0<pairDiss G i j):
    (radialSchur k G).PosDef := by
  have A:=angular_posDef G h hy
  have L:=radial_posSemidef G h hy
  have ee : (mixedBlock k G)ᴴ=(mixedBlock k G).transpose := by ext; simp
  have P:(radialSchur k G).PosSemidef := by
    unfold radialSchur
    rw [←ee]
    exact L.add (A.inv.posSemidef.mul_mul_conjTranspose_same _)
  apply (P.posDef_iff_det_ne_zero).2
  intro e
  have D:=paired_schur_det k G h A.det_pos.ne'
  rw [e,abs_zero,mul_zero,norm_eq_zero] at D
  exact det_ne_zero_dissipative hk hy D

theorem paired_positive_factorization {N:ℕ}(k:ℝ)(G:Fin N→Fin N→ℂ)
    (hk:k≠0)(h:∀i j,star (G i j)= -G j i)(hy:∀i j,0<pairDiss G i j):
    ‖(jMatrix (k:ℂ) G).det‖ = (angularBlock G).det * (radialSchur k G).det := by
  have A:=angular_posDef G h hy
  have S:=radialSchur_posDef k G hk h hy
  rw [paired_schur_det k G h A.det_pos.ne',abs_of_pos A.det_pos,abs_of_pos S.det_pos]

theorem genuine_paired_factorization {N k:ℕ}{p:Region}{η:ℝ}{w:Point N}
    (hk:0<k)(S:State p (levelTime k hk) η w):
    ‖(jMatrix (k:ℂ) (pairScore (fug (lift p)) (hol w))).det‖ =
      (angularBlock (fun i j=>coeff p (dif w i j))).det *
      (radialSchur k (fun i j=>coeff p (dif w i j))).det := by
  have E:pairScore (fug (lift p)) (hol w)=fun i j=>coeff p (dif w i j):=by
    funext i j;unfold pairScore;rw [holRat,score_slope (S.1 i j)]
  have flipEq (i j:Fin N):dif w j i=Chamber.flip (dif w i j):=by
    calc
      dif w j i=dif (reflect w) j i:=congrArg (fun u=>dif u j i) (reflection S)
      _=_:=dif_reflect w j i
  have H (i j:Fin N):star (coeff p (dif w i j))= -coeff p (dif w j i):=by
    change starRingEnd ℂ (coeff p (dif w i j))=_
    have e:=coeffFlip p (dif w i j)
    rw [←flipEq i j] at e
    rw [e,neg_neg]
  rw [E]
  exact paired_positive_factorization _ _ (by exact_mod_cast hk.ne') H (fun i j=>dissipative (S.1 i j))

#print axioms genuine_paired_factorization
#print axioms paired_positive_factorization
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
