import AdS4CFT3.TwistedFlavorAngularNormalize
/-! Exponential pole factors are isolated exactly. The normalized angular
determinant is bounded by a polynomial raised to rank N, not the
wall-exponential scale N^(3/2). -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

def normalizedOff {N:ℕ}(G:Fin N→Fin N→ℂ):Matrix (Fin N) (Fin N) ℝ:=
  selfScale G * angularOff G * selfScale G

theorem normalized_off_positive {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)(hy:∀i j,0<pairDiss G i j):
    (normalizedOff G).PosSemidef:=by
  unfold normalizedOff
  have E:(selfScale G)ᴴ=selfScale G:=by ext i j;simp [selfScale,Matrix.diagonal_apply,eq_comm];split_ifs with e <;>simp_all
  have P:=(angular_off_pos G h hy).mul_mul_conjTranspose_same (selfScale G)
  rwa [E] at P

theorem det_one_plus_nonnegative {N:ℕ}(M:Matrix (Fin N) (Fin N) ℝ)(h:M.PosSemidef):
    (1:ℝ)≤(1+M).det ∧ (1+M).det≤(1+M.trace)^N:=by
  let U:=h.isHermitian.eigenvectorUnitary
  have E:M=Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal h.isHermitian.eigenvalues):=by
    simpa [U] using h.isHermitian.spectral_theorem
  have E2:(1+M).det=∏i,(1+h.isHermitian.eigenvalues i):=by
    conv_lhs => rw [E]
    rw [←map_one (Unitary.conjStarAlgAut ℝ _ U),←map_add]
    rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,mul_right_comm,←Matrix.det_mul,
      show (U:Matrix (Fin N) (Fin N) ℝ)*star (U:Matrix (Fin N) (Fin N) ℝ)=1 from U.2.2,Matrix.det_one,one_mul,←Matrix.diagonal_one,Matrix.diagonal_add,Matrix.det_diagonal]
  have tr:M.trace=∑ i,h.isHermitian.eigenvalues i:=by simpa using h.isHermitian.trace_eq_sum_eigenvalues
  rw [E2,tr]
  constructor
  · exact Finset.one_le_prod₀ (fun i _=>by linarith [h.eigenvalues_nonneg i])
  · have H:(1+∑ i,h.isHermitian.eigenvalues i)^N = ∏i:Fin N,(1+∑ j,h.isHermitian.eigenvalues j):=by simp
    rw [H]
    apply Finset.prod_le_prod₀
    · intro i _;linarith [h.eigenvalues_nonneg i]
    · intro i hi
      linarith [Finset.single_le_sum (fun j _=>h.eigenvalues_nonneg j) hi]

theorem normalized_trace_bound {N:ℕ}(G:Fin N→Fin N→ℂ)(hy:∀i j,0<pairDiss G i j)
    (C:ℝ)(hc:0≤C)(hr:∀i j,pairDiss G i j≤C*pairDiss G i i):
    (normalizedOff G).trace≤(N:ℝ)^2*C/2:=by
  unfold Matrix.trace normalizedOff selfScale
  simp only [Matrix.diag_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,angularOff,Matrix.add_apply,Matrix.diagonal_apply_eq]
  have row (i:Fin N):rowTotals (offDiss G) i≤(N:ℝ)*C*pairDiss G i i:=by
    unfold rowTotals
    calc
      _≤∑j:Fin N,C*pairDiss G i i:=by
        apply Finset.sum_le_sum
        intro j _
        unfold offDiss
        split_ifs
        · exact mul_nonneg hc (hy i i).le
        · exact hr i j
      _=_:=by simp;ring
  calc
    _≤∑i:Fin N,(N:ℝ)*C/2:=by
      apply Finset.sum_le_sum
      intro i _
      have hp:0<selfWeight G i:=mul_pos (by norm_num) (hy i i)
      have hs:0<Real.sqrt (selfWeight G i):=Real.sqrt_pos.2 hp
      have rs:=Real.sq_sqrt hp.le
      simp only [offDiss,if_true,add_zero]
      calc
        _=rowTotals (offDiss G) i / selfWeight G i:=by field_simp; rw [rs];ring
        _≤(N:ℝ)*C/2:=by
          apply (div_le_iff₀ hp).2
          unfold selfWeight
          linarith [row i]
    _=_:=by simp;ring

theorem angular_normalized_polynomial {N:ℕ}(G:Fin N→Fin N→ℂ)
    (h:∀i j,star (G i j)= -G j i)(hy:∀i j,0<pairDiss G i j)
    (C:ℝ)(hc:0≤C)(hr:∀i j,pairDiss G i j≤C*pairDiss G i i):
    1≤(normalizedAngular G).det ∧ (normalizedAngular G).det≤(1+(N:ℝ)^2*C/2)^N:=by
  rw [norm_angular_split G hy]
  change 1≤(1+normalizedOff G).det ∧ (1+normalizedOff G).det≤_
  obtain ⟨lo,up⟩:=det_one_plus_nonnegative (normalizedOff G) (normalized_off_positive G h hy)
  refine ⟨lo,up.trans ?_⟩
  have t0:0≤(normalizedOff G).trace:=(normalized_off_positive G h hy).trace_nonneg
  gcongr
  exact normalized_trace_bound G hy C hc hr

theorem genuine_angular_polynomial {N:ℕ}{p:Region}{t η:ℝ}{w:Point N}
    (ha:0<p.α)(hb:0<p.β)(S:State p t η w):
    let G:=fun i j=>coeff p (dif w i j)
    1≤(normalizedAngular G).det ∧
      (normalizedAngular G).det≤(1+(N:ℝ)^2*(3/(cosFloor p)^2)/2)^N:=by
  dsimp only
  have H (i j:Fin N):star (coeff p (dif w i j))= -coeff p (dif w j i):=by
    have E:dif w j i=Chamber.flip (dif w i j):=by
      calc
        dif w j i=dif (reflect w) j i:=congrArg (fun u=>dif u j i) (reflection S)
        _=_:=dif_reflect w j i
    change starRingEnd ℂ (coeff p (dif w i j))=_
    have e:=coeffFlip p (dif w i j)
    rw [←E] at e
    rw [e,neg_neg]
  apply angular_normalized_polynomial _ H (fun i j=>dissipative (S.1 i j))
  · positivity
  · exact genuine_row_bound ha hb S

#print axioms genuine_angular_polynomial
#print axioms angular_normalized_polynomial
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
