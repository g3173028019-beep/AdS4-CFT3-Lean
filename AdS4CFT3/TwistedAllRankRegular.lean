import AdS4CFT3.TwistedAllRankVacuum
import AdS4CFT3.TwistedBetheIsolation
/-! # The unique chamber orbit is physically admissible and contributes positively
No Weyl coincidence, matter pole, zero ordinary Bethe determinant, or zero
genus-three handle occurs. Isolation holds inside the full complex solution
set, not merely on the real conjugate-paired homotopy slice. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set
private theorem strip_exp_inj {a b:ℂ}(ha:a.im∈Ioo 0 (2*Real.pi))(hb:b.im∈Ioo 0 (2*Real.pi))(H:Complex.exp a=Complex.exp b):a=b:=by
  have c:center.im=Real.pi:=by simp [center,Complex.mul_im]
  apply sub_left_injective (b:=center)
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
  · rw [Complex.sub_im,c];linarith [ha.1]
  · rw [Complex.sub_im,c];linarith [ha.2]
  · rw [Complex.sub_im,c];linarith [hb.1]
  · rw [Complex.sub_im,c];linarith [hb.2]
  · rw [Complex.exp_sub,Complex.exp_sub,H]
private theorem low_sep {N:ℕ}{w:Point N}(S:State 1 w):Function.Injective (w∘low):=by
  intro i j e
  change w (low i)=w (low j) at e
  have g:logged 1 w (low i)=logged 1 w (low j):=by
    change (1:ℂ)*w (low i)+(∑l,L (w (high l)-w (low i)))=1*w (low j)+(∑l,L (w (high l)-w (low j)))
    rw [e]
  change logged (↑(1:ℕ)) w (low i)=logged (↑(1:ℕ)) w (low j) at g
  rw [final_label S (low i),final_label S (low j)] at g
  have per:period≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have Q:(canonical (low i):ℂ)=(canonical (low j):ℂ):=mul_right_cancel₀ per g
  have Q':canonical (low i)=canonical (low j):=by exact_mod_cast Q
  change -((i:ℕ):ℤ)= -((j:ℕ):ℤ) at Q';apply Fin.ext;omega
theorem state_separated {N:ℕ}{w:Point N}(S:State 1 w):separated w:=by
  refine ⟨low_sep S,?_⟩;intro i j e;change w (high i)=w (high j) at e
  rw [high_im S i,high_im S j] at e
  exact low_sep S ((starRingEnd ℂ).injective (add_right_cancel e))
theorem hol_separated {N:ℕ}{w:Point N}(S:State 1 w):separated (hol w):=by
  constructor
  · intro i j e;apply (state_separated S).1;exact strip_exp_inj (state_chart S _) (state_chart S _) e
  · intro i j e;apply (state_separated S).2;exact strip_exp_inj (state_chart S _) (state_chart S _) e
private theorem ratio {N:ℕ}(w:Point N)(i j:Fin N):hol w (high j)/hol w (low i)=Complex.exp (dif w i j):=by rw [dif,Complex.exp_sub];rfl
theorem hol_scattering {N:ℕ}{w:Point N}(h:chamber w):noScatteringZero (hol w):=by
  intro i j;rw [ratio];exact right_regular (inside (h i j))
theorem hol_det {N:ℕ}{w:Point N}(S:State 1 w):(ordinaryAt 1 (hol w)).det≠0:=by
  have sol:=endpoint_solution S
  have m:multiplicative 1 (hol w)=fun _=>1:=funext sol
  unfold ordinaryAt;rw [Matrix.det_mul,Matrix.det_diagonal,m];simp only [prod_const_one,one_mul,Nat.cast_one]
  apply det_ne_zero_dissipative (k:=1) one_ne_zero;intro i j;unfold G;rw [ratio];exact scatter_dissipative (inside (S.1 i j))
private theorem matter_nz {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)(i j:Fin N):matterAt z i j≠0:=by
  let x:=z (low i);let y:=z (high j);have nx:x≠0:=nz _
  have F:=reg i j;change 1-I*(y/x)≠0 ∧ 1+I*(y/x)≠0 at F
  have hy:y-I*x=(-I)*x*(1+I*(y/x)):=by field_simp [nx];linear_combination y*Complex.I_sq
  have hx:x-I*y=x*(1-I*(y/x)):=by field_simp [nx]
  change (y-I*x)*(x-I*y)≠0;rw [hy,hx]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nx) F.2) (mul_ne_zero nx F.1)
private theorem vector_nz {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(sep:separated z)(i j:Fin N):vectorAt z i j≠0:=by
  by_cases e:i=j
  · simp [vectorAt,e]
  · rw [vectorAt,if_neg e];apply mul_ne_zero
    · intro q;exact e (sep.1 ((div_eq_one_iff_eq (nz _)).mp (sub_eq_zero.mp q).symm)).symm
    · intro q;exact e (sep.2 ((div_eq_one_iff_eq (nz _)).mp (sub_eq_zero.mp q).symm)).symm
theorem hol_positive {N:ℕ}{w:Point N}(S:State 1 w):0<(handleAt 1 (hol w)).re:=by
  have nz(u:Cartan N):hol w u≠0:=Complex.exp_ne_zero _
  have f:handleAt 1 (hol w)≠0:=by
    unfold handleAt;apply mul_ne_zero (pow_ne_zero _ (by norm_num));apply pow_ne_zero;apply mul_ne_zero (hol_det S)
    apply div_ne_zero (prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>matter_nz nz (hol_scattering S.1) i j)
    apply mul_ne_zero _ (prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>vector_nz nz (hol_separated S) i j)
    apply prod_ne_zero_iff.mpr;intro i _;apply pow_ne_zero;exact mul_ne_zero (nz _) (nz _)
  have pair:=forced_pairing (by decide:0<1) S.1 (final_label S) (canonical_complementary N)
  have p:handleAt 1 (hol w)=((‖amplitude 1 (fun i=>hol w (low i))‖^2:ℝ):ℂ):=by
    calc
      _=handleAt 1 (paired (fun i=>hol w (low i))):=congrArg (handleAt 1) pair
      _=_:=paired_nonnegative 1 _ (fun _=>nz _)
  rw [p] at f ⊢;simp only [Complex.ofReal_ne_zero,Complex.ofReal_re] at f ⊢
  exact lt_of_le_of_ne (sq_nonneg _) f.symm
theorem hol_isolated {N:ℕ}{w:Point N}(S:State 1 w):IsolatedAt (solutionSet N 1) (hol w):=
  nonsingular_isolated (fun _=>Complex.exp_ne_zero _) (hol_scattering S.1) (endpoint_solution S) (hol_det S)
theorem all_rank_admissible_orbit (N:ℕ):∃w:Point N,State 1 w ∧ separated (hol w) ∧ IsolatedAt (solutionSet N 1) (hol w)
    ∧ (ordinaryAt 1 (hol w)).det≠0 ∧ 0<(handleAt 1 (hol w)).re ∧
    ∀v:Point N,chamber v→physicalChart v→hol v∈solutionSet N 1→separated v→∃g:Weyl N,act g v=w:=by
  obtain ⟨w,S⟩:=every_stage N ⟨1,zero_le_one,le_rfl⟩
  refine ⟨w,S,hol_separated S,hol_isolated S,hol_det S,hol_positive S,?_⟩
  intro v c chart sol sep;obtain ⟨g,lg⟩:=canonicalize c chart sol sep
  exact ⟨g,unique_with_label (by decide) (chamber_act c g) S.1 lg (final_label S)⟩
#print axioms all_rank_admissible_orbit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

