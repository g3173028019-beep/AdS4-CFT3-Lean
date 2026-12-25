import AdS4CFT3.TwistedGeneralLevel
/-! # True positive-level vacua have nonzero genus-three weights.
The original k=1 regularity proof extends to the homotopy stage 1/k.
The common shift does not alter scattering or Weyl separation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set

theorem shifted_hol {N:ℕ}(w:Point N)(c:ℂ):
    hol (shiftPoint c w)=centerRotate (Complex.exp c) (hol w):=by
  funext u;simp [hol,shiftPoint,centerRotate,Complex.exp_add,mul_comm]

theorem separated_rotate {N:ℕ}{z:Point N}(h:separated z){ζ:ℂ}(nz:ζ≠0):
    separated (centerRotate ζ z):=by
  exact ⟨fun i j eq=>h.1 (mul_left_cancel₀ nz eq),fun i j eq=>h.2 (mul_left_cancel₀ nz eq)⟩

theorem level_log_sep {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):
    separated w:=by
  have lo:Function.Injective (w∘low):=by
    intro i j e;change w (low i)=w (low j) at e
    have g:logged k w (low i)=logged k w (low j):=by
      change (k:ℂ)*w (low i)+(∑l,L (w (high l)-w (low i)))=(k:ℂ)*w (low j)+(∑l,L (w (high l)-w (low j)))
      rw [e]
    rw [level_logged hk S,level_logged hk S] at g
    have per:period≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have Q:(canonical (low i):ℂ)=(canonical (low j):ℂ):=mul_right_cancel₀ per (add_right_cancel g)
    have Q':canonical (low i)=canonical (low j):=by exact_mod_cast Q
    change -((i:ℕ):ℤ)= -((j:ℕ):ℤ) at Q';apply Fin.ext;omega
  refine ⟨lo,?_⟩
  intro i j e;change w (high i)=w (high j) at e
  rw [high_im S i,high_im S j] at e
  exact lo ((starRingEnd ℂ).injective (add_right_cancel e))

private theorem level_strip_exp_inj {a b:ℂ}(ha:a.im∈Ioo 0 (2*Real.pi))(hb:b.im∈Ioo 0 (2*Real.pi))(H:Complex.exp a=Complex.exp b):a=b:=by
  have c:center.im=Real.pi:=by simp [center,Complex.mul_im]
  apply sub_left_injective (b:=center)
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
  · rw [Complex.sub_im,c];linarith [ha.1]
  · rw [Complex.sub_im,c];linarith [ha.2]
  · rw [Complex.sub_im,c];linarith [hb.1]
  · rw [Complex.sub_im,c];linarith [hb.2]
  · rw [Complex.exp_sub,Complex.exp_sub,H]
private theorem level_matter_nz {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)(i j:Fin N):matterAt z i j≠0:=by
  let x:=z (low i);let y:=z (high j);have nx:x≠0:=nz _
  have F:=reg i j;change 1-I*(y/x)≠0 ∧ 1+I*(y/x)≠0 at F
  have hy:y-I*x=(-I)*x*(1+I*(y/x)):=by field_simp [nx];linear_combination y*Complex.I_sq
  have hx:x-I*y=x*(1-I*(y/x)):=by field_simp [nx]
  change (y-I*x)*(x-I*y)≠0;rw [hy,hx]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nx) F.2) (mul_ne_zero nx F.1)
private theorem level_vector_nz {N:ℕ}{z:Point N}(nz:∀u,z u≠0)(sep:separated z)(i j:Fin N):vectorAt z i j≠0:=by
  by_cases e:i=j
  · simp [vectorAt,e]
  · rw [vectorAt,if_neg e];apply mul_ne_zero
    · intro q;exact e (sep.1 ((div_eq_one_iff_eq (nz _)).mp (sub_eq_zero.mp q).symm)).symm
    · intro q;exact e (sep.2 ((div_eq_one_iff_eq (nz _)).mp (sub_eq_zero.mp q).symm)).symm
theorem level_hol_sep {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):
    separated (hol w):=by
  constructor
  · intro i j e;apply (level_log_sep hk S).1;exact level_strip_exp_inj (state_chart S _) (state_chart S _) e
  · intro i j e;apply (level_log_sep hk S).2;exact level_strip_exp_inj (state_chart S _) (state_chart S _) e

theorem level_hol_det {N k:ℕ}(hk:0<k){v:Point N}(h:chamber v)(sol:hol v∈solutionSet N k):
    (ordinaryAt k (hol v)).det≠0:=by
  have m:multiplicative k (hol v)=fun _=>1:=funext sol
  unfold ordinaryAt;rw [Matrix.det_mul,Matrix.det_diagonal,m];simp only [prod_const_one,one_mul]
  apply det_ne_zero_dissipative (k:=(k:ℝ)) (by exact_mod_cast hk.ne')
  intro i j;unfold G
  have ratio:hol v (high j)/hol v (low i)=Complex.exp (dif v i j):=by rw [dif,Complex.exp_sub];rfl
  rw [ratio];exact scatter_dissipative (inside (h i j))

theorem handle_nonzero_of_regular {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)
    (sep:separated z)(det:(ordinaryAt k z).det≠0):handleAt k z≠0:=by
  unfold handleAt;apply mul_ne_zero (pow_ne_zero _ (by norm_num));apply pow_ne_zero;apply mul_ne_zero det
  apply div_ne_zero (prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>level_matter_nz nz reg i j)
  apply mul_ne_zero _ (prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun j _=>level_vector_nz nz sep i j)
  apply prod_ne_zero_iff.mpr;intro i _;apply pow_ne_zero;exact mul_ne_zero (nz _) (nz _)

theorem level_handle_nonzero {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w):
    handleAt k (hol (shiftPoint (levelShift k) w))≠0:=by
  let v:=shiftPoint (levelShift k) w
  have hc:=shift_chamber S.1 (levelShift k)
  apply handle_nonzero_of_regular (fun _=>Complex.exp_ne_zero _) (hol_scattering hc)
    _ (level_hol_det hk hc (level_solution hk S))
  change separated (hol (shiftPoint (levelShift k) w))
  rw [shifted_hol]
  exact separated_rotate (level_hol_sep hk S) (Complex.exp_ne_zero _)

theorem rotate_handle_nonzero {N k:ℕ}{z:Point N}(nz:∀u,z u≠0)(reg:noScatteringZero z)
    (sep:separated z)(det:(ordinaryAt k z).det≠0){ζ:ℂ}(zn:ζ≠0)(pow:ζ^k=1)
    (sol:z∈solutionSet N k):handleAt k (centerRotate ζ z)≠0:=by
  have rat(i j:Fin N):centerRotate ζ z (high j)/centerRotate ζ z (low i)=z (high j)/z (low i):=by
    unfold centerRotate;exact mul_div_mul_left _ _ zn
  refine handle_nonzero_of_regular (z:=centerRotate ζ z) (fun u=>mul_ne_zero zn (nz u)) ?_ (separated_rotate sep zn) ?_
  · intro i j;change 1-I*(centerRotate ζ z (high j)/centerRotate ζ z (low i))≠0 ∧ 1+I*(centerRotate ζ z (high j)/centerRotate ζ z (low i))≠0;rw [rat];exact reg i j
  · have eq:ordinaryAt k (centerRotate ζ z)=ordinaryAt k z:=by
      have m:multiplicative k (centerRotate ζ z)=multiplicative k z:=funext fun u=>
        ((rotate_solution sol zn pow) u).trans (sol u).symm
      have g:G (centerRotate ζ z)=G z:=by funext i j;unfold G;rw [rat]
      simp only [ordinaryAt,m,g]
    rw [eq];exact det

theorem level_active_orbits (N k:ℕ)(hN:0<N)(hk:0<k):
    ∃ z:rootsOfUnity k ℂ→Point N,(∀a,z a∈solutionSet N k ∧ handleAt k (z a)≠0) ∧
      ∀a b,∀g q:Weyl N,act g (z a)=act q (z b)→a=b:=by
  obtain ⟨w,S⟩:=every_stage N (levelTime k hk)
  let v:=hol (shiftPoint (levelShift k) w)
  have sc:=shift_chamber S.1 (levelShift k)
  have sol:=level_solution hk S
  have sep:separated v:=by dsimp [v];rw [shifted_hol];exact separated_rotate (level_hol_sep hk S) (Complex.exp_ne_zero _)
  refine ⟨fun ζ=>centerRotate (ζ.val:ℂ) v,?_,?_⟩
  · intro a
    have pow:(a.val:ℂ)^k=1:=congrArg (fun u:ℂˣ=>(u:ℂ)) a.property
    exact ⟨rotate_solution sol (Units.ne_zero a.val) pow,
      rotate_handle_nonzero (fun _=>Complex.exp_ne_zero _) (hol_scattering sc) sep (level_hol_det hk sc sol)
        (Units.ne_zero a.val) pow sol⟩
  · intro a b g q eq
    apply Subtype.ext;apply Units.ext
    exact distinct_rotations (level_shift_sum_nonzero hN S) eq

#print axioms level_handle_nonzero
#print axioms level_active_orbits
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
