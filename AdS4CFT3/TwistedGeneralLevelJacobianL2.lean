import AdS4CFT3.TwistedGeneralLevelJacobianBounds
import AdS4CFT3.TwistedJacobianL2
/-! General-level rank-filtered determinant bounds. Only individual wall
costs enter, not the least clearance in the whole rank. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Real Finset Set Module
open scoped Matrix
def levelActualJ {N:ℕ}(K:ℕ)(w:Point N):EuclideanSpace ℂ (Cartan N)→ₗ[ℂ] EuclideanSpace ℂ (Cartan N) :=
  (jMatrix K (G (hol w))).toEuclideanLin

theorem level_actualJ_apply {N:ℕ}(K:ℕ)(w:Point N)(v:EuclideanSpace ℂ (Cartan N))(u:Cartan N):
    levelActualJ K w v u=(jMatrix K (G (hol w))).mulVec v.ofLp u:=rfl

private theorem sup_le_l2 {N:ℕ}(v:EuclideanSpace ℂ (Cartan N)):‖v.ofLp‖≤‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 (fun u=>PiLp.norm_apply_le v u)

theorem level_l2_energy_cap {N:ℕ}(K:ℕ)(w:Point N)(v:EuclideanSpace ℂ (Cartan N)):
    energy (G (hol w)) v.ofLp≤2*N*‖v‖*‖levelActualJ K w v‖ := by
  have h := energy_cap K (G (hol w)) v.ofLp
  change energy (G (hol w)) v.ofLp≤2*N*‖v.ofLp‖*‖(levelActualJ K w v).ofLp‖ at h
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (sup_le_l2 v) (by positivity))
    (sup_le_l2 (levelActualJ K w v)) (norm_nonneg _) (by positivity))

theorem level_actual_energy_nonneg {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(v:Point N):
    0≤energy (G (hol w)) v := by
  unfold energy dissEdge
  exact sum_nonneg fun i _=>sum_nonneg fun j _=>mul_nonneg (level_actual_scatter_dissipation S i j).le (sq_nonneg _)

private theorem square_bound {a b d : ℝ} (ha:0≤a)(hb:0≤b)(hd:0≤d)
    (h:a≤b+d):a^2≤2*b^2+2*d^2 := by
  have e:=sq_le_sq₀ ha (add_nonneg hb hd) |>.2 h
  nlinarith [sq_nonneg (b-d)]

theorem level_support_coercivity {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)
    (e:ℝ)(he:0<e)(v:EuclideanSpace ℂ (Cartan N))
    (hv:∀u, v u≠0 → e≤rowMargin w u):
    ‖v‖^2≤2*‖levelActualJ K w v‖^2+(8*Real.pi*(N:ℝ)^4/e)*‖v‖*‖levelActualJ K w v‖ := by
  let Z:=energy (G (hol w)) v.ofLp
  have z0:0≤Z:=level_actual_energy_nonneg kp S _
  have cap(u:Cartan N):‖v u‖^2≤2*‖levelActualJ K w v u‖^2+
      2*(N:ℝ)^2*(Real.pi/e)*Z := by
    by_cases h:v u=0
    · rw [h,norm_zero,zero_pow (by decide)];positivity
    · have p:=level_rowMargin_pos S u
      have q:Real.pi/rowMargin w u≤Real.pi/e :=
        div_le_div_of_nonneg_left Real.pi_pos.le he (hv u h)
      have hs:Real.sqrt ((Real.pi/rowMargin w u)*Z)≤Real.sqrt ((Real.pi/e)*Z) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right q z0)
      have hw:=level_actual_row_work kp S v.ofLp u
      rw [← level_actualJ_apply K] at hw
      have hb:‖v u‖≤‖levelActualJ K w v u‖+(N:ℝ)*Real.sqrt ((Real.pi/e)*Z):=
        hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
      have hb2:=square_bound (norm_nonneg _) (norm_nonneg _) (show 0≤(N:ℝ)*Real.sqrt ((Real.pi/e)*Z) by positivity) hb
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (div_nonneg Real.pi_pos.le he.le) z0)] at hb2
      linarith
  have hs := sum_le_sum (s:=univ) (fun u _=>cap u)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [← EuclideanSpace.norm_sq_eq,← EuclideanSpace.norm_sq_eq] at hs
  have hb := level_l2_energy_cap K w v
  have hcoef:0≤(2*(N:ℝ)^2*(Real.pi/e))*(N+N):=by positivity
  have hb' := mul_le_mul_of_nonneg_left hb hcoef
  change Z≤_ at hb
  calc
    ‖v‖^2≤2*‖levelActualJ K w v‖^2+(N+N:ℕ)*(2*(N:ℝ)^2*(Real.pi/e)*Z):=by convert hs using 1 <;> ring
    _ = 2*‖levelActualJ K w v‖^2+((2*(N:ℝ)^2*(Real.pi/e))*(N+N))*Z:=by push_cast;ring
    _ ≤ 2*‖levelActualJ K w v‖^2+((2*(N:ℝ)^2*(Real.pi/e))*(N+N))*(2*N*‖v‖*‖levelActualJ K w v‖):=by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hcoef)
    _ = _:=by ring


theorem level_actualJ_det {N:ℕ}(K:ℕ)(w:Point N) :
    (levelActualJ K w).det=(jMatrix K (G (hol w))).det := by
  unfold levelActualJ
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem level_determinant_physical_lower {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):
    (∏ u:Cartan N, 1/(2+rowCost w u))≤‖(jMatrix K (G (hol w))).det‖ := by
  let n:=finrank ℂ (EuclideanSpace ℂ (Cartan N))
  let e0:Fin n ≃ Cartan N := Fintype.equivOfCardEq (by simp [n,finrank_euclideanSpace])
  let sorted:=Tuple.sortDesc (rowMargin w ∘ e0)
  let e:Fin n ≃ Cartan N := sorted.trans e0
  have ord:Antitone (rowMargin w ∘ e):=Tuple.antitone_sortDesc (rowMargin w ∘ e0)
  let b:OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Cartan N)):=
    (EuclideanSpace.basisFun (Cartan N) ℂ).reindex e.symm
  let A:ℕ→ℝ:=fun k=>if h:k<n then rowCost w (e ⟨k,h⟩) else 0
  have hA(k:ℕ)(hk:k<n):0≤A k:=by
    dsimp [A];rw [dif_pos hk];unfold rowCost
    exact div_nonneg (by positivity) (level_rowMargin_pos S _).le
  have hrow(k:ℕ)(hk:k<n)(v:EuclideanSpace ℂ (Cartan N))
      (hz:∀ i : Fin n, k < i.val → b.repr v i=0):
      ‖v‖^2≤2*‖levelActualJ K w v‖^2+A k*‖v‖*‖levelActualJ K w v‖ := by
    let u:=e ⟨k,hk⟩
    have he:=level_rowMargin_pos S u
    have hv:∀i, v i ≠ 0 → rowMargin w u≤rowMargin w i:=by
      intro i hi
      let j:=e.symm i
      have le:j.val≤k:=by
        by_contra! hj
        have H:=hz j hj
        change ((EuclideanSpace.basisFun (Cartan N) ℂ).reindex e.symm).repr v j = 0 at H
        simp [OrthonormalBasis.repr_reindex,EuclideanSpace.basisFun_repr,j] at H
        exact hi H
      have H:=ord (show j≤(⟨k,hk⟩:Fin n) from le)
      simpa [u,j,Function.comp_apply] using H
    simpa [A,hk,rowCost,u] using level_support_coercivity kp S _ he v hv
  have h := AdS4CFT3.TwistedJacobianSingular.ordered_row_filter (levelActualJ K w) b A hA hrow
  rw [level_actualJ_det K,Finset.prod_range] at h
  have hp:(∏ k:Fin n, 1/(2+A k))=(∏ u:Cartan N, 1/(2+rowCost w u)):=by
    apply Fintype.prod_equiv e
    intro k
    simp [A,k.isLt]
  rwa [hp] at h


def levelRowEnvelope {N:ℕ}(K:ℕ)(w:Point N)(u:Cartan N):ℝ:=(K:ℝ)+2+rowCost w u

theorem level_rowEnvelope_pos {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(u:Cartan N):0<levelRowEnvelope K w u := by
  unfold levelRowEnvelope rowCost
  exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by positivity) (level_rowMargin_pos S u).le)

theorem level_entry_physical_bound {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(u v:Cartan N):
    ‖jMatrix K (G (hol w)) u v‖≤levelRowEnvelope K w u := by
  let g:=G (hol w)
  have hN:1≤(N:ℝ):=by
    have h:0<N:=by cases u with | inl i=>have q:=i.isLt; omega | inr j=>have q:=j.isLt; omega
    exact_mod_cast h
  have hc : (N:ℝ)≤8*(N:ℝ)^4 := by
    have h:=le_mul_of_one_le_right (show 0≤(N:ℝ) by positivity) (one_le_pow₀ hN (n:=3))
    nlinarith [pow_nonneg (show 0≤(N:ℝ) by positivity) 4]
  have cap(u:Cartan N):(K:ℝ)+(N:ℝ)*(Real.pi/rowMargin w u)≤levelRowEnvelope K w u := by
    have p:=level_rowMargin_pos S u
    unfold levelRowEnvelope rowCost
    rw [show 8*Real.pi*(N:ℝ)^4/rowMargin w u=8*(N:ℝ)^4*(Real.pi/rowMargin w u) by ring]
    have h:=mul_le_mul_of_nonneg_right hc (div_nonneg Real.pi_pos.le p.le)
    linarith
  have off(u:Cartan N):Real.pi/rowMargin w u≤levelRowEnvelope K w u:=
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) K)).trans
      ((add_le_add le_rfl (le_mul_of_one_le_left (div_nonneg Real.pi_pos.le (level_rowMargin_pos S u).le) hN)).trans (cap u))
  have A (f:Fin N→ℂ)(X:ℝ)(F:∀j,‖f j‖≤X):‖∑j,f j‖≤N*X:=by
    calc
      _≤∑j,‖f j‖:=norm_sum_le _ _
      _≤∑_j:Fin N,X:=sum_le_sum fun j _=>F j
      _=_:=by simp
  cases u with
  | inl i=>cases v with
    | inl j=>
      by_cases h:i=j
      · change ‖ite (i=j) _ _‖≤_
        rw [if_pos h]
        exact ((norm_sub_le _ _).trans (add_le_add (Complex.norm_natCast K).le
          (A _ _ (fun j=>(level_actual_scatter_rows S i j).1)))).trans (cap (Sum.inl i))
      · simp [jMatrix,h]; exact (level_rowEnvelope_pos kp S _).le
    | inr j=>exact (level_actual_scatter_rows S i j).1.trans (off (Sum.inl i))
  | inr j=>cases v with
    | inl i=>
      change ‖-g i j‖≤_
      rw [norm_neg]
      exact (level_actual_scatter_rows S i j).2.trans (off (Sum.inr j))
    | inr l=>
      by_cases h:j=l
      · change ‖ite (j=l) _ _‖≤_
        rw [if_pos h]
        exact ((norm_add_le _ _).trans (add_le_add (Complex.norm_natCast K).le
          (A _ _ (fun i=>(level_actual_scatter_rows S i j).2)))).trans (cap (Sum.inr j))
      · simp [jMatrix,h]; exact (level_rowEnvelope_pos kp S _).le

theorem level_determinant_physical_upper {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):
    ‖(jMatrix K (G (hol w))).det‖≤((2*N:ℕ).factorial:ℝ)*(∏u:Cartan N,levelRowEnvelope K w u) := by
  classical
  let J:=jMatrix K (G (hol w))
  have per (σ:Equiv.Perm (Cartan N)):‖Equiv.Perm.sign σ • (∏i,J (σ i) i)‖≤∏u,levelRowEnvelope K w u:=by
    have eq:‖Equiv.Perm.sign σ • (∏i,J (σ i) i)‖=‖∏i,J (σ i) i‖:=by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>simp [h,Units.smul_def]
    rw [eq,norm_prod]
    calc
      _≤∏i,levelRowEnvelope K w (σ i):=prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>level_entry_physical_bound kp S (σ i) i)
      _=_:=Fintype.prod_equiv σ _ _ (fun _=>rfl)
  change ‖J.det‖≤_
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑_σ:Equiv.Perm (Cartan N),∏u:Cartan N,levelRowEnvelope K w u:=sum_le_sum fun σ _=>per σ
    _=_:=by simp [Fintype.card_perm,Cartan,two_mul]


#print axioms level_determinant_physical_lower
#print axioms level_determinant_physical_upper
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
