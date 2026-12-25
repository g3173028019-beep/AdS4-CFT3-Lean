import AdS4CFT3.SpinorFischerSplit
import AdS4CFT3.SphereKillingCurrent
/-! Actual deck covariance of the S⁷ spinor-KK decomposition. The
ambient Dirac derivative is transported using the verified spin lift,
its genuine real-curve derivative and the orthogonality of the Hopf
rotation. This descends the two eigensections to the lens spin bundle. -/
noncomputable section
namespace AdS4CFT3.SevenDiracOrbifold
open ABJM HopfClifford HopfSpinCover SphereSpinConnection RoundSevenDirac SevenSpinorLadder SevenSpinPolynomials SpinorFischerSplit
open SphereKillingCurrent

def turn (g:Circle):Vec→ₗ[ℝ]Vec where
  toFun:=rotate g
  map_add' x y:=by funext ⟨j,b⟩;cases b <;> simp [rotate] <;> ring
  map_smul' t x:=by funext ⟨j,b⟩;cases b <;> simp [rotate] <;> ring

theorem transpose (g:Circle) (a i:Axis):rotate g (axis a) i=rotate g⁻¹ (axis i) a:=by
  calc
    _=dot (rotate g (axis a)) (axis i):=((da i _).2).symm
    _=dot (rotate g (axis a)) (rotate g (rotate g⁻¹ (axis i))):=congrArg _ (rotate_inv g _).symm
    _=dot (axis a) (rotate g⁻¹ (axis i)):=rotate_metric _ _ _
    _=_:=(da a _).1

theorem matrix_orthogonal (g:Circle) (i j:Axis):
    (∑ a:Axis,(rotate g (axis a) i:ℂ)*rotate g (axis a) j)=if i=j then 1 else 0:=by
  simp_rw [transpose g]
  have h:=rotate_metric g⁻¹ (axis i) (axis j);rw [(da i _).1] at h
  change (∑a:Axis,rotate g⁻¹ (axis i) a*rotate g⁻¹ (axis j) a)=if i=j then 1 else 0 at h
  by_cases e:i=j
  · subst j;rw [if_pos rfl] at h ⊢;exact_mod_cast h
  · rw [if_neg e] at h ⊢;exact_mod_cast h

theorem reconstruct (g:Circle) (J:Jet) (i:Axis): (∑a:Axis,(rotate g (axis a) i:ℂ) • euler (rotate g (axis a)) J)=J i:=by
  simp only [euler,Finset.smul_sum,smul_smul];rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,matrix_orthogonal g]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h;simp [Ne.symm h]
  · simp

theorem invariant_trace (g:Circle) (J:Jet):
    (∑a:Axis,slash (rotate g (axis a)) (euler (rotate g (axis a)) J))=ambient J:=by
  simp_rw [slash_u];rw [Finset.sum_comm];unfold ambient;apply Finset.sum_congr rfl;intro i _
  simpa only [map_sum,map_smul] using congrArg (gamma i) (reconstruct g J i)

def Deck (k:ℕ) (t:ℤ) (F:Field):Prop:=∀ g:residual k,∀ n:Vec,
    value (rotate g.val n) F=twisted t g.val (value n F)

theorem derivative_rotate {k:ℕ} {t:ℤ} {F:Field} (h:Deck k t F) (g:residual k) (n:Vec) (a:Axis):
    euler (rotate g.val (axis a)) (jet F (rotate g.val n))=twisted t g.val (jet F n a):=by
  let path:ℝ→Vec:=fun r=>n+r • axis a
  have p0:path 0=n:=by simp [path]
  have dh:HasDerivAt path (axis a) 0:=by
    simpa only [path,id_eq,one_smul,zero_add] using (hasDerivAt_const (0:ℝ) n).fun_add ((hasDerivAt_id (0:ℝ)).smul_const (axis a))
  let U:Vec→L[ℝ]Vec:=(turn g.val).toContinuousLinearMap
  have hh:HasDerivAt (fun r=>rotate g.val (path r)) (rotate g.val (axis a)) 0:=U.hasFDerivAt.comp_hasDerivAt _ dh
  have d1:=represents F (rotate g.val n) _ _ 0 (congrArg _ p0) hh
  let V:Spinor→L[ℝ]Spinor:=((twisted t g.val).restrictScalars ℝ).toContinuousLinearMap
  have old:=represents F n path (axis a) 0 p0 dh
  have d2:HasDerivAt (fun r=>twisted t g.val (value (path r) F)) (twisted t g.val (euler (axis a) (jet F n))) 0:=
    V.hasFDerivAt.comp_hasDerivAt _ old
  simp_rw [h g] at d1
  have he:euler (axis a) (jet F n)=jet F n a:=by
    rw [euler,Finset.sum_eq_single a]
    · simp [axis]
    · intro j _ hj;simp [axis,hj]
    · simp
  rw [he] at d2;exact d1.unique d2

theorem deck_dirac {k:ℕ} {t:ℤ} {F:Field} (h:Deck k t F):Deck k t (dirac F):=by
  intro g n;rw [value_dirac,←invariant_trace g.val]
  simp_rw [derivative_rotate h g,←twist_covariance,slash_axis]
  rw [←map_sum,value_dirac];rfl
theorem deck_slash {k:ℕ} {t:ℤ} {F:Field} (h:Deck k t F):Deck k t (slashX F):=by
  intro g n;rw [value_X,value_X,h g,twist_covariance]
theorem deck_sub {k:ℕ} {t:ℤ} {F G:Field} (h:Deck k t F) (v:Deck k t G):Deck k t (F-G):=by
  intro g n;rw [value_sub,value_sub,h g,v g,map_sub]
theorem deck_smul {k:ℕ} {t:ℤ} {F:Field} (h:Deck k t F) (z:ℂ):Deck k t (z • F):=by
  intro g n;rw [value_smul,value_smul,h g,map_smul]

end AdS4CFT3.SevenDiracOrbifold
#print axioms AdS4CFT3.SevenDiracOrbifold.deck_dirac

