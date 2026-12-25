import AdS4CFT3.TwistedFlavorDoubleCoverParity
/-! # Removing at most one large self score per reduced color
The two coincident-site channels cannot be treated as unrelated
large entries. A determinant-one shear, chosen separately at every
color, confines the larger of the two possible poles to a single
row. This is an upper estimate only; no odd spectral gap follows. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Matrix Finset Abelian Physical
open scoped Matrix
def sheared {m:ℕ}(s:Fin m→ℂ)(A:Matrix (Cartan m) (Cartan m) ℂ):Matrix (Cartan m) (Cartan m) ℂ:=
  fun u v=>match u with
    | .inl i=>A (low i) v
    | .inr i=>A (high i) v-s i*A (low i) v

theorem shear_preserves_det {m:ℕ}(s:Fin m→ℂ)(A:Matrix (Cartan m) (Cartan m) ℂ):
    (sheared s A).det=A.det:=by
  let T:Matrix (Cartan m) (Cartan m) ℂ:=fromBlocks 1 0 (-diagonal s) 1
  have d:T.det=1:=by simp only [T,det_fromBlocks_zero₁₂,det_one,one_mul]
  have E:sheared s A=T*A:=by
    ext u v;cases u <;>simp [sheared,T,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,
      Matrix.diagonal_apply,ite_mul,Matrix.neg_apply,low,high,sub_eq_add_neg,add_comm]
  rw [E,det_mul,d,one_mul]

theorem weighted_rows {ι:Type*}[Fintype ι][DecidableEq ι](A:Matrix ι ι ℂ)
    (W:ι→ℝ)(hp:∀i,0≤W i)(bound:∀i j,‖A i j‖≤W i):
    ‖A.det‖≤((Fintype.card ι).factorial:ℝ)*∏i,W i:=by
  classical
  have each (p:Equiv.Perm ι):‖Equiv.Perm.sign p • (∏i,A (p i) i)‖≤∏i,W i:=by
    have unit:‖Equiv.Perm.sign p • (∏i,A (p i) i)‖=‖∏i,A (p i) i‖:=by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;>simp [h,Units.smul_def]
    rw [unit,norm_prod,←Equiv.prod_comp p W]
    exact prod_le_prod₀ (fun i _=>norm_nonneg _) (fun i _=>bound _ _)
  rw [det_apply];apply (norm_sum_le _ _).trans
  have h:=sum_le_sum (s:=univ) (fun (p:Equiv.Perm ι) _=>each p)
  simpa [Fintype.card_perm,nsmul_eq_mul] using h

def oddEntries {m:ℕ}(K:ℂ)(p n:Fin m→Fin m→ℂ):Matrix (Cartan m) (Cartan m) ℂ:=
  sameSheet K p n-otherSheet n

def headroom (m:ℕ)(K:ℂ)(B:ℝ):ℝ:=1+‖K‖+2*((m:ℝ)+2)*B
def signPick {m:ℕ}(n:Fin m→Fin m→ℂ)(B:ℝ)(i:Fin m):ℂ:=
  if ‖n i i‖≤B then 1 else -1

theorem rest_bound {m:ℕ}(f:Fin m→ℂ)(i:Fin m){B:ℝ}(bp:0≤B)
    (off:∀j,i≠j→‖f j‖≤2*B):
    ‖∑j∈univ.erase i,f j‖≤2*(m:ℝ)*B:=by
  apply (norm_sum_le _ _).trans
  have h:=sum_le_sum (s:=univ.erase i) (fun j mj=>off j (mem_erase.mp mj).1.symm)
  have n:(univ.erase i).card≤m:=by simpa using card_le_univ (univ.erase i)
  calc _≤∑_j∈univ.erase i,2*B:=h
       _=((univ.erase i).card:ℝ)*(2*B):=by simp [nsmul_eq_mul]
       _≤(m:ℝ)*(2*B):=by gcongr
       _=_:=by ring

private theorem small_complement {a b:ℂ}{B:ℝ}(h:‖a‖≤B ∨ ‖b‖≤B):
    ‖a-b‖≤‖a+b‖+2*B:=by
  rcases h with h|h
  · have e:a-b=2*a-(a+b):=by ring
    rw [e];apply (norm_sub_le _ _).trans;rw [norm_mul];norm_num;linarith
  · have e:a-b=(a+b)-2*b:=by ring
    rw [e];apply (norm_sub_le _ _).trans;rw [norm_mul];norm_num;linarith

/-- The four entries involving the distinguished color, after removing
the off-site row and column sums R,C. Two are uniformly bounded even
if one physical sheet score is exponentially large. -/
theorem site_shear_bounds {K p n R C:ℂ}{B L:ℝ}(bp:0≤B)(lp:0≤L)(small:‖p‖≤B ∨ ‖n‖≤B)
    (row:‖R‖≤L)(col:‖C‖≤L):
    let s:ℂ:=if ‖n‖≤B then 1 else -1
    ‖K-(p+n+R)‖≤‖K‖+L+‖p+n‖ ∧ ‖p-n‖≤‖p+n‖+2*B ∧
    ‖-(p-n)-s*(K-(p+n+R))‖≤‖K‖+2*B+L ∧
    ‖K+(p+n+C)-s*(p-n)‖≤‖K‖+2*B+L:=by
  intro s
  refine ⟨?_,small_complement small,?_⟩
  · have e:‖K-(p+n+R)‖≤‖K‖+(‖p+n‖+‖R‖):=(norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    linarith only [e,row]
  have bound (x y v:ℂ)(hx:‖x‖≤‖K‖)(hy:‖y‖≤B)(hv:‖v‖≤L):
      ‖x+2*y+v‖≤‖K‖+2*B+L:=by
    apply (norm_add_le _ _).trans
    apply add_le_add _ hv
    apply (norm_add_le _ _).trans
    rw [norm_mul];norm_num;linarith only [hx,hy]
  by_cases h:‖n‖≤B
  · simp only [s,if_pos h,one_mul]
    rw [show -(p-n)-(K-(p+n+R))=(-K)+2*n+R by ring,
      show K+(p+n+C)-(p-n)=K+2*n+C by ring]
    exact ⟨bound _ _ _ (by simp) h row,bound _ _ _ le_rfl h col⟩
  · have pp:=small.resolve_right h
    simp only [s,if_neg h,neg_one_mul]
    rw [show -(p-n)-(-(K-(p+n+R)))=K+2*(-p)+(-R) by ring,
      show K+(p+n+C)-(-(p-n))=K+2*p+C by ring]
    exact ⟨bound _ _ _ le_rfl (by simpa using pp) (by simpa using row),bound _ _ _ le_rfl pp col⟩

#print axioms shear_preserves_det
#print axioms site_shear_bounds
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

