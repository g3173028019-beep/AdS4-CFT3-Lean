import AdS4CFT3.TwistedFlavorDoubleCoverOddEnvelope
import AdS4CFT3.TwistedFlavorDoubleCoverPoleSeparation
/-! # Subextensive envelope times the ACTUAL reduced diagonal self poles
Combines the sheet-selective shear, distinct-site bound and the physical
pole separation. There is one self-pole factor per color, not two.
The envelope never assumes nonvanishing of the odd determinant. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Matrix Finset Abelian Physical
open scoped Matrix
theorem sheared_rows {m:ℕ}(K:ℂ)(p n:Fin m→Fin m→ℂ){B:ℝ}(bp:0≤B)
    (off:∀i j,i≠j→‖p i j‖≤B ∧ ‖n i j‖≤B)(site:∀i,‖p i i‖≤B ∨ ‖n i i‖≤B):
    let T:=sheared (signPick n B) (oddEntries K p n)
    ∀i:Fin m,∀u:Cartan m,
      ‖T (low i) u‖≤headroom m K B*(1+‖p i i+n i i‖) ∧ ‖T (high i) u‖≤headroom m K B:=by
  intro T i u
  let R:=∑j∈univ.erase i,(p i j+n i j)
  let C:=∑j∈univ.erase i,(p j i+n j i)
  have r:‖R‖≤2*(m:ℝ)*B:=rest_bound _ i bp (fun j e=>(norm_add_le _ _).trans (by linarith only [(off i j e).1,(off i j e).2]))
  have c:‖C‖≤2*(m:ℝ)*B:=rest_bound _ i bp (fun j e=>(norm_add_le _ _).trans (by linarith only [(off j i e.symm).1,(off j i e.symm).2]))
  have rs:(∑j,(p i j+n i j))=p i i+n i i+R:=by simpa only [R,add_comm R] using (sum_erase_add univ (fun j=>p i j+n i j) (mem_univ i)).symm
  have cs:(∑j,(p j i+n j i))=p i i+n i i+C:=by simpa only [C,add_comm C] using (sum_erase_add univ (fun j=>p j i+n j i) (mem_univ i)).symm
  have h:=site_shear_bounds (K:=K) bp (show 0≤2*(m:ℝ)*B by positivity) (site i) r c
  let A:=headroom m K B
  let w:=‖p i i+n i i‖
  have A1:1≤A:=by dsimp [A,headroom];linarith only [norm_nonneg K,show 0≤2*((m:ℝ)+2)*B by positivity]
  have Aw: A+w≤A*(1+w):=by nlinarith only [mul_nonneg (sub_nonneg.mpr A1) (norm_nonneg (p i i+n i i))]
  have s1:‖signPick n B i‖=1:=by unfold signPick;split_ifs <;>norm_num
  have O(a b:Fin m)(e:a≠b):‖p a b-n a b‖≤2*B:=(norm_sub_le _ _).trans (by linarith only [(off a b e).1,(off a b e).2])
  have big:‖K‖+2*B+2*(m:ℝ)*B≤A:=by dsimp [A,headroom];nlinarith only [bp]
  have H0:0≤A:=zero_le_one.trans A1
  have B0:2*B≤A:=by nlinarith only [big,norm_nonneg K,show 0≤2*(m:ℝ)*B by positivity]
  have wa:A≤A+w:=le_add_of_nonneg_right (norm_nonneg _)
  cases u with
  | inl j=>
    by_cases ij:i=j
    · subst j
      change ‖(if i=i then K-_ else 0)-0‖≤A*(1+w) ∧ ‖((-p i i)-(-n i i))-(signPick n B i)*((if i=i then K-_ else 0)-0)‖≤A
      simp only [if_pos rfl,sub_zero,rs,show -p i i-(-n i i)= -(p i i-n i i) by ring]
      exact ⟨(h.1.trans (by dsimp [w];linarith only [big,bp])).trans Aw,h.2.2.1.trans big⟩
    · change ‖(if i=j then K-_ else 0)-0‖≤A*(1+w) ∧ ‖((-p j i)-(-n j i))-(signPick n B i)*((if i=j then K-_ else 0)-0)‖≤A
      simp only [if_neg ij,sub_zero,mul_zero,norm_zero,show -p j i-(-n j i)= -(p j i-n j i) by ring,norm_neg]
      exact ⟨H0.trans (wa.trans Aw),(O j i (Ne.symm ij)).trans B0⟩
  | inr j=>
    by_cases ij:i=j
    · subst j
      change ‖p i i-n i i‖≤A*(1+w) ∧ ‖((if i=i then K+_ else 0)-0)-(signPick n B i)*(p i i-n i i)‖≤A
      simp only [if_pos rfl,sub_zero,cs]
      exact ⟨(h.2.1.trans (by dsimp [w];linarith only [B0])).trans Aw,h.2.2.2.trans big⟩
    · change ‖p i j-n i j‖≤A*(1+w) ∧ ‖((if i=j then K+_ else 0)-0)-(signPick n B i)*(p i j-n i j)‖≤A
      simp only [if_neg ij,sub_zero,zero_sub,norm_neg,norm_mul,s1,one_mul]
      exact ⟨(O i j ij).trans (B0.trans (wa.trans Aw)),(O i j ij).trans B0⟩

theorem odd_product_bound {m:ℕ}(K:ℂ)(p n:Fin m→Fin m→ℂ){B:ℝ}(bp:0≤B)
    (off:∀i j,i≠j→‖p i j‖≤B ∧ ‖n i j‖≤B)(site:∀i,‖p i i‖≤B ∨ ‖n i i‖≤B):
    ‖(oddEntries K p n).det‖≤((2*m).factorial:ℝ)*(headroom m K B)^(2*m)*∏i,(1+‖p i i+n i i‖):=by
  let A:=headroom m K B
  let W:Cartan m→ℝ:=Sum.elim (fun i=>A*(1+‖p i i+n i i‖)) (fun _=>A)
  have Ap:0≤A:=by unfold A headroom;positivity
  have Wp(i:Cartan m):0≤W i:=by cases i <;>simp [W] <;>positivity
  have b:=sheared_rows K p n bp off site
  have d:=weighted_rows (sheared (signPick n B) (oddEntries K p n)) W Wp (by
    intro u v;cases u with
    | inl i=>exact (b i v).1
    | inr i=>exact (b i v).2)
  rw [shear_preserves_det] at d
  have prod:(∏u,W u)=A^(2*m)*∏i,(1+‖p i i+n i i‖):=by
    simp only [W,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,show 2*m=m+m by omega,pow_add];ring
  simpa only [prod,Cartan,Fintype.card_sum,Fintype.card_fin,show m+m=2*m by omega,mul_assoc,A] using d

/-- Only the *reduced* off-site physical score needs bounding. The fixed
chemical constant B₀ is explicitly 4(1+1/δ), with 2δ the minimum
distance between an original pole and the opposite of another. -/
theorem physical_odd_envelope {m:ℕ}(k:ℕ){Y:Four}{z:Point m}(h:PhysicalPhase Y)
    {δ L:ℝ}(dp:0<δ)(clear:PoleClear Y δ)(lp:0≤L)
    (R:regularFour (squareY Y) (squarePoint z))
    (off:∀i j,i≠j→‖pairScore (squareY Y) (squarePoint z) i j‖≤L):
    let B:=2*L+4*(1+δ⁻¹)
    ‖(oddJac k Y z).det‖≤((2*m).factorial:ℝ)*(headroom m (2*k) B)^(2*m)*
      ∏i,(1+2*‖pairScore (squareY Y) (squarePoint z) i i‖):=by
  intro B
  have bp:0≤B:=by dsimp [B];positivity
  have cap(i j:Fin m)(ij:i≠j):‖plusScore Y z i j‖≤B ∧ ‖minusScore Y z i j‖≤B:=by
    have r:=R i j; change reg _ (z (high j)^2/z (low i)^2) at r
    rw [←div_pow] at r
    obtain ⟨a,b⟩:=both_from_reduced h dp clear r
    have e:=off i j ij; change ‖score _ (z (high j)^2/z (low i)^2)‖≤L at e
    rw [←div_pow] at e;unfold plusScore minusScore;dsimp [B];constructor <;>linarith only [a,b,e]
  have localcap(i:Fin m):‖plusScore Y z i i‖≤B ∨ ‖minusScore Y z i i‖≤B:=by
    rcases dichotomy_uniform h dp clear (z (high i)/z (low i)) with s|s
    · left;dsimp [B,plusScore];linarith only [s,lp]
    · right;dsimp [B,minusScore];linarith only [s,lp]
  have b:=odd_product_bound (2*(k:ℂ)) _ _ bp cap localcap
  simpa only [oddJac,oddEntries,reduced_pair_score R,norm_mul,Complex.norm_ofNat] using b

#print axioms physical_odd_envelope
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

