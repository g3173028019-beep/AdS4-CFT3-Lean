import AdS4CFT3.D4FluxNonabelianHolonomyShell

/-! # Weyl covariance of both ordinary-index one-loop determinants

The two independent Weyl groups relabel opposite ends of each
bifundamental *independently*. Every vector root is relabelled
within its own node, including the roots of a zero-energy residual
block. Permuting the compact color angles as well as the two flux
vectors preserves the complete polynomial determinant at each
truncation, not merely its unrefined state count. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndexWeylRelabel
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxIndexHaarProjection (Holonomy character at_edge)
open D4FluxAbelianAllOrderFock (Local)
abbrev Weyl (n:ℕ):=Equiv.Perm (Fin n)
def node {n:ℕ} (p r:Weyl n) (b:Bool):Weyl n:=if b then r else p
def colors {n:ℕ} (p r:Weyl n):Equiv.Perm (Color n) where
  toFun c:=(c.1,node p r c.1 c.2)
  invFun c:=(c.1,(node p r c.1).symm c.2)
  left_inv c:=by cases c;simp
  right_inv c:=by cases c;simp
def roots {n:ℕ} (p r:Weyl n):Equiv.Perm (Root n) where
  toFun a:=⟨(a.val.1,node p r a.val.1 a.val.2.1,node p r a.val.1 a.val.2.2),(node p r a.val.1).injective.ne a.property⟩
  invFun a:=⟨(a.val.1,(node p r a.val.1).symm a.val.2.1,(node p r a.val.1).symm a.val.2.2),(node p r a.val.1).symm.injective.ne a.property⟩
  left_inv a:=by rcases a with ⟨⟨b,i,j⟩,h⟩;simp
  right_inv a:=by rcases a with ⟨⟨b,i,j⟩,h⟩;simp
def modes {n:ℕ} (d:ℕ) (p r:Weyl n):Equiv.Perm (Modes n d):=
  Equiv.sumCongr (Equiv.prodCongr p (Equiv.prodCongr r (Equiv.refl (Local d)))) (roots p r)
theorem bifund {n d:ℕ} (p r:Weyl n) (i j:Fin n) (a:Local d):
    modes d p r (.inl (i,j,a))=.inl (p i,r j,a):=rfl
theorem adj {n d:ℕ} (p r:Weyl n) (a:Root n):modes d p r (.inr a)=.inr (roots p r a):=rfl
theorem energy {n d:ℕ} (p r:Weyl n) (m t:Flux n) (a:Modes n d):
    cost (m ∘ p) (t ∘ r) a=cost m t (modes d p r a) := by
  rcases a with ⟨i,j,u⟩|⟨⟨b,i,j⟩,h⟩
  · rfl
  · cases b <;>rfl
theorem flavor {n d:ℕ} (p r:Weyl n) (l s:ℂ) (a:Modes n d):
    letter l s a=letter l s (modes d p r a) := by cases a <;>rfl
theorem cap {n d:ℕ} (p r:Weyl n) (a:Modes n d):maxOcc a=maxOcc (modes d p r a) := by cases a <;>rfl
theorem phase {n d:ℕ} (p r:Weyl n) (x:Holonomy (Color n)) (a:Modes n d):
    character (gauge a) (x ∘ colors p r)=character (gauge (modes d p r a)) x := by
  rcases a with ⟨i,j,u⟩|⟨⟨b,i,j⟩,h⟩
  · simp only [bifund,D4FluxNonabelianOrdinaryIndexShell.gauge,at_edge];rfl
  · simp only [adj,D4FluxNonabelianOrdinaryIndexShell.gauge,root,at_edge];rfl
theorem cs {n:ℕ} (k:ℕ) (p r:Weyl n) (m t:Flux n) (x:Holonomy (Color n)):
    character (singletPhase k (m ∘ p) (t ∘ r)) (x ∘ colors p r)=character (singletPhase k m t) x := by
  unfold character
  rw [←Equiv.prod_comp (colors p r) (fun c=>RankOneBF.ch (singletPhase k m t c) (x c))]
  apply Finset.prod_congr rfl;intro c _;rcases c with ⟨b,i⟩;cases b <;>rfl
def ordinaryFactor {n d:ℕ} (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)) (a:Modes n d):Polynomial ℂ:=
  ∑j∈Finset.range (maxOcc a+1),Polynomial.C ((letter l s a*character (gauge a) x)^j)*Polynomial.X^(j*cost m t a)
theorem factor {n d:ℕ} (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)) (a:Modes n d):
    (∑j,entry m t l s x a j)=ordinaryFactor m t l s x a:=by
  unfold entry ordinaryFactor;exact Fin.sum_univ_eq_sum_range (fun j=>Polynomial.C ((letter l s a*character (gauge a) x)^j)*Polynomial.X^(j*cost m t a)) _
theorem determinant {n:ℕ} (d:ℕ) (p r:Weyl n) (m t:Flux n) (l s:ℂ) (x:Holonomy (Color n)):
    loop d (m ∘ p) (t ∘ r) l s (x ∘ colors p r)=loop d m t l s x := by
  unfold loop;simp_rw [factor]
  rw [←Equiv.prod_comp (modes d p r) (fun a=>ordinaryFactor m t l s x a)]
  apply Finset.prod_congr rfl;intro a _;unfold ordinaryFactor
  rw [cap p r a,flavor p r l s a,energy p r m t a,phase p r x a]
end AdS4CFT3.D4FluxIndexWeylRelabel
#print axioms AdS4CFT3.D4FluxIndexWeylRelabel.determinant
