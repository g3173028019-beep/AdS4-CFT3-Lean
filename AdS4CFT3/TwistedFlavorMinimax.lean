import AdS4CFT3.TwistedFlavorPairPotential
import AdS4CFT3.TwistedVacuumMinimax
/-! # Genuine four-flavor Yang–Yang minimax, any rank and any positive level
Both variational inequalities follow from the finite Bethe equations. The
third flavor performs a physical shift in the Chern–Simons bilinear, not
an ad hoc deformation of the potential. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Finset Set Chamber Chamber.Homotopy Independent Baryonic
def pair {N:ℕ}(p:Region)(r a:Fin N→ℝ)(i j:Fin N):ℝ:=V p (orderedGap r i j) (a i+a j)
def energy {N:ℕ}(p:Region)(k:ℕ)(η:ℝ)(r a:Fin N→ℝ):ℝ:=(k:ℝ)*(∑i,r i*(a i-η/2))+(∑i,∑j,pair p r a i j)/2
def phaseBox {N:ℕ}(p:Region)(a:Fin N→ℝ):Prop:=∀i,a i∈Ioo (lower p/2) (upper p/2)
theorem boxPairs {N:ℕ}{p:Region}{a:Fin N→ℝ}(H:phaseBox p a)(i j:Fin N):Independent.allowed p (a i+a j):=⟨by linarith [(H i).1,(H j).1],by linarith [(H i).2,(H j).2]⟩
theorem force_gap {N:ℕ}(p:Region)(r:Fin N→ℝ)(i j:Fin N){a:ℝ}(h:Independent.allowed p a):radK p (orderedGap r i j) a=radK p (r i-r j) a:=by
  unfold orderedGap;split_ifs
  · rfl
  · rw [←neg_sub (r i) (r j),rad_even h]
theorem saddle_max {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:Baryonic.State p (levelTime k hk) η w){b:Fin N→ℝ}(hb:phaseBox p b):
    energy p k η (rpart w) b≤energy p k η (rpart w) (apart w):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>b i-a i
  let g:=fun i j=>radK p (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have rs(i):(∑j,g i j)=(k:ℝ)*r i:=by
    have E:=radialEq S i;change r i=(k:ℝ)⁻¹*(∑j,radK p (r i-r j) (a i+a j)) at E
    have kn:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    have Q:(∑j,g i j)=∑j,radK p (r i-r j) (a i+a j):=sum_congr rfl fun j _=>force_gap p r i j (Baryonic.halfOk S i j)
    rw [Q];field_simp [kn] at E;linarith
  have cmp(i j):pair p r b i j≤pair p r a i j-g i j*(d i+d j):=by
    have e:=angular_tangent (Baryonic.halfOk S i j) (boxPairs hb i j) (orderedGap r i j)
    have eq:b i+b j-(a i+a j)=d i+d j:=by dsimp [d];ring
    change V p _ _≤V p _ _-_ * _ at e ⊢;rw [←eq];exact e
  have h:=sum_le_sum (s:=Finset.univ) (fun i _=>sum_le_sum (s:=Finset.univ) (fun j _=>cmp i j))
  simp only [sum_sub_distrib] at h;rw [symmetric_double_sum sym] at h;simp_rw [rs,mul_assoc,←Finset.mul_sum] at h
  have lin:(∑i,r i*(b i-η/2))=(∑i,r i*(a i-η/2))+∑i,r i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change (k:ℝ)*(∑i,r i*(b i-η/2))+(∑i,∑j,pair p r b i j)/2≤(k:ℝ)*(∑i,r i*(a i-η/2))+(∑i,∑j,pair p r a i j)/2
  nlinarith [congrArg (fun x:ℝ=>(k:ℝ)*x) lin]
theorem signed_edge {N:ℕ}{p:Region}{η t:ℝ}{w:Point N}(S:Baryonic.State p t η w)(i j:Fin N):splitEdge p w i j= -splitEdge p w j i:=by
  unfold splitEdge signI;rw [add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),phase_odd (Baryonic.halfOk S i j)];ring
theorem switching {N:ℕ}{p:Region}{η t:ℝ}{w:Point N}(S:Baryonic.State p t η w)(x:Fin N→ℝ)(i j:Fin N):
    (phK p (orderedGap (rpart w) i j) (apart w i+apart w j)-Real.pi)*(orderedGap x i j-orderedGap (rpart w) i j)=
    splitEdge p w i j*((x i-rpart w i)-(x j-rpart w j)):=by
  rcases lt_trichotomy i j with h|h|h
  · simp only [orderedGap,h,ite_true,splitEdge,signI,h.asymm,ite_false];ring
  · subst j;simp [orderedGap]
  · simp only [orderedGap,h,ite_true,splitEdge,signI,h.asymm,ite_false]
    rw [←neg_sub (rpart w i) (rpart w j),phase_odd (Baryonic.halfOk S i j)];ring
theorem saddle_min {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)(x:Fin N→ℝ):
    energy p k η (rpart w) (apart w)≤energy p k η x (apart w):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>x i-r i
  have rs(i):(∑j,splitEdge p w i j)= -(k:ℝ)*(a i-η/2):=by
    have e:=angleEq S i
    change a i-η/2+(k:ℝ)⁻¹*((2*(i:ℝ)+1-N)*Real.pi+∑j,phK p (r i-r j) (a i+a j))=0 at e
    have kn:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    field_simp [kn] at e
    unfold splitEdge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];dsimp [a,r] at e ⊢;linarith
  have cmp(i j):pair p r a i j+splitEdge p w i j*(d i-d j)≤pair p x a i j:=by
    have e:=radial_tangent (Baryonic.halfOk S i j) (orderedGap r i j) (orderedGap x i j)
    change V p _ _+splitEdge p w i j*(d i-d j)≤_;rw [show splitEdge p w i j*(d i-d j)=_ from (switching S x i j).symm];exact e
  have h:=sum_le_sum (s:=Finset.univ) (fun i _=>sum_le_sum (s:=Finset.univ) (fun j _=>cmp i j))
  simp only [sum_add_distrib] at h;rw [antisymmetric_double_sum (signed_edge S)] at h
  simp_rw [rs,neg_mul,sum_neg_distrib,mul_assoc,←Finset.mul_sum] at h
  have lin:(∑i,x i*(a i-η/2))=(∑i,r i*(a i-η/2))+∑i,(a i-η/2)*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change (k:ℝ)*(∑i,r i*(a i-η/2))+(∑i,∑j,pair p r a i j)/2≤(k:ℝ)*(∑i,x i*(a i-η/2))+(∑i,∑j,pair p x a i j)/2
  nlinarith [congrArg (fun x:ℝ=>(k:ℝ)*x) lin]
#print axioms saddle_min
#print axioms saddle_max
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential

