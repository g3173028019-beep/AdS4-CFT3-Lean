import AdS4CFT3.TwistedVacuumTangents
/-! # Finite unexpanded ABJM Bethe vacuum as an actual minimax point
Individual particle angles belong to (−π/4,π/4). The potential is convex
in the label-ordered radii and concave in the angles. The original exact
Bethe equations annul both first variations. The inequalities below hold
globally, not merely at quadratic order. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Set
def orderedGap {N:ℕ}(r:Fin N→ℝ)(i j:Fin N):ℝ:=if i<j then r i-r j else r j-r i
def vpair {N:ℕ}(r a:Fin N→ℝ)(i j:Fin N):ℝ:=potential (orderedGap r i j) (a i+a j)
def yangYang {N:ℕ}(r a:Fin N→ℝ):ℝ:=(∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2
def allowed {N:ℕ}(a:Fin N→ℝ):Prop:=∀i,a i∈Ioo (-(Real.pi/4)) (Real.pi/4)
theorem allowed_pair {N:ℕ}{a:Fin N→ℝ}(h:allowed a)(i j:Fin N):angle (a i+a j):=by
  constructor <;>linarith [(h i).1,(h i).2,(h j).1,(h j).2]
theorem gap_symm {N:ℕ}(r:Fin N→ℝ)(i j:Fin N):orderedGap r i j=orderedGap r j i:=by
  rcases lt_trichotomy i j with h|h|h
  · simp [orderedGap,h,h.asymm]
  · subst j;rfl
  · simp [orderedGap,h,h.asymm]
private theorem A_gap {N:ℕ}(r:Fin N→ℝ)(i j:Fin N)(a:ℝ):A (orderedGap r i j) a=A (r i-r j) a:=by
  unfold orderedGap;split_ifs
  · rfl
  · rw [←neg_sub (r i) (r j),A_even]
private theorem col {N:ℕ}(g:Fin N→Fin N→ℝ)(d:Fin N→ℝ):
    (∑i,∑j,g i j*d j)=∑i,(∑j,g j i)*d i:=by
  rw [sum_comm];simp_rw [Finset.sum_mul]
private theorem rowLin {N:ℕ}(g:Fin N→Fin N→ℝ)(d:Fin N→ℝ):
    (∑i,∑j,g i j*d i)=∑i,(∑j,g i j)*d i:=by simp_rw [Finset.sum_mul]
private theorem sym_lin {N:ℕ}{g:Fin N→Fin N→ℝ}(h:∀i j,g i j=g j i)(d:Fin N→ℝ):
    (∑i,∑j,g i j*(d i+d j))=2*∑i,(∑j,g i j)*d i:=by
  simp only [mul_add,sum_add_distrib];rw [col g d,rowLin g d]
  have e(i): (∑j,g j i)=(∑j,g i j):=sum_congr rfl (fun j _=>h j i)
  simp_rw [e];ring
private theorem anti_lin {N:ℕ}{g:Fin N→Fin N→ℝ}(h:∀i j,g i j= -g j i)(d:Fin N→ℝ):
    (∑i,∑j,g i j*(d i-d j))=2*∑i,(∑j,g i j)*d i:=by
  simp only [mul_sub,sum_sub_distrib];rw [col g d,rowLin g d]
  have e(i): (∑j,g j i)= -(∑j,g i j):=by rw [←sum_neg_distrib];exact sum_congr rfl (fun j _=>h j i)
  simp_rw [e,neg_mul,sum_neg_distrib];ring
theorem saddle_max {N:ℕ}{w:Point N}(S:State 1 w){b:Fin N→ℝ}(hb:allowed b):
    yangYang (rpart w) b≤yangYang (rpart w) (apart w):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>b i-a i
  let g:=fun i j=>A (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have rs(i): (∑j,g i j)=r i:=by
    have E:=real_eq S i;simpa only [g,r,a,A_gap,one_mul] using E.symm
  have cmp(i j):vpair r b i j≤vpair r a i j-g i j*(d i+d j):=by
    have e:=support_a (orderedGap r i j) (halfangles S i j) (allowed_pair hb i j)
    have eq:b i+b j-(a i+a j)=d i+d j:=by dsimp [d];ring
    change potential _ _≤potential _ _-_ * _ at e ⊢;rw [←eq];exact e
  have h:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>cmp i j))
  simp only [sum_sub_distrib] at h;rw [sym_lin sym] at h;simp_rw [rs] at h
  have lin:(∑i,r i*b i)=(∑i,r i*a i)+∑i,r i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change (∑i,r i*b i)+(∑i,∑j,vpair r b i j)/2≤(∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2
  linarith
private theorem edge_antisym {N:ℕ}{w:Point N}(S:State 1 w)(i j:Fin N):edge w i j= -edge w j i:=by
  unfold edge signI;rw [add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),B_odd (halfangles S i j)];ring
private theorem radial_edge {N:ℕ}{w:Point N}(S:State 1 w)(x:Fin N→ℝ)(i j:Fin N):
    -ell (orderedGap (rpart w) i j) (apart w i+apart w j)*(orderedGap x i j-orderedGap (rpart w) i j)=
    edge w i j*((x i-rpart w i)-(x j-rpart w j)):=by
  have en(s:ℝ):ell s (apart w i+apart w j)=Real.pi-B s (apart w i+apart w j):=by rw [B_formula (halfangles S i j)];rfl
  rcases lt_trichotomy i j with h|h|h
  · simp only [orderedGap,h,ite_true,edge,signI,h.asymm,ite_false,en];ring
  · subst j;simp [orderedGap]
  · simp only [orderedGap,h,ite_true,edge,signI,h.asymm,ite_false,en]
    rw [←neg_sub (rpart w i) (rpart w j),B_odd (halfangles S i j)];ring
theorem saddle_min {N:ℕ}{w:Point N}(S:State 1 w)(x:Fin N→ℝ):
    yangYang (rpart w) (apart w)≤yangYang x (apart w):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>x i-r i
  have rs(i): (∑j,edge w i j)= -a i:=by
    have e:=imag_eq S i;unfold edge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];dsimp [a];linarith
  have cmp(i j):vpair r a i j + edge w i j*(d i-d j)≤vpair x a i j:=by
    have e:=support_r (orderedGap r i j) (orderedGap x i j) (halfangles S i j)
    change potential _ _+edge w i j*(d i-d j)≤_;rw [show edge w i j*(d i-d j)=_ from (radial_edge S x i j).symm,neg_mul,←sub_eq_add_neg];exact e
  have h:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>cmp i j))
  simp only [sum_add_distrib] at h;rw [anti_lin (edge_antisym S)] at h
  simp_rw [rs,neg_mul,sum_neg_distrib] at h
  have lin:(∑i,x i*a i)=(∑i,r i*a i)+∑i,a i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change (∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2≤(∑i,x i*a i)+(∑i,∑j,vpair x a i j)/2
  linarith
/-- Finite concave tangent with its *actual* unnormalized row residual. -/
theorem yangYang_tangent {N:ℕ}(r a b:Fin N→ℝ)(ha:allowed a)(hb:allowed b):
    yangYang r b≤yangYang r a+∑i,(r i-(∑j,A (orderedGap r i j) (a i+a j)))*(b i-a i):=by
  let d:=fun i=>b i-a i;let g:=fun i j=>A (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have cmp(i j):vpair r b i j≤vpair r a i j-g i j*(d i+d j):=by
    have E:=support_a (orderedGap r i j) (allowed_pair ha i j) (allowed_pair hb i j)
    have q:b i+b j-(a i+a j)=d i+d j:=by dsimp [d];ring
    change potential _ _≤potential _ _-_ * _ at E ⊢;rw [←q];exact E
  have H:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>cmp i j))
  simp only [sum_sub_distrib] at H;rw [sym_lin sym] at H
  have lin:(∑i,r i*b i)=(∑i,r i*a i)+∑i,r i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change yangYang r b≤yangYang r a+∑i,(r i-(∑j,g i j))*d i
  unfold yangYang;simp only [sub_mul,sum_sub_distrib];linarith
theorem symmetric_double_sum {N:ℕ}{g:Fin N→Fin N→ℝ}(h:∀i j,g i j=g j i)(d:Fin N→ℝ):
    (∑i,∑j,g i j*(d i+d j))=2*∑i,(∑j,g i j)*d i:=sym_lin h d
theorem antisymmetric_double_sum {N:ℕ}{g:Fin N→Fin N→ℝ}(h:∀i j,g i j= -g j i)(d:Fin N→ℝ):
    (∑i,∑j,g i j*(d i-d j))=2*∑i,(∑j,g i j)*d i:=anti_lin h d
#print axioms saddle_max
#print axioms saddle_min
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
