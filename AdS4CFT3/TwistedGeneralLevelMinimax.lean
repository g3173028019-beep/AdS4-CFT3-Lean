import AdS4CFT3.TwistedGeneralLevelPositive
import AdS4CFT3.TwistedVacuumMinimax
/-! # Exact finite minimax at arbitrary positive Chern-Simons level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Set
def levelYang {N:ℕ}(k:ℕ)(r a:Fin N→ℝ):ℝ:=(k:ℝ)*(∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2
private theorem level_A_gap {N:ℕ}(r:Fin N→ℝ)(i j:Fin N)(a:ℝ):A (orderedGap r i j) a=A (r i-r j) a:=by
  unfold orderedGap;split_ifs
  · rfl
  · rw [←neg_sub (r i) (r j),A_even]
private theorem level_col {N:ℕ}(g:Fin N→Fin N→ℝ)(d:Fin N→ℝ):
    (∑i,∑j,g i j*d j)=∑i,(∑j,g j i)*d i:=by
  rw [sum_comm];simp_rw [Finset.sum_mul]
private theorem level_rowLin {N:ℕ}(g:Fin N→Fin N→ℝ)(d:Fin N→ℝ):
    (∑i,∑j,g i j*d i)=∑i,(∑j,g i j)*d i:=by simp_rw [Finset.sum_mul]
private theorem level_sym_lin {N:ℕ}{g:Fin N→Fin N→ℝ}(h:∀i j,g i j=g j i)(d:Fin N→ℝ):
    (∑i,∑j,g i j*(d i+d j))=2*∑i,(∑j,g i j)*d i:=by
  simp only [mul_add,sum_add_distrib];rw [level_col g d,level_rowLin g d]
  have e(i): (∑j,g j i)=(∑j,g i j):=sum_congr rfl (fun j _=>h j i)
  simp_rw [e];ring
private theorem level_anti_lin {N:ℕ}{g:Fin N→Fin N→ℝ}(h:∀i j,g i j= -g j i)(d:Fin N→ℝ):
    (∑i,∑j,g i j*(d i-d j))=2*∑i,(∑j,g i j)*d i:=by
  simp only [mul_sub,sum_sub_distrib];rw [level_col g d,level_rowLin g d]
  have e(i): (∑j,g j i)= -(∑j,g i j):=by rw [←sum_neg_distrib];exact sum_congr rfl (fun j _=>h j i)
  simp_rw [e,neg_mul,sum_neg_distrib];ring
theorem level_saddle_max {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w){b:Fin N→ℝ}(hb:allowed b):
    levelYang k (rpart w) b≤levelYang k (rpart w) (apart w):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>b i-a i
  let g:=fun i j=>A (orderedGap r i j) (a i+a j)
  have sym(i j):g i j=g j i:=by dsimp [g];rw [gap_symm,add_comm]
  have rs(i): (∑j,g i j)=(k:ℝ)*r i:=by
    have E:=real_eq S i
    change r i=(k:ℝ)⁻¹*(∑j,A (r i-r j) (a i+a j)) at E
    have kn:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    rw [←mul_comm,←div_eq_mul_inv] at E
    simpa only [g,level_A_gap,mul_comm] using ((eq_div_iff kn).mp E).symm
  have cmp(i j):vpair r b i j≤vpair r a i j-g i j*(d i+d j):=by
    have e:=support_a (orderedGap r i j) (halfangles S i j) (allowed_pair hb i j)
    have eq:b i+b j-(a i+a j)=d i+d j:=by dsimp [d];ring
    change potential _ _≤potential _ _-_ * _ at e ⊢;rw [←eq];exact e
  have h:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>cmp i j))
  simp only [sum_sub_distrib] at h;rw [level_sym_lin sym] at h;simp_rw [rs,mul_assoc,←Finset.mul_sum] at h
  have h2:=h
  have lin:(∑i,r i*b i)=(∑i,r i*a i)+∑i,r i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change (k:ℝ)*(∑i,r i*b i)+(∑i,∑j,vpair r b i j)/2≤(k:ℝ)*(∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2
  nlinarith [congrArg (fun x:ℝ=>(k:ℝ)*x) lin]
private theorem level_edge_antisym {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w)(i j:Fin N):edge w i j= -edge w j i:=by
  unfold edge signI;rw [add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),B_odd (halfangles S i j)];ring
private theorem level_radial_edge {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w)(x:Fin N→ℝ)(i j:Fin N):
    -ell (orderedGap (rpart w) i j) (apart w i+apart w j)*(orderedGap x i j-orderedGap (rpart w) i j)=
    edge w i j*((x i-rpart w i)-(x j-rpart w j)):=by
  have en(s:ℝ):ell s (apart w i+apart w j)=Real.pi-B s (apart w i+apart w j):=by rw [B_formula (halfangles S i j)];rfl
  rcases lt_trichotomy i j with h|h|h
  · simp only [orderedGap,h,ite_true,edge,signI,h.asymm,ite_false,en];ring
  · subst j;simp [orderedGap]
  · simp only [orderedGap,h,ite_true,edge,signI,h.asymm,ite_false,en]
    rw [←neg_sub (rpart w i) (rpart w j),B_odd (halfangles S i j)];ring
theorem level_saddle_min {N k:ℕ}(hk:0<k){w:Point N}(S:State (levelTime k hk) w)(x:Fin N→ℝ):
    levelYang k (rpart w) (apart w)≤levelYang k x (apart w):=by
  let r:=rpart w;let a:=apart w;let d:=fun i=>x i-r i
  have rs(i): (∑j,edge w i j)= -(k:ℝ)*a i:=by
    have e:=imag_eq S i
    change a i+(k:ℝ)⁻¹*((2*(i:ℝ)+1-N)*Real.pi+∑j,B (r i-r j) (a i+a j))=0 at e
    have kn:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    field_simp [kn] at e
    unfold edge;rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi];dsimp [a,r] at e ⊢;linarith
  have cmp(i j):vpair r a i j + edge w i j*(d i-d j)≤vpair x a i j:=by
    have e:=support_r (orderedGap r i j) (orderedGap x i j) (halfangles S i j)
    change potential _ _+edge w i j*(d i-d j)≤_;rw [show edge w i j*(d i-d j)=_ from (level_radial_edge hk S x i j).symm,neg_mul,←sub_eq_add_neg];exact e
  have h:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>cmp i j))
  simp only [sum_add_distrib] at h;rw [level_anti_lin (level_edge_antisym hk S)] at h
  simp_rw [rs,neg_mul,sum_neg_distrib,mul_assoc,←Finset.mul_sum] at h
  have lin:(∑i,x i*a i)=(∑i,r i*a i)+∑i,a i*d i:=by
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _;dsimp [d];ring
  change (k:ℝ)*(∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2≤(k:ℝ)*(∑i,x i*a i)+(∑i,∑j,vpair x a i j)/2
  nlinarith [congrArg (fun x:ℝ=>(k:ℝ)*x) lin]

#print axioms level_saddle_min
#print axioms level_saddle_max
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
