import AdS4CFT3.MonopoleHopf
/-! The genuine horizontal right-invariant first derivatives on S³
acting on the two associated spin-weight lines, not a declared
monopole eigenvalue formula. Their coefficients supply both signed
ladders and the unpaired holomorphic/antiholomorphic edge. -/
noncomputable section
namespace AdS4CFT3.MonopoleHorizontal
open OneLoop.Frame OneLoop.MatrixModes MonopoleHopf Complex
open scoped Quaternion BigOperators
def raise (f:H→ℂ) (q:H):ℂ:=(I*E 0 f q-E 1 f q)/2
def lower (f:H→ℂ) (q:H):ℂ:=(I*E 0 f q+E 1 f q)/2
def dirac (R:ℝ) (v:(H→ℂ)×(H→ℂ)): (H→ℂ)×(H→ℂ):=(fun q=>lower v.2 q/(R:ℂ),fun q=>raise v.1 q/(R:ℂ))

theorem basic (x y:ℂ) (r s:ℕ) (q:H):
    raise (mode x y r s) q=(s:ℂ)*mode x y (r+1) (s-1) q ∧
    lower (mode x y r s) q=(r:ℂ)*mode x y (r-1) (s+1) q:=by
  obtain ⟨a,b,_⟩:=mode_ladders x y r s q
  unfold raise lower;rw [a,b];constructor <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem poly_differentiable {n:ℕ} (w:Fin n→ℂ) (r s:ℕ):Differentiable ℝ (poly w r s):=by
  unfold poly weighted;exact Differentiable.fun_sum (fun i _=>(differentiable_const (w i)).mul (show Differentiable ℝ (mode 1 (node i) r s) from fun q=>mode_diff ..))
private theorem comb {n:ℕ} (w:Fin n→ℂ) (r s:ℕ) (q:H) (c:ℂ):
    I*E 0 (poly w r s) q+c*E 1 (poly w r s) q=
      ∑i,w i*(I*E 0 (mode 1 (node i) r s) q+c*E 1 (mode 1 (node i) r s) q):=by
  have d (i:Fin n):DifferentiableAt ℝ (mode 1 (node i) r s) q:=mode_diff ..
  rw [poly,E_weighted w d,E_weighted w d,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
theorem ladders {n:ℕ} (w:Fin n→ℂ) (r s:ℕ) (q:H):
    raise (poly w r s) q=(s:ℂ)*poly w (r+1) (s-1) q ∧
    lower (poly w r s) q=(r:ℂ)*poly w (r-1) (s+1) q:=by
  constructor
  · unfold raise
    rw [show I*E 0 (poly w r s) q-E 1 (poly w r s) q=I*E 0 (poly w r s) q+(-1)*E 1 (poly w r s) q by ring,comb,Finset.sum_div]
    unfold poly weighted;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    have a:=(basic 1 (node i) r s q).1;unfold raise at a;linear_combination w i*a
  · unfold lower;rw [←one_mul (E 1 (poly w r s) q),comb,Finset.sum_div]
    unfold poly weighted;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    have a:=(basic 1 (node i) r s q).2;unfold lower at a;linear_combination w i*a
theorem dscale (c:ℂ) {f:H→ℂ} {q:H} (h:DifferentiableAt ℝ f q) (i:Fin 3):
    E i (fun z=>c*f z) q=c*E i f q:=by rw [E,(h.hasFDerivAt.const_mul c).fderiv];rfl
def doublet {n:ℕ} (w:Fin n→ℂ) (r s:ℕ) (a b:ℂ):(H→ℂ)×(H→ℂ):=
  (fun q=>a*poly w r (s+1) q,fun q=>b*poly w (r+1) s q)

theorem matrix {n:ℕ} (w:Fin n→ℂ) (r s:ℕ) (a b:ℂ) (R:ℝ):dirac R (doublet w r s a b)=
    doublet w r s (((r:ℂ)+1)*b/(R:ℂ)) (((s:ℂ)+1)*a/(R:ℂ)):=by
  apply Prod.ext <;> funext q
  · change lower (fun z=>b*poly w (r+1) s z) q/(R:ℂ)=_
    have h:=poly_differentiable w (r+1) s q
    have e:lower (fun z=>b*poly w (r+1) s z) q=b*lower (poly w (r+1) s) q:=by unfold lower;rw [dscale b h,dscale b h];ring
    rw [e,(ladders w (r+1) s q).2];change _=(((r:ℂ)+1)*b/(R:ℂ))*poly w r (s+1) q
    simp only [Nat.add_one_sub_one,Nat.cast_add_one];ring
  · change raise (fun z=>a*poly w r (s+1) z) q/(R:ℂ)=_
    have h:=poly_differentiable w r (s+1) q
    have e:raise (fun z=>a*poly w r (s+1) z) q=a*raise (poly w r (s+1)) q:=by unfold raise;rw [dscale a h,dscale a h];ring
    rw [e,(ladders w r (s+1) q).1];change _=(((s:ℂ)+1)*a/(R:ℂ))*poly w (r+1) s q
    simp only [Nat.add_one_sub_one,Nat.cast_add_one];ring

theorem doublet_charge {n:ℕ} (w:Fin n→ℂ) (r s:ℕ) (a b:ℂ):
    Charged (((r:ℤ)-s)-1) (doublet w r s a b).1 ∧ Charged (((r:ℤ)-s)+1) (doublet w r s a b).2:=by
  constructor <;> intro q g
  · change a*poly w r (s+1) (q*fiber g)=_;rw [poly_char];change _=(g:ℂ)^(-(((r:ℤ)-s)-1))*(a*poly w r (s+1) q)
    rw [show (r:ℤ)-(s+1:ℕ)=((r:ℤ)-s)-1 by push_cast;ring];ring
  · change b*poly w (r+1) s (q*fiber g)=_;rw [poly_char];change _=(g:ℂ)^(-(((r:ℤ)-s)+1))*(b*poly w (r+1) s q)
    rw [show ((r+1:ℕ):ℤ)-s=((r:ℤ)-s)+1 by push_cast;ring];ring

theorem eigen {n:ℕ} (w:Fin n→ℂ) (r s:ℕ) {e:ℂ} (he:e^2=((r:ℂ)+1)*((s:ℂ)+1)) (R:ℝ):
    dirac R (doublet w r s ((r:ℂ)+1) e)=(e/(R:ℂ)) • doublet w r s ((r:ℂ)+1) e:=by
  rw [matrix];apply Prod.ext <;>funext q
  · change _=(e/(R:ℂ))*(((r:ℂ)+1)*poly w r (s+1) q);unfold doublet;ring
  · change _=(e/(R:ℂ))*(e*poly w (r+1) s q);unfold doublet;linear_combination -(poly w (r+1) s q/(R:ℂ))*he
theorem edges {n:ℕ} (w:Fin n→ℂ) (p:ℕ) (R:ℝ):
    dirac R (poly w p 0,0)=0 ∧ dirac R (0,poly w 0 p)=0:=by
  have z (q:H):raise 0 q=0 ∧ lower 0 q=0:=by simp [raise,lower,E]
  constructor <;> apply Prod.ext <;> funext q
  · change lower 0 q/(R:ℂ)=0;rw [(z q).2,zero_div]
  · change raise (poly w p 0) q/(R:ℂ)=0;rw [(ladders ..).1];simp
  · change lower (poly w 0 p) q/(R:ℂ)=0;rw [(ladders ..).2];simp
  · change raise 0 q/(R:ℂ)=0;rw [(z q).1,zero_div]

/-- l+1 left spectator coefficients in each fixed right charge
are independent as genuine functions on the unit quaternion sphere. -/
theorem spectator_rank (l:ℕ) (r:Fin (l+1)):Module.finrank ℂ
    (Submodule.span ℂ (Set.range (fun j:Fin (l+1)=>Y l (r,j))))=l+1:=by
  have h:LinearIndependent ℂ (fun j:Fin (l+1)=>Y l (r,j)):=(shell_independent l).comp (fun j=>(r,j)) (by intro a b e;exact congrArg Prod.snd e)
  rw [finrank_span_eq_card h,Fintype.card_fin]
end AdS4CFT3.MonopoleHorizontal
#print axioms AdS4CFT3.MonopoleHorizontal.matrix
#print axioms AdS4CFT3.MonopoleHorizontal.eigen
