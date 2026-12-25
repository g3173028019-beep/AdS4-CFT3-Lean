import AdS4CFT3.TwistedFlavorBlockGeometry
import AdS4CFT3.TwistedFlavorRecoveryCells
import AdS4CFT3.TwistedFlavorTrialCloud
/-! # Uniform recovery-cloud estimate for arbitrary true angular marks
All interblock terms are included; their number is bounded before using
the genuine exponential separation. The intrablock bound is the exact
cyclic tangent estimate, not a continuum angular smoothness ansatz. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
def meanV {M:ℕ}(s:Fin M→ℕ)(a:Labels s→ℝ)(η:ℝ)(j:Fin M):ℝ:=if 0<s j then η-2*avg (fun i=>a ⟨j,i⟩) else 0
theorem meanV_volt {M:ℕ}(s:Fin M→ℕ){p:Region}{η:ℝ}(h:Independent.allowed p η)(a:Labels s→ℝ)(B:∀i,a i∈Ioo (lower p/2) (upper p/2))(j:Fin M):
    volt (sortedD p η) (meanV s a η j):=by
  rw [sorted_volt];unfold meanV;split_ifs with n
  · rw [sub_sub_cancel];have q:=avg_open n (p:=p) (a:=fun i=>a ⟨j,i⟩) (fun i=>B ⟨j,i⟩);exact ⟨q.1.le,q.2.le⟩
  · rw [sub_zero];exact ⟨h.1.le,h.2.le⟩
theorem sum_marks {M:ℕ}(s:Fin M→ℕ)(a:Labels s→ℝ)(η:ℝ)(j:Fin M):
    (∑i:Fin (s j),(η-2*a ⟨j,i⟩))=(s j:ℝ)*meanV s a η j:=by
  by_cases n:0<s j
  · have d:(s j:ℝ)≠0:=by exact_mod_cast n.ne'
    simp only [meanV,if_pos n,avg,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp <;>ring
  · have z:s j=0:=Nat.eq_zero_of_not_pos n;haveI:IsEmpty (Fin (s j)):=Fintype.card_eq_zero_iff.mp (by simp [z])
    simp [z]
theorem marks_cs {M:ℕ}(s:Fin M→ℕ){p:Region}{η:ℝ}(h:Independent.allowed p η)(a:Labels s→ℝ)(B:∀i,a i∈Ioo (lower p/2) (upper p/2))
    (u:ℝ){δ:ℝ}(hd:0<δ):
    let D:=sortedD p η
    (∑i,place s u δ i*(η-2*a i))≤(∑j:Fin M,base u δ j*((s j:ℝ)*meanV s a η j))+
      (Fintype.card (Labels s):ℝ)*(2*δ*max D.c D.a):=by
  intro D
  have atI(i:Labels s):volt D (η-2*a i):=by rw [sorted_volt,sub_sub_cancel];constructor <;>linarith [(B i).1,(B i).2]
  have one(i:Labels s):place s u δ i*(η-2*a i)≤base u δ i.1*(η-2*a i)+2*δ*max D.c D.a:=by
    have L:(place s u δ i-base u δ i.1)*(η-2*a i)≤2*δ*max D.c D.a:=by
      apply (le_abs_self _).trans;rw [abs_mul];exact mul_le_mul (place_close s u hd i) (voltage_abs (atI i)) (abs_nonneg _) (by positivity)
    linarith
  have E:=sum_le_sum (s:=univ) (fun i _=>one i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.sum_sigma (f:=fun i:Labels s=>base u δ i.1*(η-2*a i))] at E
  simpa only [←mul_sum,sum_marks] using E
theorem marks_pairs {M:ℕ}(s:Fin M→ℕ){p:Region}{η:ℝ}(a:Labels s→ℝ)(B:∀i,a i∈Ioo (lower p/2) (upper p/2))
    (u:ℝ){δ d:ℝ}(hd:0<δ)(dp:0<d):
    let D:=sortedD p η
    (∑i,∑j,V p (d*|place s u δ i-place s u δ j|) (a i+a j))≤
      (∑j:Fin M,(2*(s j:ℝ)*Vbound+(s j:ℝ)^2/(d*δ)*P D (meanV s a η j)))+
      (Fintype.card (Labels s):ℝ)^2*(Vbound*Real.exp (-(d*FlavorCertificate.gap M δ))):=by
  intro D;let G:=fun i j:Labels s=>V p (d*|place s u δ i-place s u δ j|) (a i+a j)
  let tailC:=Vbound*Real.exp (-(d*FlavorCertificate.gap M δ))
  have TC:0≤tailC:=mul_nonneg Vbound_nonneg (Real.exp_pos _).le
  have one(i j:Labels s):G i j≤(if j.1=i.1 then G i j else 0)+tailC:=by
    split_ifs with eq
    · exact le_add_of_nonneg_right TC
    · rw [zero_add];apply (le_abs_self _).trans ((V_exp p _ (mul_nonneg dp.le (abs_nonneg _))).trans ?_)
      apply mul_le_mul_of_nonneg_left _ Vbound_nonneg;apply Real.exp_le_exp.mpr;exact neg_le_neg (mul_le_mul_of_nonneg_left (place_separation s u hd (Ne.symm eq)) dp.le)
  have C:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>one i j))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,block_diagonal] at C
  have block(j:Fin M):(∑i:Fin (s j),∑l:Fin (s j),G ⟨j,i⟩ ⟨j,l⟩)≤2*(s j:ℝ)*Vbound+(s j:ℝ)^2/(d*δ)*P D (meanV s a η j):=by
    by_cases pos:0<s j
    · have np:0<(s j:ℝ):=by exact_mod_cast pos
      have per:=periodic_block (p:=p) (a:=fun i=>a ⟨j,i⟩) pos (fun i=>B ⟨j,i⟩) (h:=d*δ/(s j:ℝ)) (by positivity)
      have massId:mass p (2*avg (fun i=>a ⟨j,i⟩))=P D (meanV s a η j):=by unfold meanV;rw [if_pos pos,←mass_physical,sub_sub_cancel]
      simp only [G,same_block s u hd dp];apply per.trans_eq;rw [massId];field_simp <;>ring
    · have z:s j=0:=Nat.eq_zero_of_not_pos pos;haveI:IsEmpty (Fin (s j)):=Fintype.card_eq_zero_iff.mp (by simp [z])
      simp [z]
  have bo:=sum_le_sum (s:=univ) (fun j _=>block j)
  change (∑i,∑j,G i j)≤_ ;exact C.trans (by nlinarith only [bo])
#print axioms marks_pairs
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
