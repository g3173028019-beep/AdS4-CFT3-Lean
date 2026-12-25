import AdS4CFT3.TwistedFlavorGramStencil
import AdS4CFT3.TwistedVacuumGridRows
/-! # Exact angular Jensen bound on an equally spaced microscopic block
Add only nonnegative wrap-around pairs. At each cyclic displacement,
the total first angular variation vanishes because a rotation preserves
the mark sum. This is uniform even as the individual angles approach
the walls: no derivative norm enters the inequality. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent
def avg {n:ℕ}(a:Fin n→ℝ):ℝ:=(∑i,a i)/(n:ℝ)
theorem avg_open {n:ℕ}(hn:0<n){p:Region}{a:Fin n→ℝ}(B:phaseBox p a):allowed p (2*avg a):=by
  have nn:0<(n:ℝ):=by exact_mod_cast hn
  let i0:Fin n:=⟨0,hn⟩
  have lo:∑i:Fin n,lower p/2<∑i,a i:=sum_lt_sum (fun i _=>(B i).1.le) ⟨i0,mem_univ _,(B i0).1⟩
  have hi:(∑i,a i)<∑i:Fin n,upper p/2:=sum_lt_sum (fun i _=>(B i).2.le) ⟨i0,mem_univ _,(B i0).2⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo hi
  constructor
  · change lower p<2*((∑i,a i)/(n:ℝ));rw [←mul_div_assoc,lt_div_iff₀ nn];linarith
  · change 2*((∑i,a i)/(n:ℝ))<upper p;rw [←mul_div_assoc,div_lt_iff₀ nn];linarith
theorem cyclic_row {n:ℕ}(hn:0<n){p:Region}{a:Fin n→ℝ}(B:phaseBox p a)(s:ℝ)(σ:Equiv.Perm (Fin n)):
    (∑i,V p s (a i+a (σ i)))≤(n:ℝ)*V p s (2*avg a):=by
  have nn:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have E:=sum_le_sum (s:=univ) (fun i _=>angular_tangent (avg_open hn B) (boxPairs B i (σ i)) s)
  have eq:(∑i:Fin n,(a i+a (σ i)-2*avg a))=0:=by
    rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp σ a];simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,avg]
    field_simp;ring
  simp only [sum_sub_distrib,←mul_sum,eq,mul_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E;exact E
theorem sum_mesh_mass {p:Region}{q h:ℝ}(b:allowed p q)(hp:0<h)(n:ℕ):
    h*(∑i:Fin n,V p ((i:ℝ)*h) q)≤h*V p 0 q+∫s in Ioi (0:ℝ),V p s q:=by
  let f:=fun x=>V p x q
  have cont:Continuous f:=continuous_iff_continuousAt.mpr fun x=>(V_t b x).continuousAt
  have ij:∀m:ℕ,(∑j∈range m,h*f (((j:ℝ)+1)*h))≤∫s in (0:ℝ)..((m:ℝ)*h),f s:=by
    intro m;induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ,←intervalIntegral.integral_add_adjacent_intervals (c:=((m:ℝ)+1)*h) (cont.intervalIntegrable 0 ((m:ℝ)*h)) (cont.intervalIntegrable _ _)]
      apply add_le_add ih
      have ab:(m:ℝ)*h≤((m:ℝ)+1)*h:=by linarith
      have le:=intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _=>f (((m:ℝ)+1)*h)) (g:=f) ab (continuous_const.intervalIntegrable (m*h) (((m:ℝ)+1)*h)) (cont.intervalIntegrable _ _) (fun x (hx:x∈Set.Icc ((m:ℝ)*h) (((m:ℝ)+1)*h))=>(strict_decrease b).antitone hx.2)
      simpa only [intervalIntegral.integral_const,smul_eq_mul,show ((m:ℝ)+1)*h-m*h=h by ring] using le
  cases n with
  | zero => simp;exact add_nonneg (mul_nonneg hp.le (V_positive b 0).le) (setIntegral_nonneg measurableSet_Ioi (fun _ _=>(V_positive b _).le))
  | succ m =>
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>f ((j:ℝ)*h)),sum_range_succ'];simp only [Nat.cast_zero,zero_mul,Nat.cast_succ,mul_add,show f 0=V p 0 q from rfl]
    have e:=ij m;rw [←mul_sum] at e
    have z:0≤(m:ℝ)*h:=by positivity
    have sub:Set.Ioc (0:ℝ) ((m:ℝ)*h)⊆Ioi 0:=fun _ ht=>ht.1
    have mass:(∫s in (0:ℝ)..((m:ℝ)*h),f s)≤∫s in Ioi 0,f s:=by
      rw [intervalIntegral.integral_of_le z];exact setIntegral_mono_set (V_integrable p q) (Eventually.of_forall fun _=>(V_positive b _).le) (Eventually.of_forall sub)
    linarith [e.trans mass]
theorem periodic_block {n:ℕ}(hn:0<n){p:Region}{a:Fin n→ℝ}(B:phaseBox p a){h:ℝ}(hp:0<h):
    (∑i,∑j,V p (gridGap h i j) (a i+a j))≤2*(n:ℝ)*Vbound+(n:ℝ)/h*mass p (2*avg a):=by
  haveI:NeZero n:=⟨hn.ne'⟩
  let G:=fun i j:Fin n=>V p ((↑(j-i).val:ℝ)*h) (a i+a j)
  have dir(i j:Fin n)(ij:i≤j):gridGap h i j=((j-i).val:ℝ)*h:=by
    unfold gridGap;rw [Fin.sub_val_of_le ij,Nat.cast_sub (show i.val≤j.val from ij),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ij: (i:ℝ)≤(j:ℝ)))]
  have dom(i j:Fin n):V p (gridGap h i j) (a i+a j)≤G i j+G j i:=by
    rcases le_total i j with ij|ji
    · rw [dir i j ij];apply le_add_of_nonneg_right;exact (V_positive (boxPairs B j i) _).le
    · have e:gridGap h i j=gridGap h j i:=by unfold gridGap;rw [abs_sub_comm]
      rw [e,dir j i ji,add_comm (a i) (a j)];apply le_add_of_nonneg_left;exact (V_positive (boxPairs B i j) _).le
  have cmp:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>dom i j))
  have J:(∑i,∑j,G j i)=∑i,∑j,G i j:=sum_comm
  simp only [sum_add_distrib,J] at cmp
  let x:=fun (d i:Fin n)=>V p ((d:ℝ)*h) (a i+a (i+d))
  have changeRow(i:Fin n):(∑j,G i j)=∑d,x d i:=by
    rw [←Equiv.sum_comp (Equiv.addLeft i) (G i)];apply sum_congr rfl;intro d _;simp [G,x]
  have cyc (d:Fin n):(∑i,x d i)≤(n:ℝ)*V p ((d:ℝ)*h) (2*avg a):=cyclic_row hn B _ (Equiv.addRight d)
  have cell:(∑i,∑j,G i j)≤(n:ℝ)*(∑d:Fin n,V p ((d:ℝ)*h) (2*avg a)):=by
    simp_rw [changeRow];rw [sum_comm,mul_sum];exact sum_le_sum fun d _=>cyc d
  have a₀:=avg_open hn B;have L:=sum_mesh_mass a₀ hp n
  have M:=V_mass (p:=p) (q:=2*avg a) ⟨a₀.1.le,a₀.2.le⟩
  have F:V p 0 (2*avg a)≤Vbound:=by simpa using (le_abs_self _).trans (V_exp p (2*avg a) (s:=0) le_rfl)
  have e:2*(n:ℝ)*(∑d:Fin n,V p ((d:ℝ)*h) (2*avg a))≤2*(n:ℝ)*Vbound+(n:ℝ)/h*mass p (2*avg a):=by
    have z:0≤(n:ℝ):=by positivity
    calc
      _≤2*(n:ℝ)*(Vbound+(∫s in Ioi 0,V p s (2*avg a))/h):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have H:(∑d:Fin n,V p ((d:ℝ)*h) (2*avg a))-Vbound≤(∫s in Ioi 0,V p s (2*avg a))/h:=(le_div_iff₀ hp).mpr (by nlinarith only [L,mul_le_mul_of_nonneg_left F hp.le])
        linarith
      _=_:=by rw [←M];ring
  exact (cmp.trans (add_le_add cell cell)).trans (by linarith)
#print axioms periodic_block
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
