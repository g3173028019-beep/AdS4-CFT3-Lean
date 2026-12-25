import AdS4CFT3.TwistedFlavorBinnedLower
import Mathlib.Data.Fin.Tuple.Sort
/-! # Physical vacuum upper comparator on any labeled finite radial cloud
We sort the trial cloud before applying the finite radial variational
inequality, so no exchange of the original integer Bethe branches is
assumed; the marks are simply pulled back along the sorting equivalence. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent
theorem trial_cloud {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)
    {ι:Type*}[Fintype ι](e:Fin N≃ι)(t:ι→ℝ):
    ∃a:ι→ℝ,(∀i,a i∈Ioo (lower p/2) (upper p/2)) ∧ vacuumValue k p η w≤
    (k:ℝ)*(∑i,t i*(η-2*a i))/(N:ℝ)+(∑i,∑j,V p (Real.sqrt N*|t i-t j|) (a i+a j))/((N:ℝ)*Real.sqrt N):=by
  let n:ℝ:=N;let d:=Real.sqrt N;have np:0<n:=by change 0<(N:ℝ);exact_mod_cast hn
  have dp:0<d:=Real.sqrt_pos.mpr np
  let f:=fun i:Fin N=> -d*t (e i);let perm:=Tuple.sortDesc f;let g:=perm.trans e
  let a:=fun i:ι=>apart w (g.symm i);let r:=f∘perm
  have sorted:Antitone r:=Tuple.antitone_sortDesc f
  have rdef(i:Fin N):r i= -d*t (g i):=rfl
  have av(i:Fin N):apart w i=a (g i):=by unfold a;rw [g.symm_apply_apply]
  refine ⟨a,?_,?_⟩
  · intro i;have b:=Baryonic.halfOk S (g.symm i) (g.symm i);exact ⟨by dsimp only [a];linarith [b.1],by dsimp only [a];linarith [b.2]⟩
  let j0:=fun i j:ι=>V p (d*|t i-t j|) (a i+a j)
  let c0:=fun i:ι=>t i*(η-2*a i)
  have eqi(i j:Fin N):pair p r (apart w) i j=j0 (g i) (g j):=by
    unfold pair j0;rw [ordered_dist sorted,rdef,rdef,av,av,show -d*t (g i)- -d*t (g j)= -d*(t (g i)-t (g j)) by ring,abs_mul,abs_neg,abs_of_pos dp]
  have eqc(i:Fin N):r i*(apart w i-η/2)=d/2*c0 (g i):=by rw [rdef,av];unfold c0;ring
  have pj:(∑i,∑j,pair p r (apart w) i j)=∑i,∑j,j0 i j:=by
    calc
      _=∑i,∑j,j0 (g i) (g j):=by simp only [eqi]
      _=∑i,∑j:ι,j0 (g i) j:=sum_congr rfl (fun i _=>Equiv.sum_comp g (j0 (g i)))
      _=_:=Equiv.sum_comp g (fun i:ι=>∑j,j0 i j)
  have pc:(∑i,r i*(apart w i-η/2))=d/2*∑i,c0 i:=by simp_rw [eqc,←mul_sum,Equiv.sum_comp g]
  have M:=saddle_min hk S r
  have E:energy p k η r (apart w)=(k:ℝ)*(d/2*(∑i,c0 i))+(∑i,∑j,j0 i j)/2:=by unfold energy;rw [pc,pj]
  rw [E] at M;unfold vacuumValue;rw [true_bethe_potential hk S]
  calc
    _≤2*((k:ℝ)*(d/2*(∑i,c0 i))+(∑i,∑j,j0 i j)/2)/(n*d):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left M (by norm_num:0≤(2:ℝ))) (mul_nonneg np.le dp.le)
    _=_:=by change _=(k:ℝ)*(∑i,c0 i)/n+(∑i,∑j,j0 i j)/(n*d);field_simp [np.ne',dp.ne'] <;>ring
#print axioms trial_cloud
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
