import AdS4CFT3.TwistedFlavorRadialLaw
/-! # Arbitrarily sharp probes on the actual eigenvalue cloud
The comparison voltage is uniformly close to the full three-piece target,
including in the exterior and saturated tails, and loses arbitrarily
little normalized true Bethe potential. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
theorem near_probes {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η){e a:ℝ}(ep:0<e)(ap:0<a):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,Baryonic.State p (levelTime k hk) η w→
      ∃v:Fin N→ℝ,(∀i,volt (sortedD p η) (v i)) ∧ (∀i,|v i-phaseLevel (sortedD p η) k (position w i)|≤e) ∧
        vacuumValue k p η w-probeValue k p η w v≤a:=by
  let D:=sortedD p η;have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have ah:0<a/2:=by linarith
  have dl:Tendsto (fun M:ℕ=>(k:ℝ)*step D k M*max D.c D.a) atTop (𝓝 0):=by simpa using ((step_zero D k).const_mul (k:ℝ)).mul_const (max D.c D.a)
  obtain ⟨M,hm,ma,mo⟩:=((eventually_gt_atTop (0:ℕ)).and ((dl.eventually_lt_const ah).and (mod_fine H ho kp (voltage_cont (k:=(k:ℝ)) H ho) ep))).exists
  obtain ⟨C⟩:=tags_exist H ho kp hm;have dp:=step_pos H ho kp hm
  filter_upwards [true_excess hk hm h C dp ah] with N fn
  intro w S;let x:=position w;let q:=occTag D k dp w
  let v:=frozen D k x q C.c
  refine ⟨v,frozen_volt H kp x q C.c,?_,?_⟩
  · intro i;cases b:q i with
    |none=>simp [v,frozen,b,x,D,ep.le]
    |some j=>
      have c:=mo C j (x i) (idx_inside dp b);rw [abs_sub_comm] at c
      simpa [v,frozen,b,x] using c
  · have n:0≤occCost D k dp C w:=sum_nonneg (fun j _=>defect_nn H ho kp dp.le _ _)
    have b:=fn w S;change occCost D k dp C w+(vacuumValue k p η w-probeValue k p η w v)≤(k:ℝ)*step D k M*max D.c D.a+a/2 at b
    linarith
#print axioms near_probes
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
