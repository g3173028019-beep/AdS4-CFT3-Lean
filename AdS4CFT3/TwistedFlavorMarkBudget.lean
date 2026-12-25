import AdS4CFT3.TwistedFlavorMarkJensen
import AdS4CFT3.TwistedFlavorActualOccupancy
/-! # Exact angular dispersion budget of a genuine vacuum -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
def testAng {N:ℕ}(η:ℝ)(v:Fin N→ℝ)(i:Fin N):ℝ:=(η-v i)/2
def markEdge {N:ℕ}(p:Region)(η:ℝ)(w:Point N)(v:Fin N→ℝ)(i j:Fin N):ℝ:=
  markJ p |rpart w i-rpart w j| (apart w i+apart w j) (testAng η v i+testAng η v j)
theorem test_box {N:ℕ}{p:Region}{η:ℝ}{v:Fin N→ℝ}(B:∀i,volt (sortedD p η) (v i)):closedBox p (testAng η v):=by
  intro i;have z:η-v i∈Set.Icc (lower p) (upper p):=(sorted_volt p η _).1 (B i)
  exact ⟨div_le_div_of_nonneg_right z.1 (by norm_num),div_le_div_of_nonneg_right z.2 (by norm_num)⟩
theorem actual_box {N:ℕ}{p:Region}{η t:ℝ}{w:Point N}(S:Baryonic.State p t η w):closedBox p (apart w):=by
  intro i;have e:=Baryonic.halfOk S i i;constructor <;>linarith [e.1,e.2]
theorem markEdge_nn {N:ℕ}{p:Region}{η t:ℝ}{w:Point N}(S:Baryonic.State p t η w){v:Fin N→ℝ}(B:∀i,volt (sortedD p η) (v i))(i j:Fin N):0≤markEdge p η w v i j:=
  jensen_nn (abs_nonneg _) (closed_pairs (actual_box S) i j) (closed_pairs (test_box B) i j)
theorem mark_budget {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N){w:Point N}(S:Baryonic.State p (levelTime k hk) η w){v:Fin N→ℝ}(B:∀i,volt (sortedD p η) (v i)):
    2*(∑i,∑j,markEdge p η w v i j)≤(vacuumValue k p η w-probeValue k p η w v)*((N:ℝ)*Real.sqrt N):=by
  let r:=rpart w;let a:=apart w;let b:=testAng η v;let c:=fun i=>(a i+b i)/2
  have A:=actual_box S;have b0:=test_box B
  have C:closedBox p c:=by intro i;constructor <;>dsimp only [c,a,b] <;>linarith [(A i).1,(A i).2,(b0 i).1,(b0 i).2]
  have maxE:=saddle_max_closed hk S C
  have E(i j:Fin N):markEdge p η w v i j=pair p r c i j-(pair p r a i j+pair p r b i j)/2:=by
    unfold pair;rw [ordered_dist (strict_order hk S).antitone];change markJ p _ (a i+a j) (b i+b j)=_
    unfold markJ;rw [show c i+c j=(a i+a j+(b i+b j))/2 by unfold c;ring]
  have sums: (∑i,∑j,markEdge p η w v i j)=(∑i,∑j,pair p r c i j)-((∑i,∑j,pair p r a i j)+(∑i,∑j,pair p r b i j))/2:=by simp only [E,sum_sub_distrib,sum_add_distrib,←sum_div]
  have cs:(∑i,r i*(c i-η/2))=((∑i,r i*(a i-η/2))+(∑i,r i*(b i-η/2)))/2:=by
    rw [←sum_add_distrib,sum_div];apply sum_congr rfl;intro i _;unfold c;ring
  have id:2*energy p k η r c=energy p k η r a+energy p k η r b+∑i,∑j,markEdge p η w v i j:=by
    unfold energy;rw [cs,sums];ring
  have pos:((N:ℝ)*Real.sqrt N)≠0:=(mul_pos (show 0<(N:ℝ) by exact_mod_cast hn) (Real.sqrt_pos.mpr (by exact_mod_cast hn))).ne'
  rw [vacuumValue,true_bethe_potential hk S,probe_energy hk hn S,←sub_div,div_mul_cancel₀ _ pos]
  change 2*(∑i,∑j,markEdge p η w v i j)≤2*energy p k η r a-2*energy p k η r b
  change energy p k η r c≤energy p k η r a at maxE
  linarith
#print axioms mark_budget
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
