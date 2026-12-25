import AdS4CFT3.TwistedFlavorClosedSaddle
import AdS4CFT3.TwistedFlavorGramStencil
import AdS4CFT3.TwistedFlavorMacroMesh
import AdS4CFT3.TwistedVacuumDual
/-! # A configuration-free bound on the genuine physical Bethe potential
The true four-channel matrix potential is tested by a cellwise physical
voltage and all off-cell interactions can be dropped with the right sign. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
def position {N:ℕ}(w:Point N)(i:Fin N):ℝ:= -rpart w i/Real.sqrt N
def vacuumValue {N:ℕ}(k:ℕ)(p:Region)(η:ℝ)(w:Point N):ℝ:=physical (chemical p η) k (Baryonic.physicalPoint k η w)/((N:ℝ)*Real.sqrt N)
theorem physical_scale {N:ℕ}(hn:0<N)(w:Point N)(i:Fin N):Real.sqrt N*position w i= -rpart w i:=by
  have hd:0<Real.sqrt N:=Real.sqrt_pos.mpr (by exact_mod_cast hn)
  unfold position;field_simp
def probeValue {N:ℕ}(k:ℕ)(p:Region)(η:ℝ)(w:Point N)(v:Fin N→ℝ):ℝ:=(k:ℝ)*(∑i,position w i*v i)/(N:ℝ)+
  (∑i,∑j,V p |rpart w i-rpart w j| (η-(v i+v j)/2))/((N:ℝ)*Real.sqrt N)
theorem probe_energy {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)(v:Fin N→ℝ):
    probeValue k p η w v=2*energy p k η (rpart w) (fun i=>(η-v i)/2)/((N:ℝ)*Real.sqrt N):=by
  let b:=fun i:Fin N=>(η-v i)/2
  have E(i:Fin N):rpart w i*(b i-η/2)=Real.sqrt N/2*(position w i*v i):=by
    unfold b;nlinarith only [congrArg (fun x:ℝ=>x*v i) (physical_scale hn w i)]
  have P(i j:Fin N):pair p (rpart w) b i j=V p |rpart w i-rpart w j| (η-(v i+v j)/2):=by
    unfold pair;rw [ordered_dist (strict_order hk S).antitone];congr 1;dsimp [b];ring
  let C0:=∑i,position w i*v i;let J0:=∑i,∑j,V p |rpart w i-rpart w j| (η-(v i+v j)/2)
  have E0:energy p k η (rpart w) b=(k:ℝ)*(Real.sqrt N/2*C0)+J0/2:=by unfold energy;simp_rw [E,P,←mul_sum];rfl
  have n:0<(N:ℝ):=by exact_mod_cast hn
  have d:0<Real.sqrt N:=Real.sqrt_pos.mpr n
  change (k:ℝ)*C0/(N:ℝ)+J0/((N:ℝ)*Real.sqrt N)=2*energy p k η (rpart w) b/_
  rw [E0];field_simp [n.ne',d.ne'] <;>ring
theorem true_test {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)(v:Fin N→ℝ)(B:∀i,volt (sortedD p η) (v i)):
    (k:ℝ)*(∑i,position w i*v i)/(N:ℝ)+
    (∑i,∑j,V p |rpart w i-rpart w j| (η-(v i+v j)/2))/((N:ℝ)*Real.sqrt N)≤vacuumValue k p η w:=by
  let b:=fun i:Fin N=>(η-v i)/2
  have C:closedBox p b:=by intro i;have z:η-v i∈Icc (lower p) (upper p):=(sorted_volt p η _).1 (B i);exact ⟨div_le_div_of_nonneg_right z.1 (by norm_num),div_le_div_of_nonneg_right z.2 (by norm_num)⟩
  change probeValue k p η w v≤vacuumValue k p η w
  rw [probe_energy hk hn S,vacuumValue,true_bethe_potential hk S]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (saddle_max_closed hk S C) (by norm_num:0≤(2:ℝ))) (by positivity)
private theorem normalizeGram {n d δ T m x:ℝ}(hn:0<n)(hd:0<d)(sq:d^2=n)(hp:0<δ)(ht:0<T):
    (m^2/(d*δ+T)*x)/(n*d)=(m/n)^2/(δ+T/d)*x:=by
  have a:0<d*δ+T:=by positivity
  have b:0<δ+T/d:=by positivity
  rw [←sq];field_simp [hd.ne',a.ne',b.ne'] <;>ring
theorem binned_probe {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)
    (tag:Fin N→Option (Fin M))(u z:Fin M→ℝ)(v:Fin N→ℝ){δ T:ℝ}(hd:0<δ)(ht:1≤T)
    (hv:∀i,volt (sortedD p η) (v i))(hz:∀j,volt (sortedD p η) (z j))
    (cell:∀j,∀i∈binFiber tag (some j),position w i∈Icc (u j) (u j+δ))
    (freeze:∀j,∀i∈binFiber tag (some j),v i=z j):
    (k:ℝ)*(∑i,position w i*v i)/(N:ℝ)+
    (∑j,binMass tag j^2/(δ+T/Real.sqrt N)*(P (sortedD p η) (z j)-err T))≤probeValue k p η w v:=by
  let D:=sortedD p η;let n:ℝ:=N;let d:=Real.sqrt N
  have nn:0<n:=by change 0<(N:ℝ);exact_mod_cast hn
  have dp:0<d:=Real.sqrt_pos.mpr nn;have sq:d^2=n:=Real.sq_sqrt nn.le
  let F:=fun i j=>V p |rpart w i-rpart w j| (η-(v i+v j)/2)
  have non(i j:Fin N):0≤F i j:=by
    have ai:η-v i∈Icc (lower p) (upper p):=(sorted_volt p η _).1 (hv i)
    have aj:η-v j∈Icc (lower p) (upper p):=(sorted_volt p η _).1 (hv j)
    exact V_closed_nonneg ⟨by linarith [ai.1,aj.1],by linarith [ai.2,aj.2]⟩ (abs_nonneg _)
  let G:=fun j:Fin M=>((binFiber tag (some j)).card:ℝ)^2/(d*δ+T)*(P D (z j)-err T)
  have inside(j:Fin M)(i:Fin N)(h:i∈binFiber tag (some j)): -rpart w i∈Icc (d*u j) (d*u j+d*δ):=by
    rw [←physical_scale hn w i];rcases cell j i h with ⟨l,r⟩;refine ⟨mul_le_mul_of_nonneg_left l dp.le,?_⟩
    simpa only [mul_add] using mul_le_mul_of_nonneg_left r dp.le
  have one(j:Fin M):G j≤∑i∈binFiber tag (some j),∑i'∈binFiber tag (some j),F i i':=by
    have b:=cell_lower (binFiber tag (some j)) (fun i=> -rpart w i) (mul_nonneg dp.le hd.le) ht ((sorted_volt p η _).1 (hz j)) (inside j)
    rw [mass_physical] at b;apply b.trans_eq
    apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro l hl
    unfold F;rw [freeze j i hi,freeze j l hl,neg_sub_neg,abs_sub_comm,show (z j+z j)/2=z j by ring]
  have sumG:=(sum_le_sum (s:=univ) (fun j _=>one j)).trans (drop_cross_bins tag F non)
  have norm(j:Fin M):G j/(n*d)=binMass tag j^2/(δ+T/d)*(P D (z j)-err T):=normalizeGram nn dp sq hd (by linarith)
  have E:(∑j,binMass tag j^2/(δ+T/d)*(P D (z j)-err T))≤(∑i,∑j,F i j)/(n*d):=by
    simp_rw [←norm,←sum_div];exact div_le_div_of_nonneg_right sumG (mul_nonneg nn.le dp.le)
  exact add_le_add_right E _
theorem binned_test {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)
    (tag:Fin N→Option (Fin M))(u z:Fin M→ℝ)(v:Fin N→ℝ){δ T:ℝ}(hd:0<δ)(ht:1≤T)
    (hv:∀i,volt (sortedD p η) (v i))(hz:∀j,volt (sortedD p η) (z j))
    (cell:∀j,∀i∈binFiber tag (some j),position w i∈Icc (u j) (u j+δ))
    (freeze:∀j,∀i∈binFiber tag (some j),v i=z j):
    (k:ℝ)*(∑i,position w i*v i)/(N:ℝ)+
    (∑j,binMass tag j^2/(δ+T/Real.sqrt N)*(P (sortedD p η) (z j)-err T))≤vacuumValue k p η w:=by
  exact (binned_probe hk hn S tag u z v hd ht hv hz cell freeze).trans (true_test hk hn S v hv)
#print axioms true_test
#print axioms binned_test
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
