import AdS4CFT3.TwistedFlavorVanishingGramSlack
import AdS4CFT3.TwistedFlavorHandleProfileSampling
import AdS4CFT3.TwistedFlavorActualOccupancy
/-! # Sharp finite-rank microscopic reference and growing-bin occupancy
The actual histogram need not be replaced by its sup bound. Its exact
quadratic reference, evaluated on the original root positions, sandwiches
the complete (untagged) compact pair transform. On the same growing grid
the one-body histogram deviates from the nonuniform saddle in squared
density by O(1/M), not just weakly or at fixed resolution.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

theorem true_gram_reference {N M k:ℕ} {p:Region} {η T R:ℝ} (ha:0<p.α) (hb:0<p.β)
    (hk:0<k) (hm:0<M) (hn:0<N) (h:Independent.allowed p η)
    {w:Point N} (S:Baryonic.State p (levelTime k hk) η w) (ht:1≤T) (rp:0<R) (rt:R≤T)
    (dp:0<step (sortedD p η) k M) (C:Tags (sortedD p η) k M) :
    let D:=sortedD p η; let δ:=step D k M; let q:=occTag D k dp w
    let excess:=fullGram w R-histSquare q δ T*probeMoment R
    0≤excess ∧ gramRate p R*excess≤gramSlack k p η w M T := by
  intro D δ q excess
  have H:D.positive:=sorted_pos h;have ord:=sorted_order p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  let x:=position w;let a:=start D k;let u:=base (M:=M) a δ
  let v:=frozen D k x q C.c;let z:=fun j=>phaseLevel D k (C.c j)
  have cell (j:Fin M) (i:Fin N) (hi:i∈binFiber q (some j)) : x i∈Ico (u j) (u j+δ):=
    idx_inside dp ((mem_filter.mp hi).2)
  have close (j:Fin M) (i:Fin N) (hi:i∈binFiber q (some j)) : x i∈Icc (u j) (u j+δ):=
    ⟨(cell j i hi).1,(cell j i hi).2.le⟩
  have near (j:Fin M) (i:Fin N) (hi:i∈binFiber q (some j)) : |C.c j-x i|≤δ:=by
    apply abs_le.mpr;constructor <;>linarith [(cell j i hi).1,(cell j i hi).2,(C.mem j).1,(C.mem j).2]
  have out (i:Fin N) (hi:i∈binFiber q none):rhoLevel D k (x i)=0:=by
    apply outside_zero H ord kp
    have e:=idx_outside (M:=M) (a:=a) (t:=x i) dp ((mem_filter.mp hi).2)
    change x i<start D k ∨ start D k+(M:ℝ)*step D k M≤x i at e
    simpa only [step_end hm] using e
  have tp:0≤T:=by linarith
  have ep:0≤err T:=by unfold err;positivity [Vbound_nonneg]
  have sc:=div_nonneg (show 0≤T by linarith) (sqrt_nonneg (N:ℝ))
  have low:=sampled_lower H ord kp hn dp (le_add_of_nonneg_right sc) ep x q C.c near out C.cost
  have up:=physical_binned_gram ha hb hk hn S q u z v dp ht rp rt
    (frozen_volt H kp x q C.c) (fun j=>(level_point H kp _).angle) close
    (fun j _ hi=>frozen_in D k x q C.c hi)
  refine ⟨sub_nonneg.mpr (hist_probe_ref hn w q u dp rp rt close),?_⟩
  have id:(δ+T/sqrt N)/δ*(μk D k/3)=μk D k/3+(T/sqrt N)/δ*(μk D k/3):=by
    rw [add_div,div_self dp.ne'];ring
  rw [id] at low
  change μk D k-(k:ℝ)*δ*max D.c D.a-_-_≤(k:ℝ)*(∑i,x i*v i)/(N:ℝ)+
    ∑j,binMass q j^2/(δ+T/sqrt N)*(P D (z j)-err T) at low
  change _ ≤ vacuumValue k p η w-2*μk D k/3+(k:ℝ)*δ*max D.c D.a+_+_
  change _+_+gramRate p R*excess≤_ at up
  dsimp only [x] at low;linarith only [low,up]

def strictP (D:Charges) : ℝ := min (P D (-D.c)) (P D D.a)

theorem strictP_pos {D:Charges} (H:D.positive) (ab:D.a<D.b) (cd:D.c<D.d) :
    0<strictP D := by
  have c:(0:ℝ)≤D.a+D.c:=add_nonneg H.1.le H.2.2.1.le
  have v:(-D.c)≤D.a:=by linarith
  exact lt_min (strict_bulk_coercivity H ab cd (show volt D (-D.c) from ⟨le_rfl,v⟩))
    (strict_bulk_coercivity H ab cd (show volt D D.a from ⟨v,le_rfl⟩))

def sqDensityLoss {M:ℕ} (δ:ℝ) (u v:Fin M→ℝ) := ∑j,(u j-δ*v j)^2/δ

def densityBudget (D:Charges) (k:ℝ) := quantitativeGridCap D k+pcap D/(gridWidth D k)^2

theorem growing_occupancy_loss {N M k:ℕ} {p:Region} {η:ℝ}
    (hk:0<k) (hm:0<M) (hn:0<N) (h:Independent.allowed p η)
    {w:Point N} (S:Baryonic.State p (levelTime k hk) η w) (dom:(M:ℝ)^5≤sqrt N)
    (dp:0<step (sortedD p η) k M) (C:Tags (sortedD p η) k M) :
    let D:=sortedD p η; let δ:=step D k M; let ν:=binMass (occTag D k dp w)
    (M:ℝ)*strictP D*sqDensityLoss δ ν (fun j=>rhoLevel D k (C.c j))≤densityBudget D k := by
  intro D δ ν
  let m:ℝ:=M;let W:=gridWidth D k;let d:=sqrt N;let sc:=m/d
  have H:D.positive:=sorted_pos h;have ord:=sorted_order p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have wp:0<W:=sub_pos.mpr (start_lt_stop H ord kp)
  have mp:0<m:=by change 0<(M:ℝ);exact_mod_cast hm
  have dp':0<d:=sqrt_pos.mpr (by exact_mod_cast hn)
  have pp:0≤pcap D:=by
    have c:0≤max D.c D.a:=H.1.le.trans (le_max_right ..)
    unfold pcap;positivity
  have below (j:Fin M) : strictP D*((ν j-δ*rhoLevel D k (C.c j))^2/δ)≤
      defect D k δ (C.c j) (ν j) := by
    have b:=mul_le_mul_of_nonneg_right (P_floor H ord (level_point H kp (C.c j)).angle)
      (div_nonneg (sq_nonneg (ν j-δ*rhoLevel D k (C.c j))) dp.le)
    apply b.trans_eq;unfold defect;ring
  have loss:=sum_le_sum (s:=univ) (fun j _=>below j)
  rw [←mul_sum] at loss
  have occ:=genuine_occupancy_lower hk hm hn h S (T:=m)
    (show 1≤m by change 1≤(M:ℝ);exact_mod_cast hm) C dp
  have raw:occCost D k dp C w≤gramSlack k p η w M m+sc*(m*pcap D/δ^2):=by
    change 2*μk D k/3+occCost D k dp C w≤vacuumValue k p η w+(k:ℝ)*δ*max D.c D.a+
      sc*(μk D k/(3*δ)+m*pcap D/δ^2)+m*(err m/δ) at occ
    change _≤vacuumValue k p η w-2*μk D k/3+(k:ℝ)*δ*max D.c D.a+
      sc/δ*(μk D k/3)+m*(err m/δ)+_
    have ratio:sc*(μk D k/(3*δ))=sc/δ*(μk D k/3):=by ring
    rw [mul_add,ratio] at occ
    linarith only [occ]
  have A:=mul_le_mul_of_nonneg_left (loss.trans raw) mp.le
  have id:m*(sc*(m*pcap D/δ^2))=m^5/d*(pcap D/W^2):=by
    change m*(m/d*(m*pcap D/(W/m)^2))=_
    field_simp [wp.ne',mp.ne',dp'.ne'] <;>ring
  have Z:=mul_le_of_le_one_left (div_nonneg pp (sq_nonneg W)) ((div_le_one dp').mpr dom)
  rw [←id] at Z
  have U:=growing_mesh_slack hk hm hn h S dom
  change m*(strictP D*sqDensityLoss δ ν (fun j=>rhoLevel D k (C.c j)))≤_ at A
  change _≤quantitativeGridCap D k+pcap D/W^2
  linarith only [A,Z,U]

#print axioms true_gram_reference
#print axioms growing_occupancy_loss
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
