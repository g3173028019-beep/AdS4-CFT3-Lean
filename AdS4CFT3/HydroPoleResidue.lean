import AdS4CFT3.HydroSimpleSource
/-! # Exact finite-k rank-one residue for two physically driven shear correlators
The source inversion is done before taking the frequency residue, and the
two independent radial current measurements are retained. A regular
counterterm cannot change the resulting rank-one matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Double
open Axial
def cp(a:ℝ)(p v:E):E:=(K a p.1/I*nu a p*upSeed a p v,K a p.1/I*upSeed a p v)
def cm(a:ℝ)(p v:E):E:=(K a p.1/I*nu a (other a p)*dnSeed a p v,K a p.1/I*dnSeed a p v)
def shape{a:ℝ}(ha:a<3)(p v:E):E:=
 (Jsrc ha p/grad ha p/gap a p*(nu a p*v.1+v.2),
 Jsrc ha p/grad ha p/gap a p*(v.1+v.2/nu a p))
lemma unpack{a:ℝ}(ha:a<3)(p v:E):
 (obs ha p v).1=(cp a p v).1*R ha p+(cm a p v).1*R ha (other a p) ∧
 (obs ha p v).2=(cp a p v).2*R ha p+(cm a p v).2*R ha (other a p):=by
 unfold obs cp cm up dn R;constructor <;> dsimp only <;> ring
lemma co{a:ℝ}(h:0<a)(p v:E)(nk:K a p.1≠0)(nuu:nu a p≠0):
 (cp a p v).1=K a p.1/gap a p*(nu a p*v.1+v.2) ∧
 (cp a p v).2=K a p.1/gap a p*(v.1+v.2/nu a p):=by
 have prod:=product h p
 have np:nu a (other a p)= -K a p.1/nu a p:=by apply (eq_div_iff nuu).mpr;rw[mul_comm,prod]
 unfold cp upSeed;rw[np];constructor <;> dsimp only <;> field_simp[nk,nuu,I_ne_zero] <;> ring
lemma raw_residue{a:ℝ}(ha:a<3){p:E}(op:ok ha p)(zero:src ha p=0)(v:E):
 Tendsto (fun s:ℂ=>(s-p.2) • obs ha (freq p s) v) (𝓝[≠]p.2) (𝓝 ((Jsrc ha p/grad ha p) • cp a p v)):=by
 obtain ⟨pl,mn⟩:=eigen_residues ha op zero
 have cc1: (fun s:ℂ=>(s-p.2)*(obs ha (freq p s) v).1)=(fun s=> (cp a p v).1*((s-p.2)*R ha (freq p s))+(cm a p v).1*((s-p.2)*R ha (other a (freq p s)))):=by
   funext s;rw[(unpack ha (freq p s) v).1];change (s-p.2)*((cp a p v).1*_+(cm a p v).1*_)=_;ring
 have cc2: (fun s:ℂ=>(s-p.2)*(obs ha (freq p s) v).2)=(fun s=> (cp a p v).2*((s-p.2)*R ha (freq p s))+(cm a p v).2*((s-p.2)*R ha (other a (freq p s)))):=by
   funext s;rw[(unpack ha (freq p s) v).2];change (s-p.2)*((cp a p v).2*_+(cm a p v).2*_)=_;ring
 apply Filter.Tendsto.prodMk_nhds
 · change Tendsto (fun s:ℂ=>(s-p.2)*(obs ha (freq p s) v).1) _ (𝓝 ((Jsrc ha p/grad ha p)*(cp a p v).1))
   rw[cc1];simpa only[mul_zero,add_zero,mul_comm (cp a p v).1 (Jsrc ha p/grad ha p)] using (pl.const_mul (cp a p v).1).add (mn.const_mul (cm a p v).1)
 · change Tendsto (fun s:ℂ=>(s-p.2)*(obs ha (freq p s) v).2) _ (𝓝 ((Jsrc ha p/grad ha p)*(cp a p v).2))
   rw[cc2];simpa only[mul_zero,add_zero,mul_comm (cp a p v).2 (Jsrc ha p/grad ha p)] using (pl.const_mul (cp a p v).2).add (mn.const_mul (cm a p v).2)
theorem rank_one_residue{a:ℝ}(h:0<a)(ha:a<3){p:E}(op:ok ha p)(zero:src ha p=0)(nk:K a p.1≠0)(v:E):
 Tendsto (fun s:ℂ=>(s-p.2) • obs ha (freq p s) v) (𝓝[≠]p.2) (𝓝 (K a p.1 • shape ha p v)):=by
 have e:=raw_residue ha op zero v
 have nuu:=op.2.2.2.2.2.1
 obtain ⟨c1,c2⟩:=co h p v nk nuu
 convert e using 2
 apply Prod.ext
 · change K a p.1*(shape ha p v).1=(Jsrc ha p/grad ha p)*(cp a p v).1;rw[c1];unfold shape;ring
 · change K a p.1*(shape ha p v).2=(Jsrc ha p/grad ha p)*(cp a p v).2;rw[c2];unfold shape;ring
lemma rank{a:ℝ}(ha:a<3){p:E}(op:ok ha p):
 (∀v:E,(shape ha p v).1=nu a p*(shape ha p v).2) ∧ shape ha p (1,-nu a p)=0 ∧ (shape ha p (1,0)).1≠0:=by
 have nz:=op.2.2.2.2.2.1;have gn:=op.2.2.2.2.1;have dg:=op.2.2.2.1;have jn:=op.2.2.2.2.2.2
 constructor
 · intro v;unfold shape;dsimp only;field_simp[nz] <;> ring
 constructor
 · apply Prod.ext <;> unfold shape <;> simp only[Prod.fst_zero,Prod.snd_zero,Prod.fst,Prod.snd] <;> field_simp[nz] <;> ring
 · change Jsrc ha p/grad ha p/gap a p*(nu a p*1+0)≠0
   rw[mul_one,add_zero];exact mul_ne_zero (div_ne_zero (div_ne_zero jn dg) gn) nz
lemma reciprocal{a:ℝ}(h:0<a)(ha:a<3)(p:E)(nk:K a p.1≠0):
 (obs ha p (1,0)).2=(obs ha p (0,1)).1:=by
 rw[(unpack ha p (1,0)).2,(unpack ha p (0,1)).1]
 have nuu:nu a p≠0:=fun z=>nk (by have t:=product h p;rw[z,zero_mul] at t;simpa using t.symm)
 have np:nu a (other a p)= -K a p.1/nu a p:=by apply (eq_div_iff nuu).mpr;rw[mul_comm,product h]
 unfold cp cm upSeed dnSeed;dsimp only;rw[np];field_simp[nk,nuu,I_ne_zero] <;> ring
end AdS4CFT3.Planar.Hydro.Double
