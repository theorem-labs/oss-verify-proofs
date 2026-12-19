(* Subsumption for the sstate executor: a state L is covered by an invariant P under a renaming sigma of word atoms
   (atom n of P stands for the value sigma(n) over L's atoms).  ss_covers is computable; ss_covers_sound transfers
   st_okF from L under E to P under renv E sigma, which agrees with E on every atom sigma leaves alone (the
   parameters) and on all data atoms. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l.
Import ListNotations.
Open Scope Z_scope.

(* renamings *)
Definition ren := list (nat * sv).
Fixpoint ren_lookup (s : ren) (n : nat) : option sv :=
match s with [] => None | (m, v) :: t => if Nat.eqb m n then Some v else ren_lookup t n end.
Definition renv (E : env) (s : ren) : env :=
mkEnv (fun n => match ren_lookup s n with Some v => sv_denot E v | None => ew E n end) (ed E).

Definition shift (v : sv) (z : Z) : sv :=
if Z.eqb z 0 then v else
match v with
| SOff m y => SOff m (y + z)
| SLit y => SLit (y + z)
| _ => SAlu ALU_ADD v (SLit z)
end.

Fixpoint subst (s : ren) (v : sv) : sv :=
match v with
| SLit z => SLit z
| SOff n z => match ren_lookup s n with Some w => shift w z | None => SOff n z end
| SAlu op a b => SAlu op (subst s a) (subst s b)
| SAluw op a b => SAluw op (subst s a) (subst s b)
| SMd op a b => SMd op (subst s a) (subst s b)
| SMdw op a b => SMdw op (subst s a) (subst s b)
| SExt sg w a => SExt sg w (subst s a)
| SData d i n => SData d i n
| SF1 op a => SF1 op (subst s a)
| SF2 op a b => SF2 op (subst s a) (subst s b)
| SF3 op a b c => SF3 op (subst s a) (subst s b) (subst s c)
end.

Lemma bv64_canon_add : forall a z, Z_to_bv 64 (zcanon a + z) = Z_to_bv 64 (a + z).
Proof.
intros a z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, zcanon, M64.
change (bv_modulus 64) with (2 ^ 64). rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma bv64_add_mod : forall u x y, zcanon x = zcanon y -> Z_to_bv 64 (u + x) = Z_to_bv 64 (u + y).
Proof.
intros u x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. unfold zcanon, M64 in H.
change (bv_modulus 64) with (2 ^ 64).
rewrite (Z.add_mod u x), (Z.add_mod u y), H by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma shift_add_case : forall E w z, sv_denot E (SAlu ALU_ADD w (SLit z)) = Z_to_bv 64 (bv_unsigned (sv_denot E w) + z).
Proof.
intros E w z. change (sv_denot E (SAlu ALU_ADD w (SLit z))) with (sv_denot E w + Z_to_bv 64 z)%bv.
apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap.
change (bv_modulus 64) with (2 ^ 64). rewrite Zplus_mod_idemp_r. reflexivity.
Qed.

Lemma shift_denot : forall E v z, sv_denot E (shift v z) = Z_to_bv 64 (bv_unsigned (sv_denot E v) + z).
Proof.
intros E v z. unfold shift. destruct (Z.eqb z 0) eqn:Hz.
- apply Z.eqb_eq in Hz. subst z. rewrite Z.add_0_r. symmetry. apply lit_of_word.
- destruct v; try apply shift_add_case.
  + cbn [sv_denot]. rewrite unsigned_lit, bv64_canon_add. reflexivity.
  + cbn [sv_denot]. rewrite unsigned_lit, bv64_canon_add, Z.add_assoc. reflexivity.
Qed.

Lemma subst_denot : forall E s v, sv_denot (renv E s) v = sv_denot E (subst s v).
Proof.
intros E s v. induction v; cbn [subst sv_denot];
  repeat match goal with H : sv_denot (renv E s) _ = _ |- _ => rewrite H; clear H end; try reflexivity.
- cbn [ew renv]. destruct (ren_lookup s n) as [w|]; [rewrite shift_denot; reflexivity | reflexivity].
Qed.

(* equality up to the canonical form of offsets and literals *)
Definition sv_eqv (a b : sv) : bool :=
sv_eqb a b ||
match a, b with
| SOff n x, SOff m y => Nat.eqb n m && Z.eqb (zcanon x) (zcanon y)
| SLit x, SLit y => Z.eqb (zcanon x) (zcanon y)
| _, _ => false
end.

Lemma sv_eqv_sound : forall E a b, sv_eqv a b = true -> sv_denot E a = sv_denot E b.
Proof.
intros E a b H. unfold sv_eqv in H. apply orb_prop in H as [H|H]; [apply sv_eqb_denot; exact H|].
destruct a; try discriminate; destruct b; try discriminate.
- apply Z.eqb_eq in H. cbn [sv_denot]. rewrite <- (Z_to_bv64_canon z), <- (Z_to_bv64_canon z0), H. reflexivity.
- apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. subst. cbn [sv_denot].
  apply bv64_add_mod. exact H2.
Qed.

Lemma ren_none_ew : forall E s n, ren_lookup s n = None -> ew (renv E s) n = ew E n.
Proof. intros E s n H. cbn. rewrite H. reflexivity. Qed.

Definition fixedb (s : ren) (n : nat) : bool := match ren_lookup s n with None => true | Some _ => false end.
Lemma fixedb_ew : forall E s n, fixedb s n = true -> ew (renv E s) n = ew E n.
Proof. intros E s n H. unfold fixedb in H. destruct (ren_lookup s n) eqn:He; [discriminate|]. apply ren_none_ew; exact He. Qed.

(* memory *)
Definition cv_cov (s : ren) (c c' : cval) : bool :=
match c, c' with
| CVal w v, CVal w' v' => N.eqb w w' && sv_eqv (subst s v) v'
| CZero l, CZero l' => Z.eqb l l'
| CImg l, CImg l' => Z.eqb l l'
| CData d i l, CData d' i' l' => Nat.eqb d d' && Z.eqb i i' && Z.eqb l l'
| _, _ => false
end.
Definition chunk_cov (s : ren) (c c' : chunk) : bool := Z.eqb (c_off c) (c_off c') && cv_cov s (c_val c) (c_val c').
Definition base_fixed (s : ren) (b : option nat) : bool := match b with None => true | Some n => fixedb s n end.
Definition region_cov (s : ren) (r r' : region) : bool :=
obase_eqb (r_base r) (r_base r') && base_fixed s (r_base r)
&& Z.eqb (r_lo r) (r_lo r') && Z.eqb (r_hi r) (r_hi r') && Z.eqb (r_wlo r) (r_wlo r') && Z.eqb (r_whi r) (r_whi r')
&& forallb (fun c => existsb (chunk_cov s c) (r_chunks r')) (r_chunks r).
Fixpoint mem_cov (s : ren) (rs rs' : smem) : bool :=
match rs, rs' with
| [], [] => true
| r :: t, r' :: t' => region_cov s r r' && mem_cov s t t'
| _, _ => false
end.

Lemma obase_eqb_eq : forall a b, obase_eqb a b = true -> a = b.
Proof. intros [x|] [y|]; cbn; intros H; try discriminate; [apply Nat.eqb_eq in H; subst|]; reflexivity. Qed.

Lemma base_val_fixed : forall E s b, base_fixed s b = true -> base_val (renv E s) b = base_val E b.
Proof. intros E s [n|] H; cbn [base_val base_fixed] in *; [rewrite (fixedb_ew E s n H); reflexivity | reflexivity]. Qed.

Lemma region_cov_spec : forall E s r r', region_cov s r r' = true ->
  base_val (renv E s) (r_base r) = base_val E (r_base r') /\ r_lo r = r_lo r' /\ r_hi r = r_hi r'
  /\ r_wlo r = r_wlo r' /\ r_whi r = r_whi r'
  /\ (forall c, In c (r_chunks r) -> exists c', In c' (r_chunks r') /\ chunk_cov s c c' = true).
Proof.
intros E s r r' H. unfold region_cov in H. repeat rewrite andb_true_iff in H.
destruct H as ((((((Hb & Hf) & H1) & H2) & H3) & H4) & H5).
apply obase_eqb_eq in Hb. apply Z.eqb_eq in H1, H2, H3, H4.
split; [rewrite base_val_fixed by exact Hf; rewrite Hb; reflexivity|].
do 4 (split; [assumption|]).
intros c Hc. rewrite forallb_forall in H5. apply existsb_exists. exact (H5 c Hc).
Qed.

Section m.
Variable segs : list Segment.

Lemma chunk_ok_cov : forall E s m base c c', chunk_cov s c c' = true ->
  chunk_ok segs E m base c' -> chunk_ok segs (renv E s) m base c.
Proof.
intros E s m base [o cv] [o' cv'] H Hok. unfold chunk_cov in H. cbn [c_off c_val] in H.
apply andb_prop in H as [Ho Hc]. apply Z.eqb_eq in Ho. subst o'.
unfold chunk_ok in *. unfold c_len in *. cbn [c_off c_val] in *.
destruct cv, cv'; cbn [cv_cov] in Hc; try discriminate; repeat rewrite andb_true_iff in Hc.
- destruct Hc as [Hw Hv]. apply N.eqb_eq in Hw. subst w0. intros i Hi.
  destruct (Hok i Hi) as (b & Hb & Hm). exists b. split; [|exact Hm].
  cbn [cbyte] in *. rewrite subst_denot, (sv_eqv_sound E _ _ Hv). exact Hb.
- apply Z.eqb_eq in Hc. subst. intros i Hi. destruct (Hok i Hi) as (b & Hb & Hm). exists b. split; assumption.
- apply Z.eqb_eq in Hc. subst. intros i Hi. destruct (Hok i Hi) as (b & Hb & Hm). exists b. split; assumption.
- destruct Hc as ((H1 & H2) & H3). apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2, H3. subst.
  intros i Hi. destruct (Hok i Hi) as (b & Hb & Hm). exists b. split; assumption.
Qed.

Lemma region_ok_cov : forall E s m r r', region_cov s r r' = true ->
  region_ok segs E m r' -> region_ok segs (renv E s) m r.
Proof.
intros E s m r r' H (Hlo & Hhi & Hw & Hc).
destruct (region_cov_spec E s r r' H) as (Hb & H1 & H2 & H3 & H4 & H5).
unfold region_ok. rewrite Hb, H1, H2, H3, H4.
split; [exact Hlo|]. split; [exact Hhi|]. split; [exact Hw|].
apply Forall_forall. intros c Hin. destruct (H5 c Hin) as (c' & Hc' & Hcc).
eapply chunk_ok_cov; [exact Hcc|]. rewrite Forall_forall in Hc. exact (Hc c' Hc').
Qed.

Lemma all_disjoint_cov : forall E s r r' rs rs', region_cov s r r' = true -> mem_cov s rs rs' = true ->
  all_disjoint E r' rs' -> all_disjoint (renv E s) r rs.
Proof.
intros E s r r' rs. induction rs as [|q t IH]; intros rs' Hr Hm Hd; destruct rs' as [|q' t']; cbn in Hm; try discriminate.
- exact I.
- apply andb_prop in Hm as [Hq Ht]. destruct Hd as [Hd1 Hd2]. split; [|exact (IH t' Hr Ht Hd2)].
  destruct (region_cov_spec E s r r' Hr) as (Hb & H1 & H2 & _).
  destruct (region_cov_spec E s q q' Hq) as (Hb' & H1' & H2' & _).
  unfold extent_disjoint in *. rewrite Hb, H1, H2, Hb', H1', H2'. exact Hd1.
Qed.

Lemma mem_ok_cov : forall E s m rs rs', regions_wf rs = true -> mem_cov s rs rs' = true ->
  mem_ok segs E m rs' -> mem_ok segs (renv E s) m rs.
Proof.
intros E s m rs rs' Hwf Hm (_ & Hok & Hd). split; [exact Hwf|]. clear Hwf.
revert rs' Hm Hok Hd. induction rs as [|r t IH]; intros rs' Hm Hok Hd; destruct rs' as [|r' t']; cbn in Hm; try discriminate.
- split; [constructor | exact I].
- apply andb_prop in Hm as [Hr Ht]. inversion Hok as [|? ? Hr' Ht']. subst. destruct Hd as [Hd1 Hd2].
  destruct (IH t' Ht Ht' Hd2) as [IH1 IH2].
  split; [constructor; [exact (region_ok_cov E s m r r' Hr Hr') | exact IH1]|].
  split; [exact (all_disjoint_cov E s r r' t t' Hr Ht Hd1) | exact IH2].
Qed.
End m.

(* facts *)
Definition is_true_ob (o : option bool) : bool := match o with Some true => true | _ => false end.
Definition range_ok (G : facts) (v : sv) (f : afact) : bool :=
Z.eqb (af_al2 f) 0 &&
match sv_range G v with
| Some (l, h) => Z.leb (af_lo f) l &&
    (Z.leb h (af_hi f) || (Z.eqb h (af_hi f + 1) && is_true_ob (decide_cond2 G BC_NE v (SLit h))))
| None => false
end.
Definition atom_cov (s : ren) (G : facts) (a : nat * afact) : bool :=
let '(n, f) := a in
match ren_lookup s n with
| Some v => range_ok G v f
| None => match atom_lookup (f_atoms G) n with
          | Some f' => Z.leb (af_lo f) (af_lo f') && Z.leb (af_hi f') (af_hi f) && Z.eqb (af_al2 f) (af_al2 f')
          | None => false
          end
end.
Definition cond_cov (s : ren) (G : facts) (c : acond) : bool :=
is_true_ob (decide_cond2 G (ac_c c) (subst s (ac_a c)) (subst s (ac_b c))).
Definition alias_cov (s : ren) (G : facts) (p : sv * sv) : bool :=
sv_eqv (subst s (fst p)) (subst s (snd p)) || is_true_ob (decide_cond2 G BC_EQ (subst s (fst p)) (subst s (snd p))).

Lemma is_true_ob_eq : forall o, is_true_ob o = true -> o = Some true.
Proof. intros [[|]|]; cbn; congruence. Qed.

Lemma range_ok_sound : forall E G v f, facts_ok E G -> range_ok G v f = true ->
  af_lo f <= bv_unsigned (sv_denot E v) <= af_hi f /\ bv_unsigned (sv_denot E v) mod 2 ^ af_al2 f = 0 /\ 0 <= af_al2 f <= 64.
Proof.
intros E G v f HG H. unfold range_ok in H. apply andb_prop in H as [Ha H]. apply Z.eqb_eq in Ha. rewrite Ha.
split; [|split; [rewrite Z.pow_0_r; apply Z.mod_1_r | lia]].
destruct (sv_range G v) as [[l h]|] eqn:Hr; [|discriminate].
pose proof (sv_range_sound E G v l h HG Hr) as Hlh.
apply andb_prop in H as [Hl H]. apply Z.leb_le in Hl. apply orb_prop in H as [H|H].
- apply Z.leb_le in H. lia.
- apply andb_prop in H as [He Hn]. apply Z.eqb_eq in He. apply is_true_ob_eq in Hn.
  pose proof (decide_cond2_sound E G BC_NE v (SLit h) true HG Hn) as Hb. cbn [branch_taken sv_denot] in Hb.
  apply negb_true_iff, bv_eqb_false_iff in Hb.
  split; [lia|]. destruct (Z.eq_dec (bv_unsigned (sv_denot E v)) h) as [Heq|]; [|lia].
  exfalso. apply Hb. rewrite <- Heq. symmetry. apply lit_of_word.
Qed.

Lemma atoms_ok_lookup_in : forall E l, (forall n f, atom_lookup l n = Some f -> afact_ok E n f) ->
  forall n f, atom_lookup l n = Some f -> afact_ok E n f.
Proof. auto. Qed.

Lemma atoms_cov_sound : forall E s G l, facts_ok E G -> forallb (atom_cov s G) l = true -> atoms_ok (renv E s) l.
Proof.
intros E s G l HG. induction l as [|[n f] t IH]; cbn; intros H; [exact I|].
apply andb_prop in H as [Hn Ht]. split; [|exact (IH Ht)].
unfold afact_ok. cbn [ew renv].
destruct (ren_lookup s n) as [v|] eqn:Hl.
- exact (range_ok_sound E G v f HG Hn).
- destruct (atom_lookup (f_atoms G) n) as [f'|] eqn:Ha; [|discriminate].
  repeat rewrite andb_true_iff in Hn. destruct Hn as ((H1 & H2) & H3).
  apply Z.leb_le in H1, H2. apply Z.eqb_eq in H3.
  destruct HG as (HA & _). destruct (atom_lookup_ok E _ n f' HA Ha) as (Hr & Hm & Ha2).
  rewrite H3. lia.
Qed.

Lemma conds_cov_sound : forall E s G l, facts_ok E G -> forallb (cond_cov s G) l = true -> conds_ok (renv E s) l.
Proof.
intros E s G l HG. induction l as [|c t IH]; cbn; intros H; [exact I|].
apply andb_prop in H as [Hc Ht]. split; [|exact (IH Ht)].
unfold acond_ok. rewrite !subst_denot. apply is_true_ob_eq in Hc. exact (decide_cond2_sound E G _ _ _ true HG Hc).
Qed.

Lemma alias_cov_sound : forall E s G l, facts_ok E G -> forallb (alias_cov s G) l = true -> alias_ok (renv E s) l.
Proof.
intros E s G l HG. induction l as [|[a b] t IH]; cbn; intros H; [exact I|].
apply andb_prop in H as [Hc Ht]. split; [|exact (IH Ht)].
rewrite !subst_denot. unfold alias_cov in Hc. cbn [fst snd] in Hc. apply orb_prop in Hc as [Hc|Hc].
- apply sv_eqv_sound; exact Hc.
- apply is_true_ob_eq in Hc. pose proof (decide_cond2_sound E G _ _ _ true HG Hc) as Hb. cbn [branch_taken] in Hb.
  apply bv_eqb_true_iff. exact Hb.
Qed.

(* the whole state *)
Definition resv_cov (s : ren) (o o' : option sv) : bool :=
match o, o' with
| None, None => true
| Some a, Some b => sv_eqv (subst s a) b
| _, _ => false
end.
Definition lst_cov (s : ren) (l l' : list sv) : bool :=
forallb (fun i => sv_eqv (subst s (nth i l (SLit 0))) (nth i l' (SLit 0))) (seq 0 32).

Definition ss_covers (ps : list nat) (s : ren) (P L : sstate) : bool :=
let G := ss_facts L in
Z.eqb (ss_pc P) (ss_pc L) && forallb (fixedb s) ps
&& lst_cov s (ss_regs P) (ss_regs L) && lst_cov s (ss_fregs P) (ss_fregs L)
&& resv_cov s (ss_resv P) (ss_resv L)
&& regions_wf (ss_mem P) && mem_cov s (ss_mem P) (ss_mem L)
&& forallb (atom_cov s G) (f_atoms (ss_facts P)) && forallb (cond_cov s G) (f_conds (ss_facts P))
&& forallb (alias_cov s G) (f_alias (ss_facts P)).

Lemma lst_cov_nth : forall E s l l' i, lst_cov s l l' = true -> (i < 32)%nat ->
  sv_denot (renv E s) (nth i l (SLit 0)) = sv_denot E (nth i l' (SLit 0)).
Proof.
intros E s l l' i H Hi. unfold lst_cov in H. rewrite forallb_forall in H.
rewrite subst_denot. apply sv_eqv_sound. apply H. apply in_seq. lia.
Qed.

Lemma ridx_lt : forall r : reg, (ridx r < 32)%nat.
Proof. intros r. unfold ridx. pose proof (u5_range r). lia. Qed.

Section s.
Variable segs : list Segment.
Context {fx : FPState}.

Theorem ss_covers_sound : forall ps s P L E ms, ss_covers ps s P L = true -> st_okF segs E L ms ->
  st_okF segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H (Hf & Hpc & Hsv & Hrs & Hfrm & Hrom & Hr & Hm & HG).
unfold ss_covers in H. repeat rewrite andb_true_iff in H.
destruct H as (((((((((Hp & Hps) & Hrg) & Hfg) & Hrv) & Hwf) & Hmc) & Ha) & Hc) & Hal).
apply Z.eqb_eq in Hp. rewrite forallb_forall in Hps.
split; [|split; [intros p Hin; apply fixedb_ew; apply Hps; exact Hin | reflexivity]].
unfold st_okF. split; [|split; [rewrite Hp; exact Hpc|]].
{ intros r. rewrite (Hf r). unfold sfr_get. symmetry. apply lst_cov_nth; [exact Hfg | apply ridx_lt]. }
split; [exact Hsv|]. split.
{ rewrite Hrs. unfold resv_cov in Hrv. destruct (ss_resv P) as [a|], (ss_resv L) as [b|]; try discriminate; cbn.
  - rewrite subst_denot, (sv_eqv_sound E _ _ Hrv). reflexivity.
  - reflexivity. }
split; [exact Hfrm|]. split; [exact Hrom|]. split.
{ intros r. rewrite (Hr r). unfold sr_get. destruct (bv_eqb r 0); [reflexivity|].
  symmetry. apply lst_cov_nth; [exact Hrg | apply ridx_lt]. }
split; [exact (mem_ok_cov segs E s (ms_mem ms) _ _ Hwf Hmc Hm)|].
split; [exact (atoms_cov_sound E s _ _ HG Ha)|].
split; [exact (conds_cov_sound E s _ _ HG Hc) | exact (alias_cov_sound E s _ _ HG Hal)].
Qed.
End s.

(* a renaming read off the registers: an invariant register holding a bare atom (not a parameter) stands for
   the leaf's value there *)
Fixpoint mk_ren_l (ps : list nat) (pr lr : list sv) (acc : ren) : ren :=
match pr, lr with
| p :: pr', v :: lr' =>
  match p with
  | SOff n z => if Z.eqb z 0 && negb (existsb (Nat.eqb n) ps) && fixedb acc n
                then mk_ren_l ps pr' lr' ((n, v) :: acc) else mk_ren_l ps pr' lr' acc
  | _ => mk_ren_l ps pr' lr' acc
  end
| _, _ => acc
end.
Definition mk_ren (ps : list nat) (P L : sstate) : ren :=
mk_ren_l ps (ss_regs P) (ss_regs L) (mk_ren_l ps (ss_fregs P) (ss_fregs L) []).

Print Assumptions ss_covers_sound.
