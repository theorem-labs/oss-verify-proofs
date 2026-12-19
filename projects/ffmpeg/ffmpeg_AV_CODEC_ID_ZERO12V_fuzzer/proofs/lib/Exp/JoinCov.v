(* Subsumption for joins: LoopCov.ss_covers with a weaker chunk test.  A chunk of the join state J is covered by any
   chunk of L that contains its bytes and agrees on them: a CVal by a CVal at the same offset (at least as wide), or by
   a CZero or a literal-zero CVal around it when it denotes 0 under the renaming; a CZero by a literal-zero CVal; a CZero, CImg or CData by a chunk of the same kind around it.  This
   lets J keep one word of a zeroed block abstract (the field a flag sets) while L still has the whole zero chunk.
   ss_covers3_sound: st_okF of L under E gives st_okF of J under renv E s. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations.
Open Scope Z_scope.

Definition chunk_cov3 (s : ren) (c c' : chunk) : bool :=
let o := c_off c in let o' := c_off c' in
if (o' <=? o) && (o + c_len c <=? o' + c_len c') then
match c_val c, c_val c' with
| CVal w v, CVal w' v' => ((o =? o') && (w <=? w')%N && sv_eqv (subst s v) v')
                          || (sv_eqv v' (SLit 0) && sv_eqv (subst s v) (SLit 0))
| CVal _ v, CZero _ => sv_eqv (subst s v) (SLit 0)
| CZero _, CZero _ => true
| CZero _, CVal _ v' => sv_eqv v' (SLit 0)
| CImg _, CImg _ => true
| CData d i _, CData d' i' _ => Nat.eqb d d' && (i =? i' + (o - o'))
| _, _ => false
end else false.
(* existsb with an explicit if, so that vm_compute stops at the first match *)
Fixpoint ex_cov3 (s : ren) (c : chunk) (cs : list chunk) : bool :=
match cs with [] => false | c' :: t => if chunk_cov3 s c c' then true else ex_cov3 s c t end.
Lemma ex_cov3_existsb : forall s c cs, ex_cov3 s c cs = existsb (chunk_cov3 s c) cs.
Proof. intros s c cs. induction cs as [|c' t IH]; cbn; [reflexivity|]. rewrite IH. destruct (chunk_cov3 s c c'); reflexivity. Qed.

Definition region_cov3 (s : ren) (r r' : region) : bool :=
obase_eqb (r_base r) (r_base r') && base_fixed s (r_base r)
&& Z.eqb (r_lo r) (r_lo r') && Z.eqb (r_hi r) (r_hi r') && Z.eqb (r_wlo r) (r_wlo r') && Z.eqb (r_whi r) (r_whi r')
&& forallb (fun c => ex_cov3 s c (r_chunks r')) (r_chunks r).
Fixpoint mem_cov3 (s : ren) (rs rs' : smem) : bool :=
match rs, rs' with
| [], [] => true
| r :: t, r' :: t' => region_cov3 s r r' && mem_cov3 s t t'
| _, _ => false
end.

Lemma region_cov3_spec : forall E s r r', region_cov3 s r r' = true ->
  base_val (renv E s) (r_base r) = base_val E (r_base r') /\ r_lo r = r_lo r' /\ r_hi r = r_hi r'
  /\ r_wlo r = r_wlo r' /\ r_whi r = r_whi r'
  /\ (forall c, In c (r_chunks r) -> exists c', In c' (r_chunks r') /\ chunk_cov3 s c c' = true).
Proof.
intros E s r r' H. unfold region_cov3 in H. repeat rewrite andb_true_iff in H.
destruct H as ((((((Hb & Hf) & H1) & H2) & H3) & H4) & H5).
apply obase_eqb_eq in Hb. apply Z.eqb_eq in H1, H2, H3, H4.
split; [rewrite base_val_fixed by exact Hf; rewrite Hb; reflexivity|].
do 4 (split; [assumption|]).
intros c Hc. rewrite forallb_forall in H5. apply existsb_exists. rewrite <- ex_cov3_existsb. exact (H5 c Hc).
Qed.

Lemma byte_of_word_zero : forall E i, byte_of_word (sv_denot E (SLit 0)) i = Z_to_bv 8 0.
Proof. intros E i. unfold byte_of_word. cbn [sv_denot]. rewrite unsigned_lit. change (zcanon 0) with 0. rewrite Z.shiftr_0_l. reflexivity. Qed.

Section m.
Variable segs : list Segment.

Lemma chunk_ok_cov3 : forall E s m base c c', chunk_cov3 s c c' = true ->
  chunk_ok segs E m base c' -> chunk_ok segs (renv E s) m base c.
Proof.
intros E s m base [o cv] [o' cv'] H Hok. unfold chunk_cov3 in H. cbn [c_off c_val] in H.
destruct ((o' <=? o) && _) eqn:Hr; [| discriminate H]. rename H into Hc.
apply andb_prop in Hr as [Ho1 Ho2]. apply Z.leb_le in Ho1, Ho2.
unfold chunk_ok in *. cbn [c_off c_val] in *. unfold c_len in Ho2, Hok |- *. cbn [c_val] in Ho2, Hok |- *.
intros i Hi.
assert (Hi' : 0 <= o - o' + i < cv_len cv') by lia.
destruct (Hok (o - o' + i) Hi') as (b & Hb & Hm).
exists b. split; [| replace (base + o + i) with (base + o' + (o - o' + i)) by lia; exact Hm].
destruct cv, cv'; cbv beta iota in Hc; try discriminate; repeat rewrite andb_true_iff in Hc; cbn [cbyte] in *.
- apply orb_prop in Hc as [Hc|Hc]; repeat rewrite andb_true_iff in Hc.
  + destruct Hc as ((Hoo & Hw) & Hv). apply Z.eqb_eq in Hoo. subst o'.
    replace (o - o + i) with i in Hb by lia.
    rewrite subst_denot, (sv_eqv_sound E _ _ Hv). exact Hb.
  + destruct Hc as [H0 Hv]. rewrite (sv_eqv_sound E _ _ H0), byte_of_word_zero in Hb.
    rewrite subst_denot, (sv_eqv_sound E _ _ Hv), byte_of_word_zero. exact Hb.
- rewrite subst_denot, (sv_eqv_sound E _ _ Hc), byte_of_word_zero. exact Hb.
- rewrite (sv_eqv_sound E _ _ Hc), byte_of_word_zero in Hb. exact Hb.
- exact Hb.
- replace (base + o + i) with (base + o' + (o - o' + i)) by lia. exact Hb.
- destruct Hc as [Hd Hs]. apply Nat.eqb_eq in Hd. apply Z.eqb_eq in Hs. subst.
  cbn [renv ed]. rewrite <- Z.add_assoc. exact Hb.
Qed.

Lemma region_ok_cov3 : forall E s m r r', region_cov3 s r r' = true ->
  region_ok segs E m r' -> region_ok segs (renv E s) m r.
Proof.
intros E s m r r' H (Hlo & Hhi & Hw & Hc).
destruct (region_cov3_spec E s r r' H) as (Hb & H1 & H2 & H3 & H4 & H5).
unfold region_ok. rewrite Hb, H1, H2, H3, H4.
split; [exact Hlo|]. split; [exact Hhi|]. split; [exact Hw|].
apply Forall_forall. intros c Hin. destruct (H5 c Hin) as (c' & Hc' & Hcc).
eapply chunk_ok_cov3; [exact Hcc|]. rewrite Forall_forall in Hc. exact (Hc c' Hc').
Qed.

Lemma all_disjoint_cov3 : forall E s r r' rs rs', region_cov3 s r r' = true -> mem_cov3 s rs rs' = true ->
  all_disjoint E r' rs' -> all_disjoint (renv E s) r rs.
Proof.
intros E s r r' rs. induction rs as [|q t IH]; intros rs' Hr Hm Hd; destruct rs' as [|q' t']; cbn in Hm; try discriminate.
- exact I.
- apply andb_prop in Hm as [Hq Ht]. destruct Hd as [Hd1 Hd2]. split; [|exact (IH t' Hr Ht Hd2)].
  destruct (region_cov3_spec E s r r' Hr) as (Hb & H1 & H2 & _).
  destruct (region_cov3_spec E s q q' Hq) as (Hb' & H1' & H2' & _).
  unfold extent_disjoint in *. rewrite Hb, H1, H2, Hb', H1', H2'. exact Hd1.
Qed.

Lemma mem_ok_cov3 : forall E s m rs rs', regions_wf rs = true -> mem_cov3 s rs rs' = true ->
  mem_ok segs E m rs' -> mem_ok segs (renv E s) m rs.
Proof.
intros E s m rs rs' Hwf Hm (_ & Hok & Hd). split; [exact Hwf|]. clear Hwf.
revert rs' Hm Hok Hd. induction rs as [|r t IH]; intros rs' Hm Hok Hd; destruct rs' as [|r' t']; cbn in Hm; try discriminate.
- split; [constructor | exact I].
- apply andb_prop in Hm as [Hr Ht]. inversion Hok as [|? ? Hr' Ht']. subst. destruct Hd as [Hd1 Hd2].
  destruct (IH t' Ht Ht' Hd2) as [IH1 IH2].
  split; [constructor; [exact (region_ok_cov3 E s m r r' Hr Hr') | exact IH1]|].
  split; [exact (all_disjoint_cov3 E s r r' t t' Hr Ht Hd1) | exact IH2].
Qed.
End m.

Definition ss_covers3 (ps : list nat) (s : ren) (P L : sstate) : bool :=
let G := ss_facts L in
Z.eqb (ss_pc P) (ss_pc L) && forallb (fixedb s) ps
&& lst_cov s (ss_regs P) (ss_regs L) && lst_cov s (ss_fregs P) (ss_fregs L)
&& resv_cov s (ss_resv P) (ss_resv L)
&& regions_wf (ss_mem P) && mem_cov3 s (ss_mem P) (ss_mem L)
&& forallb (atom_cov s G) (f_atoms (ss_facts P)) && forallb (cond_cov s G) (f_conds (ss_facts P))
&& forallb (alias_cov s G) (f_alias (ss_facts P)).

Section s.
Variable segs : list Segment.
Context {fx : FPState}.

Theorem ss_covers3_sound : forall ps s P L E ms, ss_covers3 ps s P L = true -> st_okF segs E L ms ->
  st_okF segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros ps s P L E ms H (Hf & Hpc & Hsv & Hrs & Hfrm & Hrom & Hr & Hm & HG).
unfold ss_covers3 in H. repeat rewrite andb_true_iff in H.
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
split; [exact (mem_ok_cov3 segs E s (ms_mem ms) _ _ Hwf Hmc Hm)|].
split; [exact (atoms_cov_sound E s _ _ HG Ha)|].
split; [exact (conds_cov_sound E s _ _ HG Hc) | exact (alias_cov_sound E s _ _ HG Hal)].
Qed.
End s.

Print Assumptions ss_covers3_sound.
