(* SPDX-License-Identifier: MIT *)
(** * GzM.MRead — the model side's read half: the read-side gz API on GSt

    The harness always reads an empty file (its mkstemp truncates, [MHandle.h_file] keeps [rd_emptyb]), so every
    read the gz layer makes returns 0: gz_look allocates [in] / [out] and inflate's state on first use, then finds
    the end of the file, and no read handle ever leaves LOOK.
    - [g_sys_read_spec_s]: [MFile.g_sys_read_spec] with the state after it ([GzSt.read_ghost]);
    - [read_ghost_facts]: that read re-inserts the fd's entry on the same, still empty file ([MApiS.gmove]);
    - [seek_cur0]: lseek(fd, 0, SEEK_CUR) on the fd of [MHandle.h_file] keeps its file facts;
    - [gz_avail_m], [gz_look_m]: gz_avail and gz_look on a read handle;
    - [g_sys_close_open]: close on an open fd removes its entry;
    - [gz_look_rd], [gz_fetch_rd], [skip_pending_rd], [gz_read_rd]: the read path on [rd_at] (the handle's blocks,
      its fd on the empty file, the ghost moved only there); the loops end within three rounds ([GFUEL]);
    - the rows ([MApiS]): [gzclearerr_m], [gzoffset_m], [gzdirect_m], [gzbuffer_m], [gzgetc_m], [gzungetc_m],
      gzclose's read arm [gzclose_r_m] ([gzclose_r_s]), and [gzread_m] / [gzfread_m] / [gzgets_m] for the sizes the
      harness passes (a C int; gzfread_stmt's sizes; [len >= 0]): beyond them gzread and gzfread set
      Z_STREAM_ERROR, which [er_api] forbids, and a negative [k] breaks [gz_step] on the paths that keep the handle;
      [gzread_row] / [gzfread_row] / [gzgets_row] are MApiS's rows with those premises;
    - [gzseek_m]: a read handle seeks forward by skipping and back
      by gzrewind then skipping, a write handle forward as a pending skip of zeros; it also takes [OB_SEEK2]
      (obound counts a pending seek's zeros).
    The rows take [MApiS.ob_laws] ([obound] / [wcost]), [GFUEL] (as the write side states it) and
    inflateInit2 / inflateEnd at [own_k] ([I_INIT_K], [I_END_K]: MStream's proofs with the [own_k] allocator specs),
    discharged at the instance with the rest of the rows. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MDriver MFile MApi MApiS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadContracts PAvail PLook PRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require LookKit14.   (* zlib 1.4: gz_look's inflateReset arm *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require MLib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The read at the end of an empty file                                      *)
(* ------------------------------------------------------------------------- *)

(** [MFile.g_sys_read_spec], with the state after it. *)
Lemma g_sys_read_spec_s : forall X fd n s0,
  mspec (fun s mo => s = s0 /\ own_g X s mo /\ fd_rangeb fd = true /\ 0 < n <= 0x7ffff000 /\ rd_emptyb s fd = true
                     (* off lps's -EINVAL position *)
                     /\ rd_posb s fd n = true)
        (g_sys_read fd n) (fun r s mo => own_g X s mo /\ r = (0, []) /\ s = read_ghost fd s0).
Proof.
  intros X fd n s0. unfold g_sys_read.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo1 [-> (-> & Ho & Hr & Hn & He & Hpb)].
  assert (Hc : fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s0 fd = true).
  { rewrite Hr, He. replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (n <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc.
  unfold rd_emptyb, gfd in He.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hg; [|discriminate].
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pid pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate.
  destruct (fs_lookup (gs_fs s0) p0) as [[|b d]|] eqn:Hfs; try discriminate.
  unfold rd_posb, gfd in Hpb. rewrite Hg in Hpb. apply negb_true_iff in Hpb.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  set (e' := FdFile p0 (off0 + len_word (@nil byte))%bv).
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ mo = mo1).
  { unfold pick_z. eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H. }
  intros B.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0)) (gs_p s0) mo).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd B n mo1 rsp mo' evs ltac:(lia) Hst) as (_ & a & Hdec & Ha).
    assert (Hlk : fd_lookup (m_fds mo1) (wz fd) = Some (FdFile p0 off0)) by (rewrite EF; exact Hg).
    destruct a as [err|bs].
    - exfalso. destruct Ha as (_ & [(_ & H)|[(_ & H)|[(_ & q & o & [H|H])|(_ & q & o & H & Hq)]]]);
        rewrite Hlk in H; try discriminate H.
      injection H as <- <-. rewrite Hpb in Hq. discriminate Hq.
    - destruct Ha as (q & o & data & Hlk' & Hfs' & Hbs & Emo).
      rewrite Hlk in Hlk'. injection Hlk' as <- <-.
      rewrite EFS, Hfs in Hfs'. injection Hfs' as <-.
      rewrite mf_file_read_nil in Hbs. subst bs.
      exists tt. split; [unfold dec_eof; rewrite Hdec; reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact I| subst mo'; reflexivity| |].
      + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
      + subst mo'. cbn [m_fs with_fds]. exact EFS. }
  intros u. eapply mspec_bind with (Q1 := fun _ s mo => own_g X s mo /\ s = read_ghost fd s0).
  { apply mspec_upd'. intros s mo [-> H]. unfold own_g, read_ghost. rewrite Hg. cbn [gs_p gs_fds gs_fs set_ghost].
    split; [exact H| reflexivity]. }
  intros u'. apply mspec_ret. intros s mo [H E]. split; [exact H|]. split; [reflexivity| exact E].
Qed.

(** That read moves the ghost as [gmove] allows: the fd's entry re-inserted on the same file, still empty. *)
Lemma read_ghost_facts : forall s fd p, rd_emptyb s fd = true -> fd_on s fd p ->
  rd_emptyb (read_ghost fd s) fd = true /\ fd_on (read_ghost fd s) fd p /\ gmove fd p s (read_ghost fd s)
  /\ gs_fs (read_ghost fd s) = gs_fs s /\ gs_p (read_ghost fd s) = gs_p s.
Proof.
  intros s fd p H (e & He & Hp). unfold rd_emptyb in H. rewrite He in H.
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate.
  cbn [fe_file option_map fst] in Hp. injection Hp as <-.
  unfold read_ghost. unfold gfd in He. rewrite He.
  set (e' := FdFile p0 (off0 + len_word (@nil byte))%bv).
  cbn [set_ghost gs_fds gs_fs gs_p].
  split; [| split; [| split; [| split]]].
  - unfold rd_emptyb, gfd. cbn [gs_fds gs_fs]. rewrite md_lookup_insert_same. exact H.
  - exists e'. split; [unfold gfd; cbn [gs_fds]; apply md_lookup_insert_same| reflexivity].
  - split; [left; exists e'; split; reflexivity| left; reflexivity].
  - reflexivity.
  - reflexivity.
Qed.

(** A state with [s0]'s ghost keeps [s0]'s facts about the fd. *)
Lemma ghost_same_facts : forall s0 s fd p, gs_fds s = gs_fds s0 -> gs_fs s = gs_fs s0 ->
  rd_emptyb s0 fd = true -> fd_on s0 fd p -> rd_emptyb s fd = true /\ fd_on s fd p /\ gmove fd p s0 s.
Proof.
  intros s0 s fd p E1 E2 He Hon. unfold rd_emptyb, fd_on, gfd in *. rewrite E1, E2.
  split; [exact He|]. split; [exact Hon|]. split; [right; exact E1| left; exact E2].
Qed.

(** the read fd's offset stays below 2^62 ([MHandle.rd_offb]). The read at the end of
    the empty file moves it by 0; a state with the same fds keeps it; and below 2^62 a read of at most 0x7ffff000
    bytes is off lps's -EINVAL position ([MFile.rd_posb]). *)
Lemma offb_read_ghost : forall s fd, rd_offb s fd = true -> rd_offb (read_ghost fd s) fd = true.
Proof.
  intros s fd H. unfold read_ghost. cbv zeta.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|] eqn:He; [| exact H].
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try exact H.
  unfold rd_offb, gfd in *. rewrite He in H. cbv beta iota in H.
  cbn [set_ghost gs_fds]. rewrite md_lookup_insert_same. cbv beta iota.
  apply Z.ltb_lt in H. apply Z.ltb_lt. pose proof (bv_unsigned_in_range 64 off0) as R. unfold bv_modulus in R.
  rewrite GzGhost.unsigned_add_len; cbn [length Z.of_nat]; lia.
Qed.

Lemma offb_same : forall s0 s fd, gs_fds s = gs_fds s0 -> rd_offb s0 fd = true -> rd_offb s fd = true.
Proof. intros s0 s fd E H. unfold rd_offb, gfd in *. rewrite E. exact H. Qed.

Lemma posb_of_offb : forall s fd n, rd_offb s fd = true -> 0 <= n <= 0x7ffff000 -> rd_posb s fd n = true.
Proof.
  intros s fd n H Hn. unfold rd_posb, rd_offb in *. destruct (gfd s fd) as [e|]; [| reflexivity].
  destruct e; try reflexivity. apply Z.ltb_lt in H. unfold rw_pos_einvalb. apply negb_true_iff, Z.ltb_ge. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* lseek(fd, 0, SEEK_CUR)                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma lseek_base_cur : forall cur len, lseek_base (Z_to_bv 64 SEEK_CUR) cur len = Some cur.
Proof. intros cur len. reflexivity. Qed.

Lemma lseek_dest_0 : forall cur, lseek_dest cur (Z_to_bv 64 0) = if bv_unsigned cur <? 2 ^ 63 then Some cur else None.
Proof.
  intros cur. unfold lseek_dest. cbv zeta.
  replace (bv_signed (Z_to_bv 64 0)) with 0 by reflexivity. rewrite Z.add_0_r.
  pose proof (bv_unsigned_in_range 64 cur) as Hc.
  replace (0 <=? bv_unsigned cur) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** lps's answer to lseek(fd, 0, SEEK_CUR) on a fd of a file: an error, or the entry where it was. *)
Lemma seek_cur0_ans : forall s fd e p, gfd s fd = Some e -> option_map fst (fe_file e) = Some p ->
  (exists data, fs_lookup (gs_fs s) p = Some data) ->
  (exists e', seek_ghost s fd 0 SEEK_CUR = SkErr e') \/ exists r, seek_ghost s fd 0 SEEK_CUR = SkTo r e.
Proof.
  intros s fd e p He Hp (data & Hd). unfold seek_ghost. rewrite He.
  destruct (fe_file e) as [[p' cur]|] eqn:Ef; [| discriminate Hp]. cbn [option_map fst] in Hp. injection Hp as ->.
  rewrite Hd, lseek_base_cur. cbv iota. rewrite lseek_dest_0.
  destruct (bv_unsigned cur <? 2 ^ 63); cbv iota; [right; exists cur; f_equal| left; eexists; reflexivity].
  destruct e; cbn [fe_file] in Ef; try discriminate Ef; injection Ef as -> ->; reflexivity.
Qed.

(** lseek(fd, 0, SEEK_CUR) on the fd of [MHandle.h_file] (a read fd of an empty file, or a proper write fd): lps
    answers, and the fd's entry stays on its file with [rd_emptyb], [wr_roomb] and [flen] as they were. *)
Lemma seek_cur0 : forall s fd p, fd_rangeb fd = true -> fd_on s fd p ->
  (rd_emptyb s fd = true \/ wr_roomb s fd 0 = true) ->
  lseek_okb s fd 0 SEEK_CUR = true
  /\ forall v s', lseek_res_g s fd 0 SEEK_CUR v s' ->
       gmove fd p s s' /\ fd_on s' fd p /\ (rd_emptyb s fd = true -> rd_emptyb s' fd = true)
       /\ (wr_roomb s fd 0 = true -> wr_roomb s' fd 0 = true) /\ flen s' fd = flen s fd
       /\ (rd_offb s fd = true -> rd_offb s' fd = true).
Proof.
  intros s fd p Hr (e & He & Hp) Hrw.
  assert (Hd : exists data, fs_lookup (gs_fs s) p = Some data).
  { destruct (fs_lookup (gs_fs s) p) as [data|] eqn:Hfs; [exists data; reflexivity| exfalso].
    unfold rd_emptyb, wr_roomb in Hrw. rewrite He in Hrw.
    destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_];
      cbn [fe_file option_map fst] in Hp; try discriminate Hp; injection Hp as ->; try rewrite Hfs in Hrw;
      destruct Hrw as [H|H]; cbn in H; discriminate H. }
  destruct (seek_cur0_ans s fd e p He Hp Hd) as [(e' & Ek)|(r & Ek)].
  - unfold lseek_okb, lseek_res_g. rewrite Ek, Hr. split; [reflexivity|].
    intros v s' (_ & ->). split; [apply gmove_refl|]. split; [exists e; split; [exact He| exact Hp]|].
    split; [intros H; exact H|]. split; [intros H; exact H|]. split; [reflexivity| intros H; exact H].
  - assert (Hg' : gfd (set_ghost (fd_insert (gs_fds s) (wz fd) e) (gs_fs s) s) fd = gfd s fd)
      by (rewrite gfd_set_ghost, md_lookup_insert_same; symmetry; exact He).
    assert (Hw' : wr_roomb s fd 0 = true -> wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e) (gs_fs s) s) fd 0 = true).
    { intros Hw. unfold wr_roomb in Hw |- *. rewrite Hg'. rewrite He in Hw |- *.
      destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; cbn [set_ghost gs_fs gs_fds] in Hw |- *;
        try exact Hw; destruct (fs_lookup (gs_fs s) p0); try exact Hw;
        apply andb_true_iff in Hw as (Hw & Ho); rewrite Hw; cbn [andb]; apply only_fd_insert_same; exact Ho. }
    unfold lseek_okb, lseek_res_g. rewrite Ek, Hr. cbn [andb].
    split.
    { destruct Hrw as [Hrd|Hw].
      - unfold rd_emptyb in Hrd. unfold is_wfd. rewrite He in Hrd |- *.
        destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate Hrd; reflexivity.
      - rewrite (Hw' Hw). apply orb_true_r. }
    intros v s' (_ & ->).
    split; [split; [left; exists e; split; [exact Hp| reflexivity]| left; reflexivity]|].
    split; [exists e; split; [rewrite Hg'; exact He| exact Hp]|].
    split; [intros Hrd; unfold rd_emptyb in *; rewrite Hg'; exact Hrd|].
    split; [exact Hw'|].
    split; [unfold flen; rewrite Hg'; reflexivity| intros Hof; unfold rd_offb in *; rewrite Hg'; exact Hof].
Qed.

(** close on an open fd in open's range: lps closes it, so the ghost loses the fd's entry ([GzSt.close_ghost]). *)
Lemma g_sys_close_open : forall X fd s0 e, fd_rangeb fd = true -> gfd s0 fd = Some e ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_close fd)
        (fun r s mo => own_g X s mo /\ s = close_ghost fd s0).
Proof.
  intros X fd s0 e Hr He. unfold g_sys_close. cbv zeta.
  assert (Hn : (fd =? -1) = false).
  { apply Z.eqb_neq. pose proof Hr as Hr'. unfold fd_rangeb in Hr'. apply andb_true_iff in Hr' as [H1 _].
    apply Z.leb_le in H1. lia. }
  rewrite Hn, Hr. cbn [orb].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = 0
                                  /\ OWN X (Gg (fd_remove (gs_fds s) (wz fd)) (gs_fs s)) (gs_p s) mo).
  - apply mspec_sys. intros s mo [Es Ho]. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    assert (Hlk : fd_lookup (m_fds mo) (wz fd) = Some e) by (rewrite EF, Es; exact He).
    pose proof Hst as (_ & _ & H). rewrite Hlk in H. destruct H as [-> Emo].
    exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [exact Es|]. split; [reflexivity|].
    eapply own_g_node; [exact Ho| exact Hst| exact I| subst mo'; reflexivity| |].
    + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
    + subst mo'. cbn [m_fs with_fds]. exact EFS.
  - intros v. apply mspec_pointwise. intros s mo (Es & -> & H).
    replace (0 =? 0) with true by reflexivity.
    eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = close_ghost fd s0).
    + apply mspec_upd'. intros s' mo' [-> ->]. split; [| rewrite Es; reflexivity].
      unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
    + intros u. apply mspec_ret. intros s' mo' H'. exact H'.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_avail on a read handle                                                 *)
(* ------------------------------------------------------------------------- *)

Section Read.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).

(** What the read path carries along: the handle's blocks owned, its fd on the empty file [p], the ghost moved
    only there since [s0]. *)
Definition rd_at (Y : list bptr) (g : G) (p : path) (s0 : GSt) : @assn GSt :=
  fun s mo => own_g (hblk (Some g) ++ Y) s mo /\ rd_emptyb s (g_fd g) = true /\ fd_on s (g_fd g) p
              /\ gmove (g_fd g) p s0 s
              (* the fd's offset below 2^62 ([MHandle.rd_offb]) *)
              /\ rd_offb s (g_fd g) = true.

Lemma rd_at_same : forall Y g g' p s0 s mo, hblk (Some g') = hblk (Some g) -> g_fd g' = g_fd g ->
  rd_at Y g p s0 s mo -> rd_at Y g' p s0 s mo.
Proof. intros Y g g' p s0 s mo E1 E2 (H1 & H2 & H3 & H4 & H5). unfold rd_at. rewrite E1, E2. auto. Qed.

(** The handle after a read at the end of the file. *)
Lemma hblk_pa_after : forall g : G, hblk (Some (GzR.PAvail.pa_after g)) = hblk (Some g).
Proof. intros g. rewrite !hblk_eq. reflexivity. Qed.

(** gz_avail on a read handle with buffers: -1 (a fatal error already), 0 at the end of the file, or the read
    of 0 bytes. *)
Lemma gz_avail_m : forall Y (g : G) p s0, (1 <= gfuel)%nat ->
  g_mode g = GZ_READ -> er_api g -> g_size g <> 0 -> fd_rangeb (g_fd g) = true ->
  mspec (rd_at Y g p s0) (gz_avail gops gfuel g)
        (fun r s mo => (snd r = -1 /\ fst r = g /\ g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR /\ rd_at Y g p s0 s mo)
                       \/ (snd r = 0 /\ fst r = g /\ g_eof g <> 0 /\ rd_at Y g p s0 s mo)
                       \/ (snd r = 0 /\ fst r = GzR.PAvail.pa_after g /\ rd_at Y g p s0 s mo)).
Proof.
  intros Y g p s0 Hf Hm Her Hsz Hfd. pose proof (Her Hm) as (_ & _ & Hain & _ & _ & Hs & Hw & _).
  unfold gz_avail. cbn [gbind gret gzops].
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Eerr.
  { apply negb_true_iff, orb_false_iff in Eerr as (E1 & E2). apply Z.eqb_neq in E1, E2.
    apply mspec_ret. intros s mo H. left. auto. }
  destruct (negb (g_eof g =? 0)) eqn:Ee.
  { apply mspec_ret. intros s mo H. right. left. split; [reflexivity|]. split; [reflexivity|].
    split; [apply negb_true_iff, Z.eqb_neq in Ee; exact Ee| exact H]. }
  cbv zeta. rewrite Hain. cbn [negb Z.eqb].
  destruct gfuel as [|n]; [lia|]. unfold gz_load. cbn [gz_load_loop gbind gret gzops].
  replace (Z.min (g_size g - 0 - zlen (@nil Z)) GZ_MAXPUT) with (g_size g)
    by (unfold GZ_MAXPUT, zlen; cbn [length Z.of_nat]; destruct Hs as [Hs|Hs]; [contradiction| lia]).
  unfold c_read. cbn [gbind gret gzops gsys_read].
  assert (Hn : 0 < g_size g <= 0x7ffff000) by (destruct Hs as [Hs|Hs]; [contradiction| lia]).
  eapply mspec_bind with (Q1 := fun r s mo => rd_at Y g p s0 s mo /\ r = (set_eof 1 (set_again 0 g), [], 0)).
  { eapply mspec_bind with (Q1 := fun r s mo => rd_at Y g p s0 s mo /\ r = inl (0, [])).
    { eapply mspec_bind with (Q1 := fun r s mo => rd_at Y g p s0 s mo /\ r = (0, [])).
      { apply mspec_pointwise. intros s1 mo1 (Ho & He & Hon & Hmv & Hof).
        eapply mspec_conseq; [apply (g_sys_read_spec_s (hblk (Some g) ++ Y) (g_fd g) (g_size g) s1)| |].
        - intros s mo [-> ->]. split; [reflexivity|]. split; [exact Ho|]. split; [exact Hfd|]. split; [lia|].
          split; [exact He| exact (posb_of_offb s1 (g_fd g) (g_size g) Hof ltac:(lia))].
        - intros r s mo (Ho' & Er & ->).
          destruct (read_ghost_facts s1 (g_fd g) p He Hon) as (He' & Hon' & Hmv' & _ & _).
          split; [| exact Er]. split; [exact Ho'|]. split; [exact He'|]. split; [exact Hon'|].
          split; [exact (gmove_trans _ _ _ _ _ Hmv Hmv')| exact (offb_read_ghost s1 (g_fd g) Hof)]. }
      intros x. apply mspec_pure. intros ->. apply mspec_ret. intros s mo H. split; [exact H| reflexivity]. }
    intros r. apply mspec_pure. intros ->. cbn. apply mspec_ret. intros s mo H. split; [exact H| reflexivity]. }
  intros x. apply mspec_pure. intros ->. cbn. apply mspec_ret. intros s mo H.
  right. right. split; [reflexivity|]. split; [| exact H].
  exact (PAvail.pa_after_eq g).
Qed.

End Read.

(* ------------------------------------------------------------------------- *)
(* The handle invariant across updates that keep the buffers and the stream  *)
(* ------------------------------------------------------------------------- *)

Section Upd.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Local Notation G := (gzst gptr DS IS).
Variable dsinv : bool -> DS -> Prop.
Variable obound : G -> Z.
(** The write side's output bound reads none of the fields the read half and the lib calls change ([GzMW.MWCompTop.obound] reads [direct], [size], [reset], [next_out], [x.next], the stream, [avail_in] and a
    pending seek's zeros: its [obound_frame]). *)
Hypothesis OB_frame : forall g g' : G, g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  obound g' = obound g.

(** What every update below keeps: the buffers, the stream, the mode, the fd and the configuration. *)
Definition rel_core (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_size g' = g_size g /\ g_want g' = g_want g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_direct g' = g_direct g /\ g_how g' = g_how g /\ g_start g' = g_start g /\ g_level g' = g_level g
  /\ g_strategy g' = g_strategy g /\ g_reset g' = g_reset g /\ g_strm g' = g_strm g.

Lemma rel_core_refl : forall g : G, rel_core g g.
Proof. intros g. repeat split. Qed.

Lemma rel_core_blk : forall dblocks iblocks (g g' : G), rel_core g g' -> option_map fst (g_msg g') = option_map fst (g_msg g) ->
  hblk dblocks iblocks (Some g') = hblk dblocks iblocks (Some g).
Proof.
  intros dblocks iblocks g g' (E1 & _ & _ & E4 & E5 & _ & E7 & E8 & _ & _ & _ & _ & _ & _ & E15) Em.
  rewrite !hblk_eq. rewrite E1, E4, E5, E7, E8, E15, Em. reflexivity.
Qed.

(** [h_ok] of an updated handle: [rel_core], the ghost's facts, and the changed fields' ranges. *)
Lemma h_ok_upd : forall s s' (g g' : G) C,
  h_ok dsinv obound s (Some g) C -> rel_core g g' ->
  fd_rangeb (g_fd g) = true ->
  (g_mode g = GZ_WRITE -> wr_roomb s' (g_fd g) 0 = true /\ flen s' (g_fd g) = flen s (g_fd g)) ->
  (g_mode g = GZ_READ -> rd_emptyb s' (g_fd g) = true /\ rd_offb s' (g_fd g) = true) ->
  0 <= x_have (g_x g') < 2 ^ 31 -> 0 <= x_next (g_x g') <= 2 * g_size g -> - POS_MAX <= x_pos (g_x g') <= POS_MAX ->
  (g_mode g = GZ_READ ->
     (x_have (g_x g') <> 0 -> x_next (g_x g') + x_have (g_x g') = 2 * g_size g) /\ (g_eof g' = 0 \/ g_eof g' = 1)
     /\ (g_err g' = Z_OK \/ g_err g' = Z_MEM_ERROR \/ g_err g' = Z_DATA_ERROR)
     (* er_api's junk and again slots, kept by the update *)
     /\ g_junk g' = g_junk g /\ g_again g' = g_again g) ->
  (g_mode g = GZ_WRITE -> x_next (g_x g') = x_next (g_x g)) ->
  (g_mode g = GZ_WRITE -> g_seek g' = g_seek g /\ g_skip g' = g_skip g /\ 0 <= x_pos (g_x g')) ->
  in_int (g_eof g') -> in_int (g_past g') -> 0 <= g_skip g' < 2 ^ 63 -> in_int (g_seek g') -> in_int (g_err g') ->
  msg_ok g' ->
  (* gz_ok's seek law and again field; the update keeps seek, skip and again *)
  g_seek g' = g_seek g /\ g_skip g' = g_skip g /\ g_again g' = g_again g ->
  h_ok dsinv obound s' (Some g') C.
Proof.
  intros s s' g g' C H R Hfd HW HR Hh Hn Hp HRd HWr HSk He Hpa Hsk Hse Her Hmsg (ESe & ESk & EAg).
  destruct (h_ok_Some _ _ _ _ _ H) as (Hsrc & Hwr & Her0 & Hm & Hok & Hz & Hf).
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  apply h_ok_intro.
  - unfold src_ok in *. rewrite E15. exact Hsrc.
  - unfold wr_api in *. rewrite E2. intros Hw. destruct (Hwr Hw) as (Hfr & Hroom & Hs & _ & Hout & Hfl).
    split; [unfold fresh_ok in *; rewrite E5, E15, E9, E8; exact Hfr|].
    split; [unfold in_off; rewrite E5, E15; exact Hroom|].
    split; [rewrite E15; exact Hs|]. split; [exact Hmsg|].
    split; [| unfold in_off in *; rewrite E15, E5, E6; exact Hfl].
    unfold out_ok, comp_live in *. rewrite E5, E2, E9, E15, (HWr Hw). exact Hout.
  - unfold er_api in *. rewrite E2. intros Hrd.
    destruct (Her0 Hrd) as (A1 & A2 & A3 & _ & _ & A6 & A7 & A8 & _ & A10 & A11 & _ & A13 & A14 & _ & A16).
    destruct (HRd Hrd) as (B1 & B2 & B3 & B4 & B5).
    rewrite E10, E9, E15, E5, E6, E3, E8, B4, B5.
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact B2|]. split; [exact B1|].
    split; [exact A6|]. split; [exact A7|]. split; [exact A8|].
    split; [destruct B3 as [E|[E|E]]; rewrite E; [left| right; left| right; right; left]; reflexivity|].
    split; [exact A10|]. split; [exact A11|]. split; [exact Hmsg|]. split; [exact A13|]. split; [exact A14|].
    split; [| exact A16].
    intros Eb. exfalso. destruct B3 as [E|[E|E]]; rewrite E in Eb;
      unfold Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in Eb; lia.
  - rewrite E2. exact Hm.
  - unfold gz_ok in *.
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 &
                     O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
    rewrite E2, E3, E5, E6, E9, E10, E11, E12, E13, E14, E15, E7, E4.
    unfold out_live in *. rewrite E5, E2, E9, E8.
    rewrite ?ESe, ?ESk, ?EAg.
    repeat (split; [assumption|]). assumption.
  - unfold z_ok, comp_live, in_off in *. destruct Hz as (Z1 & Z2 & Z3 & Z4 & _ & Z6).
    rewrite E5, E6, E2, E9, E14, E15.
    split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    split; [intros Hw; exact (proj2 (proj2 (HSk Hw)))| exact Z6].
  - unfold h_file in *. rewrite E3, E2. destruct Hf as (F1 & F2 & F3).
    split; [exact F1|]. split.
    + intros Hw. destruct (F2 Hw) as (G1 & G2 & G3). destruct (HW Hw) as (W1 & W2).
      split; [exact W1|]. split; [| exact G3].
      rewrite W2, (OB_frame g g' E9 E5 E14 E15 (HWr Hw) (proj1 (HSk Hw)) (proj1 (proj2 (HSk Hw)))). exact G2.
    + intros Hrd. destruct (HR Hrd) as [R1 R2]. destruct (F3 Hrd) as (_ & _ & R3).
      split; [exact R1|]. split; [exact R2| rewrite E11; exact R3].
Qed.

(** [h_ok] of the same handle in a state where its file facts hold. *)
Lemma h_ok_file : forall s s' (g : G) C, h_ok dsinv obound s (Some g) C -> h_file obound s' g C ->
  h_ok dsinv obound s' (Some g) C.
Proof.
  intros s s' g C (HA & HM & HG) Hf. split; [exact HA|]. split; [exact HM|].
  intros g' E. injection E as <-. destruct (HG g eq_refl) as (H1 & H2 & _). exact (conj H1 (conj H2 Hf)).
Qed.

End Upd.

(* ------------------------------------------------------------------------- *)
(* The rows                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Rows.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation rd_at := (rd_at dblocks iblocks).
Local Notation ml_rewind_st := (MLib.ml_rewind_st dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate
                                 d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation gz_error_m := (gz_error_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                         i_init2 i_inflate i_reset i_end).

(** What the rows need of the write side's [obound] and [wcost] ([MApiS.ob_laws], discharged at the instance). *)
Hypothesis OBL : ob_laws obound wcost.

Lemma OB_frame : forall g g' : G, g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  obound g' = obound g.
Proof. exact (ob_frame _ _ OBL). Qed.

Lemma WC_nn : forall k, 0 <= k -> 0 <= wcost k.
Proof. exact (wc_nn _ _ OBL). Qed.
(** inflateInit2 and inflateEnd keep the ghost (on the instance they only allocate / free: [MStream]).  zlib 1.4
: inflateInit2's state satisfies [isinv], and inflateEnd frees the
    blocks of a state that does (IRealS's inflateEnd frees nothing on a state that fails inflateStateCheck). *)
Hypothesis I_INIT_K : forall X F FS, mspec (own_k X F FS) i_init2
  (fun r => match r with inl i => fun s mo => own_k (iblk iblocks i ++ X) F FS s mo /\ isinv i
                    | inr _ => own_k X F FS end).
Hypothesis I_END_K : forall X F FS i, isinv i ->
  mspec (own_k (iblk iblocks i ++ X) F FS) (i_end i) (fun _ => own_k X F FS).
(** The model's fuel, as the write side takes it ([GzMW.MWComp.GFUEL]); the read loops run at most a
    few rounds on the empty file. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
(** inflateReset keeps the inflate state's blocks (gz_look's 'G' arm resets the
    stream; on the instance GzI/ILB's reset keeps the state and window pointers). *)
Hypothesis I_RESET_BLK : forall i, iblocks (i_reset i) = iblocks i.
Hypothesis I_RESET_INV : forall i, isinv i -> isinv (i_reset i).

Lemma fuel_pos : (4 <= gfuel)%nat.
Proof. pose proof GFUEL as H. assert (H0 : 0 <= 2 ^ 62) by (apply Z.pow_nonneg; lia). lia. Qed.

(** [h_ok] of a read handle from its read-side facts (no deflate state, its file empty). *)
Lemma h_ok_read_intro : forall s (g : G) C, g_mode g = GZ_READ -> er_api g -> gz_ok g -> src_ok g -> 0 <= in_off g ->
  (forall d, s_z (g_strm g) <> ZDef d) -> fd_rangeb (g_fd g) = true -> rd_emptyb s (g_fd g) = true ->
  rd_offb s (g_fd g) = true -> g_start g < 2 ^ 62 -> (forall i, s_z (g_strm g) = ZInf i -> isinv i) ->
  h_ok dsinv obound s (Some g) C.
Proof.
  intros s g C Hm Her Hok Hsrc Hio Hz Hfd He Hof Hst Hinv. apply h_ok_intro.
  - exact Hsrc.
  - intros Hw. exfalso. rewrite Hm in Hw. discriminate Hw.
  - exact Her.
  - left. exact Hm.
  - exact Hok.
  - split; [intros (_ & Hw & _); exfalso; rewrite Hm in Hw; discriminate Hw|].
    split; [intros d Ed; exfalso; exact (Hz d Ed)|]. split; [exact Hio|].
    destruct (Her Hm) as (_ & _ & _ & _ & _ & A6 & _). split; [exact A6|].
    split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw| intros _; exact Hinv].
  - split; [exact Hfd|]. split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw|].
    intros _. split; [exact He| split; [exact Hof| exact Hst]].
Qed.

(** A call that leaves the handle and the state as they were (an error path) meets its row's post. *)
Lemma post_same : forall Y C (f : option G) p s0 mo k, 0 <= k -> h_own Y C f s0 mo ->
  h_own Y C f s0 mo /\ gz_step f f k /\ w_grow obound wcost s0 s0 f f k
  /\ (forall g, f = Some g -> gmove (g_fd g) p s0 s0) /\ (f = None -> f = None /\ gs_fds s0 = gs_fds s0 /\ gs_fs s0 = gs_fs s0).
Proof.
  intros Y C f p s0 mo k Hk H. split; [exact H|]. split; [apply gz_step_same; exact Hk|].
  split; [intros g g' E1 E2 _; rewrite E1 in E2; injection E2 as <-; pose proof (WC_nn k Hk); lia|].
  split; [intros g _; apply gmove_refl| intros E; split; [exact E| split; reflexivity]].
Qed.

(** gzclearerr: past and eof cleared on a read handle, then gz_error(state, Z_OK, NULL). *)
Lemma gzclearerr_m : gzclearerr_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                       d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzclearerr_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzclearerr gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzclearerr. cbn [gret gbind gzops].
  destruct (not_rw g) eqn:Enrw.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  cbv zeta.
  set (g1 := if g_mode g =? GZ_READ then set_past 0 (set_eof 0 g) else g).
  assert (R1 : rel_core g g1) by (unfold g1; destruct (g_mode g =? GZ_READ); repeat split).
  assert (Ex1 : g_x g1 = g_x g /\ g_msg g1 = g_msg g /\ g_err g1 = g_err g /\ g_skip g1 = g_skip g /\ g_seek g1 = g_seek g)
    by (unfold g1; destruct (g_mode g =? GZ_READ); repeat split).
  assert (Ee1 : g_mode g = GZ_READ -> g_eof g1 = 0 /\ g_past g1 = 0).
  { intros Hm. unfold g1. rewrite Hm. cbn. split; reflexivity. }
  assert (Ee1' : g_mode g <> GZ_READ -> g_eof g1 = g_eof g /\ g_past g1 = g_past g).
  { intros Hm. unfold g1. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
    split; reflexivity. }
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & Hwr & Her & Hm & Hgok & Hz0 & Hf).
  assert (Hmsg : msg_ok g1).
  { unfold msg_ok. destruct Ex1 as (_ & -> & -> & _). destruct Hm as [Hm|Hm].
    - destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HM & _). exact HM.
    - destruct (Hwr Hm) as (_ & _ & _ & HM & _). exact HM. }
  assert (Eb : hblk (Some g1) = hblk (Some g))
    by (apply rel_core_blk; [exact R1| destruct Ex1 as (_ & -> & _); reflexivity]).
  eapply mspec_bind with (Q1 := fun g2 s mo => own_k (hblk (Some g2) ++ Y) (gs_fds s0) (gs_fs s0) s mo
                                               /\ err_result g1 Z_OK g2 /\ msg_ok g2).
  { eapply mspec_conseq; [eapply gz_error_m; exact Hmsg| |].
    - intros s mo [-> ->]. rewrite Eb. apply own_k_intro. exact Ho.
    - intros g2 s mo (Hk & Her2 & Hm2 & _). exact (conj Hk (conj Her2 Hm2)). }
  intros g2. apply mspec_ret. intros s mo ((Ho2 & E1 & E2) & (h & e & m' & -> & He & Hh) & Hm2).
  assert (Hok1 : h_ok dsinv obound s (Some g) C) by (exact (h_ok_ghost _ _ _ _ _ _ E1 E2 Hok)).
  set (g2 := set_msg m' (set_err e (set_have h g1))).
  assert (R2 : rel_core g g2) by (unfold g2, g1; destruct (g_mode g =? GZ_READ); repeat split).
  assert (Ex2 : g_x g2 = mkX h (x_next (g_x g)) (x_pos (g_x g)) /\ g_err g2 = e /\ g_skip g2 = g_skip g
                /\ g_seek g2 = g_seek g /\ g_eof g2 = g_eof g1 /\ g_past g2 = g_past g1).
  { destruct Ex1 as (Ex & _ & _ & Esk & Ese). rewrite <- Ex, <- Esk, <- Ese. repeat split. }
  destruct Ex2 as (Ex & Ee & Esk & Ese & Eeo & Epa). destruct Ex1 as (Ex0 & _ & _ & _ & _).
  pose proof Hgok as Hg. unfold gz_ok in Hg.
  destruct Hg as (O1 & O2 & O3 & _ & _ & _ & _ & _ & _ & _ & O11 & O12 & _ & _ & _ & O16 & O17 & O18 & _).
  assert (Hh' : 0 <= h < 2 ^ 31) by (rewrite Ex0 in Hh; destruct Hh as [->| ->]; lia).
  split.
  { split; [exact Ho2|].
    apply (h_ok_upd dsinv obound OB_frame s s g g2 C Hok1 R2).
    - destruct Hf as (F1 & _). exact F1.
    - intros Hw. destruct (h_ok_Some _ _ _ _ _ Hok1) as (_ & _ & _ & _ & _ & _ & (_ & F2 & _)).
      split; [exact (proj1 (F2 Hw))| reflexivity].
    - intros Hrd. destruct (h_ok_Some _ _ _ _ _ Hok1) as (_ & _ & _ & _ & _ & _ & (_ & _ & F3)).
      destruct (F3 Hrd) as (F3a & F3b & _). exact (conj F3a F3b).
    - rewrite Ex. cbn. exact Hh'.
    - rewrite Ex. cbn. exact O2.
    - rewrite Ex. cbn. exact O3.
    - intros Hrd. rewrite Ex, Ee, Eeo. cbn. destruct (Ee1 Hrd) as (-> & _).
      split; [| split; [left; reflexivity| split; [destruct He as [->| ->]; [left| right; left]; reflexivity|
        split; unfold g2, g1; destruct (g_mode g =? GZ_READ); reflexivity]]].
      intros Hnz. destruct (Her Hrd) as (_ & _ & _ & _ & A5 & _). rewrite Ex0 in Hh.
      destruct Hh as [-> | ->]; [contradiction| exact (A5 Hnz)].
    - intros Hw. rewrite Ex. reflexivity.
    - intros Hw. split; [exact Ese|]. split; [exact Esk|]. rewrite Ex.
      exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz0)))) Hw).
    - rewrite Eeo. destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hrd|Hrd];
        [destruct (Ee1 Hrd) as (-> & _); unfold in_int; lia| destruct (Ee1' Hrd) as (-> & _); exact O11].
    - rewrite Epa. destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hrd|Hrd];
        [destruct (Ee1 Hrd) as (_ & ->); unfold in_int; lia| destruct (Ee1' Hrd) as (_ & ->); exact O12].
    - rewrite Esk. exact O16.
    - rewrite Ese. exact (gz_seek_int g O17).
    - rewrite Ee. destruct He as [->| ->]; unfold in_int, Z_OK, Z_MEM_ERROR; lia.
    - exact Hm2.
    - split; [exact Ese|]. split; [exact Esk|]. unfold g2, g1; destruct (g_mode g =? GZ_READ); reflexivity. }
  split.
  { split; [intros E; discriminate E|]. intros g' g'' E3 E4. injection E3 as <-. injection E4 as <-.
    pose proof R2 as (_ & Em & Efd & _). rewrite Em, Efd. split; [reflexivity| split; [reflexivity|]].
    unfold gz_used. rewrite Ex, Esk, Ese. cbn. lia. }
  split.
  { intros g' g'' E3 E4 Hw. injection E3 as <-. injection E4 as <-.
    destruct R2 as (_ & _ & Efd & _ & Esz & _ & _ & _ & Edi & _ & _ & _ & _ & Ers & Est). rewrite Efd.
    rewrite (OB_frame g g2 Edi Esz Ers Est ltac:(rewrite Ex; reflexivity) Ese Esk).
    assert (Efl : flen s (g_fd g) = flen s0 (g_fd g)) by (unfold flen, gfd; rewrite E1, E2; reflexivity).
    pose proof (WC_nn 0 ltac:(lia)). lia. }
  split.
  { intros g' E3. injection E3 as <-. split; [right; exact E1| left; exact E2]. }
  intros E3. discriminate E3.
Qed.

Lemma perm_look : forall (I : list bptr) o i sf pa L Y,
  Permutation (I ++ o :: i :: sf :: pa :: L ++ Y) (sf :: i :: o :: pa :: L ++ I ++ Y).
Proof.
  intros I o i sf pa L Y.
  eapply perm_trans; [apply Permutation_app_comm|]. cbn [app].
  eapply perm_trans; [apply perm_skip; apply perm_swap|].
  eapply perm_trans; [apply perm_swap|]. apply perm_skip.
  eapply perm_trans; [apply perm_swap|]. apply perm_skip. apply perm_skip. apply perm_skip.
  rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

(** gzclose_r's order: inflate's state, [out], [in], then the rest. *)
Lemma perm_close_big : forall (I bi bo M Y : list bptr) sf pa,
  Permutation ((sf :: (bi ++ bo) ++ pa :: M ++ I) ++ Y) (I ++ bo ++ bi ++ sf :: pa :: M ++ Y).
Proof.
  intros I bi bo M Y sf pa.
  replace ((sf :: (bi ++ bo) ++ pa :: M ++ I) ++ Y) with ((sf :: bi ++ bo ++ pa :: M) ++ I ++ Y)
    by (cbn [app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity).
  eapply perm_trans; [apply Permutation_app_swap_app|]. apply Permutation_app_head.
  cbn [app]. rewrite <- ?app_assoc. cbn [app].
  rewrite (app_assoc bo bi). apply Permutation_cons_app.
  rewrite app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

(** The read handle's facts [h_ok_read_intro] takes, but the ghost's. *)
Definition rfacts (g : G) : Prop :=
  g_mode g = GZ_READ /\ er_api g /\ gz_ok g /\ src_ok g /\ 0 <= in_off g /\ (forall d, s_z (g_strm g) <> ZDef d)
  (* gzrewind's offset [start] below 2^62 ([MHandle.h_file]) *)
  /\ g_start g < 2 ^ 62
  /\ (forall i, s_z (g_strm g) = ZInf i -> isinv i).

(** What gz_look keeps of a read handle.  zlib 1.4: its 'G' arm sends the handle to GZIP with direct 0
    ([LookKit14.reset_of]), so direct and how are kept or become 0 / GZIP. *)
Definition look_rel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_want g' = g_want g
  /\ (g_direct g' = g_direct g \/ g_direct g' = 0) /\ (g_how g' = g_how g \/ g_how g' = GZIP)
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g
  /\ x_pos (g_x g') = x_pos (g_x g) /\ x_have (g_x g') = x_have (g_x g).

Lemma look_rel_trans : forall g1 g2 g3 : G, look_rel g1 g2 -> look_rel g2 g3 -> look_rel g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11)
    (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [destruct E6 as [E6|E6], F6 as [F6|F6]; [left; congruence| right; exact F6| right; congruence| right; exact F6]|].
  split; [destruct E7 as [E7|E7], F7 as [F7|F7]; [left; congruence| right; exact F7| right; congruence| right; exact F7]|].
  repeat split; congruence.
Qed.

Lemma look_rel_refl : forall g : G, look_rel g g.
Proof. intros g. repeat split; left; reflexivity. Qed.

(** gz_error(state, Z_MEM_ERROR, msg) on a read handle with nothing in [out]. *)
Lemma rfacts_err : forall g0 g2 : G, rfacts g0 -> x_have (g_x g0) = 0 -> err_result g0 Z_MEM_ERROR g2 -> msg_ok g2 ->
  rfacts g2 /\ g_err g2 = Z_MEM_ERROR /\ look_rel g0 g2 /\ g_size g2 = g_size g0 /\ g_strm g2 = g_strm g0.
Proof.
  intros g0 g2 (Hm & Her & Hok & Hsrc & Hio & Hz) Hh0 (h & e & m' & -> & He & Hh) Hmo.
  assert (Ee : e = Z_MEM_ERROR) by (destruct He; assumption). subst e.
  assert (Eh : h = 0) by (destruct Hh as [-> | ->]; [reflexivity| exact Hh0]). subst h.
  assert (Hgr : GzReadContracts.gz_er (Some g0))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (PLook.pl_er_err g0 0 Z_MEM_ERROR m' Hgr Hm eq_refl eq_refl Hmo) as Hgr2.
  split; [| split; [reflexivity| split; [repeat split; first [left; reflexivity | symmetry; exact Hh0]| split; reflexivity]]].
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) Hgr2 _ eq_refl)|].
  split; [exact (PLook.pl_ok_err g0 0 Z_MEM_ERROR m' Hok eq_refl eq_refl)|].
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** The handle with both buffers, before inflateInit2 ([PLook.pl_gb]) and after it. *)
Lemma rfacts_gb0 : forall (g : G) i o inb outb, rfacts g -> g_size g = 0 -> x_have (g_x g) = 0 ->
  Forall (fun c => 0 <= c < 256) outb ->
  rfacts (set_size 0 (PLook.pl_gb g i o inb outb)) /\ look_rel g (set_size 0 (PLook.pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb (Hm & Her & Hok & _ & _ & Hz & Hst) Es0 Hh0 Hob.
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|].
  split; [exact (proj1 (GzReadContracts.gz_er_api _) (PLook.pl_gen_er_g0 g i o inb outb Hob Hgr Hm Es0 Hh0) _ eq_refl)|].
  split; [exact (PLook.pl_gen_ok_g0 g i o inb outb Hok Es0)|].
  split; [intros _; exists 0; reflexivity|]. split; [exact (Z.le_refl 0)|].
  split; [intros d E; exact (Hz d E)| exact Hst].
Qed.

Lemma rfacts_gb1 : forall (g : G) i o inb outb is, rfacts g -> g_size g = 0 -> x_have (g_x g) = 0 ->
  Forall (fun c => 0 <= c < 256) outb -> zlen inb = g_want g -> zlen outb = g_want g * 2 -> isinv is ->
  rfacts (set_z (ZInf is) (PLook.pl_gb g i o inb outb)) /\ look_rel g (set_z (ZInf is) (PLook.pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb is (Hm & Her & Hok & _ & _ & _ & Hst & _) Es0 Hh0 Hob Hi Ho Hinv.
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & A7 & _).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|].
  split; [exact (proj1 (GzReadContracts.gz_er_api _) (PLook.pl_gen_er_g1 g i o inb outb is Hob Hgr Hm Hh0) _ eq_refl)|].
  split; [exact (PLook.pl_gen_ok_g1 g i o inb outb is Hok Es0 Hm A7 Hi Ho)|].
  split; [intros _; exists 0; reflexivity|]. split; [exact (Z.le_refl 0)|].
  split; [intros d E; change (ZInf is = ZDef d) in E; discriminate E|].
  split; [exact Hst| intros i0 E; change (ZInf (DS:=DS) is = ZInf i0) in E; injection E as <-; exact Hinv].
Qed.

(** The handle after the read of 0 bytes ([PAvail.pa_after]). *)
Lemma rfacts_after : forall g : G, rfacts g -> rfacts (PAvail.pa_after g) /\ look_rel g (PAvail.pa_after g).
Proof.
  intros g (Hm & Her & Hok & _ & _ & Hz).
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) (PAvail.pa_er_after g Hgr Hm) _ eq_refl)|].
  split; [exact (PAvail.pa_ok_after g Hok)|]. split; [intros _; exists 0; reflexivity|].
  split; [exact (Z.le_refl 0)| exact Hz].
Qed.

(** gz_look's 'G' arm ([LookKit14.reset_of], the inflate state reset) keeps the
    handle's blocks and its read facts. *)
Lemma hblk_reset : forall (g : G) is, s_z (g_strm g) = ZInf is ->
  hblk (Some (LookKit14.reset_of g (i_reset is))) = hblk (Some g).
Proof.
  intros g is Ez. unfold MHandle.hblk.
  rewrite (LookKit14.own_reset dblocks iblocks g is (i_reset is) Ez (I_RESET_BLK is)). reflexivity.
Qed.

Lemma rfacts_reset : forall (g : G) is, rfacts g -> g_size g <> 0 -> g_junk g = -1 -> s_z (g_strm g) = ZInf is ->
  rfacts (LookKit14.reset_of g (i_reset is)) /\ look_rel g (LookKit14.reset_of g (i_reset is)).
Proof.
  intros g is Hrf Hsz Hj Eis. pose proof Hrf as (Hm & Her & Hok & Hsrc & Hio & Hz & Hst & Hinv).
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split.
  - split; [exact Hm|].
    split; [exact (proj1 (GzReadContracts.gz_er_api _) (LookKit14.er_reset g (i_reset is) Hgr Hm Hsz Hj) _ eq_refl)|].
    split; [exact (LookKit14.ok_reset g (i_reset is) Hok Hm)|].
    split; [exact Hsrc|]. split; [exact Hio|].
    split; [| split; [exact Hst|]].
    + intros d E. unfold LookKit14.reset_of, set_direct, set_junk, set_how, set_z, set_strm in E. cbn in E.
      discriminate E.
    + intros i0 E. unfold LookKit14.reset_of, set_direct, set_junk, set_how, set_z, set_strm in E. cbn in E.
      injection E as <-. exact (I_RESET_INV is (Hinv is Eis)).
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; reflexivity|]. split; [right; reflexivity|]. repeat split.
Qed.

(** [h_own] of a read handle from [rfacts], its own blocks and its file still empty. *)
Lemma h_own_read : forall Y C (g g' : G) s mo, rfacts g' -> look_rel g g' -> fd_rangeb (g_fd g) = true ->
  own_g (hblk (Some g') ++ Y) s mo -> rd_emptyb s (g_fd g) = true -> rd_offb s (g_fd g) = true ->
  h_own Y C (Some g') s mo.
Proof.
  intros Y C g g' s mo (Hm & Her & Hok & Hsrc & Hio & Hz & Hst & Hinv) (_ & _ & Efd & _) Hfd Ho He Hof.
  split; [exact Ho|]. apply h_ok_read_intro; try assumption; rewrite Efd; assumption.
Qed.

(** What gz_look keeps is a step of any [k >= 0]. *)
Lemma look_step : forall (g g' : G) k, 0 <= k -> look_rel g g' -> gz_step (Some g) (Some g') k.
Proof.
  intros g g' k Hk (_ & Em & Efd & _ & _ & _ & _ & Esk & Ese & Ep & _). split; [intros E; discriminate E|].
  intros g1 g1' E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|]. unfold gz_used. rewrite Esk, Ese, Ep. lia.
Qed.

(** gz_look on a read handle, on the read path's assertion [rd_at]: the buffers and inflate's state on first use,
    then the end of the file (eof set), or a fatal error. *)
Lemma gz_look_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true ->
  mspec (rd_at Y g p s0) (gz_look gops gfuel g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ ((snd r = 0 /\ g_size (fst r) <> 0 /\ g_err (fst r) = g_err g /\ g_eof (fst r) <> 0)
                           (* zlib 1.4: the 'G' arm, GZIP with nothing read yet *)
                           \/ (snd r = 0 /\ g_size (fst r) <> 0 /\ g_err (fst r) = g_err g /\ g_how (fst r) = GZIP)
                           \/ (snd r = -1 /\ g_err (fst r) <> Z_OK /\ g_err (fst r) <> Z_BUF_ERROR))).
Proof.
  intros Y g p s0 Hrf Hfd.
  apply mspec_pointwise. intros s1 mo1 (Ho & Hrd & Hon & Hmv & Hof).
  pose proof Hrf as (Hm & Her & Hgok & Hsrc & Hio & Hz & _).
  pose proof (Her Hm) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
  set (F := gs_fds s1). set (FS := gs_fs s1).
  unfold gz_look. cbn [gbind gret gzops gmalloc gfree gfresh gi_init2].
  (* phase 1: the buffers and inflate's state *)
  eapply mspec_bind with (Q1 := fun x s mo => own_k (hblk (Some (fst x)) ++ Y) F FS s mo /\ look_rel g (fst x)
                                  /\ rfacts (fst x)
                                  /\ (snd x = 0 -> g_size (fst x) <> 0 /\ g_err (fst x) = g_err g)
                                  /\ (snd x <> 0 -> snd x = -1 /\ g_err (fst x) <> Z_OK /\ g_err (fst x) <> Z_BUF_ERROR)).
  { destruct (g_size g =? 0) eqn:Es0.
    2:{ apply mspec_ret. intros s mo [-> ->]. split; [apply own_k_intro; exact Ho|]. cbn [fst snd].
        split; [repeat split; try (left; reflexivity)|]. split; [exact Hrf|].
        split; [intros _; split; [apply Z.eqb_neq; exact Es0| reflexivity]| intros E; exfalso; apply E; reflexivity]. }
    apply Z.eqb_eq in Es0.
    assert (Hh0 : x_have (g_x g) = 0).
    { destruct (Z.eq_dec (x_have (g_x g)) 0) as [E|E]; [exact E|]. pose proof (A5 E) as H5. rewrite Es0 in H5.
      unfold gz_ok in Hgok. destruct Hgok as ((H1a & H1b) & (H2a & H2b) & _). lia. }
    assert (Hz0 : s_z (g_strm g) = ZNone) by exact (A10 Es0).
    assert (Hw0 : 0 <= g_want g) by lia.
    assert (Hwz : (g_want g =? 0) = false) by (apply Z.eqb_neq; lia).
    set (X := hblk (Some g) ++ Y).
    eapply mspec_bind with (Q1 := fun pi s mo => own_k (oblk pi ++ X) F FS s mo).
    { eapply mspec_pre; [apply (g_malloc_spec_k X (g_want g) F FS Hw0)|].
      intros s mo [-> ->]. apply own_k_intro. exact Ho. }
    intros pi.
    eapply mspec_bind with (Q1 := fun po s mo => own_k (oblk po ++ oblk pi ++ X) F FS s mo).
    { apply (g_malloc_spec_k (oblk pi ++ X) (g_want g * 2) F FS ltac:(lia)). }
    intros po.
    destruct pi as [i|]; [destruct po as [o|]|].
    - eapply mspec_bind; [apply g_fresh_spec|]. intros inb.
      eapply mspec_bind; [apply g_fresh_spec|]. intros outb.
      apply mspec_pointwise. intros s2 mo2 ((Hk & Hib & Hil) & Hob & Hol).
      eapply mspec_bind;
        [eapply mspec_pre; [apply (I_INIT_K (oblk (Some o) ++ oblk (Some i) ++ X) F FS)| intros s mo [-> ->]; exact Hk]|].
      intros [is|e].
      + apply mspec_ret. intros s mo (Hk2 & Hinv2). cbn [fst snd].
        assert (Hi : zlen inb = g_want g) by (unfold zlen; rewrite Hil; lia).
        assert (Ho' : zlen outb = g_want g * 2) by (unfold zlen; rewrite Hol; lia).
        destruct (rfacts_gb1 g i o inb outb is Hrf Es0 Hh0 Hob Hi Ho' Hinv2) as (Hrf1 & Hlr1).
        split.
        { eapply own_k_perm; [| exact Hk2]. unfold X. rewrite !hblk_eq.
          cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z set_z set_src set_ain set_size set_out set_in set_strm
               b_ptr oblk zblk]. rewrite Es0, Hz0, Hwz. cbn [Z.eqb oblk zblk app].
          rewrite app_nil_r, <- app_assoc. apply perm_look. }
        split; [exact Hlr1|]. split; [exact Hrf1|].
        split; [intros _; split; [change (g_want g <> 0); lia| reflexivity]| intros E; exfalso; apply E; reflexivity].
      + (* inflateInit2 failed: both buffers freed, then gz_error on the handle with [size = 0] again *)
        eapply mspec_seq; [apply g_free_spec_k|]. intros _.
        eapply mspec_seq; [apply g_free_spec_k|]. intros _.
        destruct (rfacts_gb0 g i o inb outb Hrf Es0 Hh0 Hob) as (Hrf1 & Hlr1).
        eapply mspec_bind.
        { eapply mspec_pre; [apply (gz_error_m Y (set_size 0 (PLook.pl_gb g i o inb outb)) Z_MEM_ERROR
                                    (Some msg_out_of_memory) F FS A12)|].
          intros s mo Hk3. replace (hblk (Some (set_size 0 (PLook.pl_gb g i o inb outb)))) with (hblk (Some g))
            by (symmetry; rewrite !hblk_eq; rewrite Es0; reflexivity). exact Hk3. }
        intros g2. apply mspec_ret. intros s mo (Hk3 & Herr & Hmo2 & _). cbn [fst snd].
        destruct (rfacts_err _ g2 Hrf1 Hh0 Herr Hmo2) as (Hrf2 & Ee2 & Hlr2 & _).
        split; [exact Hk3|]. split; [exact (look_rel_trans _ _ _ Hlr1 Hlr2)|]. split; [exact Hrf2|].
        split; [intros E; discriminate E|]. intros _. rewrite Ee2.
        split; [reflexivity| unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia].
    - (* the second malloc failed *)
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_bind; [apply (gz_error_m Y g Z_MEM_ERROR (Some msg_out_of_memory) F FS A12)|].
      intros g2. apply mspec_ret. intros s mo (Hk3 & Herr & Hmo2 & _). cbn [fst snd].
      destruct (rfacts_err g g2 Hrf Hh0 Herr Hmo2) as (Hrf2 & Ee2 & Hlr2 & _).
      split; [exact Hk3|]. split; [exact Hlr2|]. split; [exact Hrf2|].
      split; [intros E; discriminate E|]. intros _. rewrite Ee2.
      split; [reflexivity| unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia].
    - (* the first malloc failed *)
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_bind; [apply (gz_error_m Y g Z_MEM_ERROR (Some msg_out_of_memory) F FS A12)|].
      intros g2. apply mspec_ret. intros s mo (Hk3 & Herr & Hmo2 & _). cbn [fst snd].
      destruct (rfacts_err g g2 Hrf Hh0 Herr Hmo2) as (Hrf2 & Ee2 & Hlr2 & _).
      split; [exact Hk3|]. split; [exact Hlr2|]. split; [exact Hrf2|].
      split; [intros E; discriminate E|]. intros _. rewrite Ee2.
      split; [reflexivity| unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia]. }
  (* phase 2 (zlib 1.4, gzread.c 1.4 l.121-177): 'G' (direct -1) or a later member (junk 0) skip the header test;
     else the header bytes are loaded.  The file is empty, so nothing is read *)
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise. intros s mo ((Ho1 & E1 & E2) & Hlr1 & Hrf1 & H0 & H1).
  pose proof Hlr1 as (_ & _ & Efd & _).
  destruct (ghost_same_facts s1 s (g_fd g) p E1 E2 Hrd Hon) as (He1 & Hon1 & Hmv1).
  pose proof (gmove_trans _ _ _ _ _ Hmv Hmv1) as Hmv2.
  assert (Hrd1 : rd_at Y g1 p s0 s mo).
  { split; [exact Ho1|]. rewrite Efd. split; [exact He1|]. split; [exact Hon1|].
    split; [exact Hmv2| exact (offb_same s1 s (g_fd g) E1 Hof)]. }
  destruct (r1 =? -1) eqn:Er.
  { apply Z.eqb_eq in Er. subst r1. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hlr1|].
    right. right. split; [reflexivity|]. destruct (H1 ltac:(discriminate)) as (_ & Hf). exact Hf. }
  apply Z.eqb_neq in Er.
  assert (Er0 : r1 = 0) by (destruct (Z.eq_dec r1 0) as [E|E]; [exact E| exfalso; exact (Er (proj1 (H1 E)))]).
  subst r1. destruct (H0 eq_refl) as (Hsz1 & Eerr1).
  pose proof Hrf1 as (Hm1 & Her1 & _).
  pose proof (Her1 Hm1) as (_ & _ & Hain1 & _ & _ & _ & _ & _ & _ & _ & B11 & _ & _ & Hjk & _).
  (* gz_avail on g1 at the empty file: an error already, eof already, or the read of 0 bytes *)
  assert (AV : mspec (fun s' mo' => s' = s /\ mo' = mo) (gz_avail gops gfuel g1)
    (fun x s' mo' => rd_at Y (fst x) p s0 s' mo' /\ rfacts (fst x) /\ look_rel g (fst x)
       /\ s_ain (g_strm (fst x)) = 0
       /\ ((snd x = 0 /\ g_size (fst x) <> 0 /\ g_err (fst x) = g_err g /\ g_eof (fst x) <> 0)
           \/ (snd x = -1 /\ g_err (fst x) <> Z_OK /\ g_err (fst x) <> Z_BUF_ERROR)))).
  { eapply mspec_conseq.
    - apply (gz_avail_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
               i_init2 i_inflate i_reset i_end gfuel Y g1 p s0 ltac:(pose proof fuel_pos; lia) Hm1 Her1 Hsz1
               ltac:(rewrite Efd; exact Hfd)).
    - intros s' mo' [-> ->]. exact Hrd1.
    - intros [ga ra] s' mo' Hav. cbn [fst snd] in Hav |- *.
      destruct Hav as [(-> & -> & Hn1 & Hn2 & Hrd')|[(-> & -> & Heof & Hrd')|(-> & -> & Hrd')]].
      + split; [exact Hrd'|]. split; [exact Hrf1|]. split; [exact Hlr1|]. split; [exact Hain1|].
        right. split; [reflexivity| split; assumption].
      + split; [exact Hrd'|]. split; [exact Hrf1|]. split; [exact Hlr1|]. split; [exact Hain1|].
        left. split; [reflexivity|]. split; [exact Hsz1|]. split; [exact Eerr1| exact Heof].
      + destruct (rfacts_after g1 Hrf1) as (Hrfa & Hlra).
        split; [exact (rd_at_same dblocks iblocks Y g1 _ p s0 s' mo' (hblk_pa_after dblocks iblocks g1) eq_refl Hrd')|].
        split; [exact Hrfa|]. split; [exact (look_rel_trans _ _ _ Hlr1 Hlra)|]. split; [reflexivity|].
        left. split; [reflexivity|]. split; [exact Hsz1|]. split; [exact Eerr1| change (1 <> 0); lia]. }
  destruct ((g_direct g1 =? -1) || (g_junk g1 =? 0)) eqn:Edj.
  - destruct ((g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0)) eqn:Ejk.
    + (* a later member: wait for input; the file is empty, so gz_look stops with eof set, or an error *)
      eapply mspec_bind with (Q1 := fun x s' mo' => snd x = true /\
          (rd_at Y (fst (fst x)) p s0 s' mo' /\ rfacts (fst (fst x)) /\ look_rel g (fst (fst x))
           /\ ((snd (fst x) = 0 /\ g_size (fst (fst x)) <> 0 /\ g_err (fst (fst x)) = g_err g
                /\ g_eof (fst (fst x)) <> 0)
               \/ (snd (fst x) = 0 /\ g_size (fst (fst x)) <> 0 /\ g_err (fst (fst x)) = g_err g
                   /\ g_how (fst (fst x)) = GZIP)
               \/ (snd (fst x) = -1 /\ g_err (fst (fst x)) <> Z_OK /\ g_err (fst (fst x)) <> Z_BUF_ERROR)))).
      2:{ intros [[g2 r2] stop]. cbn [fst snd]. apply mspec_pointwise. intros s' mo' (-> & HQ). cbv beta iota.
          apply mspec_ret. intros s'' mo'' [-> ->]. exact HQ. }
      eapply mspec_bind; [exact AV|].
      intros [ga ra]. apply mspec_pointwise. intros s' mo' (Hrd' & Hrf' & Hlr' & Hain' & Hres). cbn [fst snd] in *.
      destruct Hres as [(-> & Hsz' & Eerr' & Heof')|(-> & Hn1 & Hn2)].
      * cbn [Z.eqb Pos.eqb]. rewrite Hain'. cbn [Z.eqb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
        split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
        left. split; [reflexivity|]. split; [exact Hsz'|]. split; [exact Eerr'| exact Heof'].
      * cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
        split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
        right. right. split; [reflexivity| split; assumption].
    + (* 'G' at the first member (junk -1): straight to GZIP, the inflate state reset *)
      assert (Hj1 : g_junk g1 = -1).
      { destruct Hjk as [Hj|Hj]; [exact Hj|]. exfalso. rewrite Hj, Hain1 in Ejk. discriminate Ejk. }
      destruct (B11 Hsz1) as (is & Eis).
      eapply mspec_bind with (Q1 := fun x s' mo' => x = (g1, 0, false) /\ s' = s /\ mo' = mo).
      { apply mspec_ret. intros s' mo' [-> ->]. auto. }
      intros x. apply mspec_pointwise. intros s' mo' (-> & -> & ->). cbv beta iota. rewrite Eis. cbv iota.
      apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
      destruct (rfacts_reset g1 is Hrf1 Hsz1 Hj1 Eis) as (Hrfz & Hlrz).
      split; [exact (rd_at_same dblocks iblocks Y g1 _ p s0 s mo (hblk_reset g1 is Eis) eq_refl Hrd1)|].
      split; [exact Hrfz|]. split; [exact (look_rel_trans _ _ _ Hlr1 Hlrz)|].
      right. left. split; [reflexivity|]. split; [exact Hsz1|]. split; [exact Eerr1| reflexivity].
  - (* auto-detect at the first member: the header bytes are loaded, and there are none *)
    eapply mspec_bind; [exact AV|].
    intros [ga ra]. apply mspec_pointwise. intros s' mo' (Hrd' & Hrf' & Hlr' & Hain' & Hres). cbn [fst snd] in *.
    destruct Hres as [(-> & Hsz' & Eerr' & Heof')|(-> & Hn1 & Hn2)].
    + cbn [Z.eqb Pos.eqb]. rewrite Hain'. cbn [Z.eqb orb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
      split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
      left. split; [reflexivity|]. split; [exact Hsz'|]. split; [exact Eerr'| exact Heof'].
    + cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
      split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
      right. right. split; [reflexivity| split; assumption].
Qed.

(** A read handle's facts from [h_own]: [rfacts], its fd in range and its file empty. *)
Lemma rfacts_of_h_ok : forall s (g : G) C, h_ok dsinv obound s (Some g) C -> g_mode g = GZ_READ ->
  rfacts g /\ fd_rangeb (g_fd g) = true /\ rd_emptyb s (g_fd g) = true.
Proof.
  intros s g C Hok Hm.
  destruct (h_ok_Some _ _ _ _ _ Hok) as (Hsrc & _ & Her & _ & Hgok & Hz & (Hfd & _ & Hrd)).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & A11 & _).
  destruct (Hrd Hm) as (He & _ & Hst).
  split; [| split; [exact Hfd| exact He]].
  split; [exact Hm|]. split; [exact Her|]. split; [exact Hgok|]. split; [exact Hsrc|].
  unfold z_ok in Hz. split; [exact (proj1 (proj2 (proj2 Hz)))|].
  split; [| split; [exact Hst| exact (proj2 (proj2 (proj2 (proj2 (proj2 Hz)))) Hm)]]. intros d Ed.
  destruct (Z.eq_dec (g_size g) 0) as [E0|E0]; [rewrite (A10 E0) in Ed; discriminate Ed|].
  destruct (A11 E0) as (i & Ei). rewrite Ei in Ed. discriminate Ed.
Qed.

(** R1: a read handle's fd offset below 2^62, from [h_ok]. *)
Lemma offb_of_h_ok : forall s (g : G) C, h_ok dsinv obound s (Some g) C -> g_mode g = GZ_READ ->
  rd_offb s (g_fd g) = true.
Proof.
  intros s g C Hok Hm. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & _ & _ & (_ & _ & Hrd)).
  exact (proj1 (proj2 (Hrd Hm))).
Qed.

(** gz_look on a read handle, at [h_own]. *)
Lemma gz_look_m : forall Y C (g : G) p s0, g_mode g = GZ_READ -> fd_on s0 (g_fd g) p ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gz_look gops gfuel g)
        (fun r s mo => h_own Y C (Some (fst r)) s mo /\ look_rel g (fst r) /\ gmove (g_fd g) p s0 s
                       /\ fd_on s (g_fd g) p).
Proof.
  intros Y C g p s0 Hm Hon.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd).
  pose proof (offb_of_h_ok s0 g C Hok Hm) as Hof.
  eapply mspec_conseq; [apply (gz_look_rd Y g p s0 Hrf Hfd)| |].
  - intros s mo [-> ->]. split; [exact Ho|]. split; [exact Hrd|]. split; [exact Hon|].
    split; [apply gmove_refl| exact Hof].
  - intros r s mo ((Ho' & He' & Hon' & Hmv' & Hof') & Hrf' & Hlr & _). pose proof Hlr as (_ & _ & Efd & _).
    rewrite Efd in He', Hon', Hmv', Hof'.
    split; [exact (h_own_read Y C g (fst r) s mo Hrf' Hlr Hfd Ho' He' Hof')|].
    split; [exact Hlr|]. split; [exact Hmv'| exact Hon'].
Qed.

(** zlib 1.4's gz_skip_have with nothing in [out] is the handle itself (by gz_ok's seek law). *)
Lemma skip_have0 : forall g : G, x_have (g_x g) = 0 -> 0 <= g_skip g ->
  g_seek g = (if g_skip g =? 0 then 0 else 1) -> gz_skip_have g = g.
Proof.
  intros g Hh Hk Hs. unfold gz_skip_have. cbv zeta. rewrite Hh.
  replace (0 >? g_skip g) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  change (if false then g_skip g else 0) with 0.
  rewrite Z.sub_0_r, !Z.add_0_r. unfold set_skip14. rewrite <- Hs.
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg gstrm].
  cbn [g_x x_have] in Hh. subst gh. reflexivity.
Qed.

(** gzdirect: gz_look first on a read handle in LOOK with nothing in [out]. *)
Lemma gzdirect_m : gzdirect_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzdirect_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzdirect gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzdirect. cbn [gret gbind gzops].
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:Ec.
  2:{ eapply mspec_bind with (Q1 := fun g0 s mo => g0 = g /\ s = s0 /\ h_own Y C (Some g) s mo).
      { apply mspec_ret. intros s mo [-> H]. auto. }
      intros g0. apply mspec_ret. intros s mo (-> & -> & H). exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  apply andb_true_iff in Ec as (Ec & Eh). apply andb_true_iff in Ec as (Em & _). apply Z.eqb_eq in Em.
  apply Z.eqb_eq in Eh.
  eapply mspec_bind with (Q1 := fun g0 s mo => h_own Y C (Some g0) s mo /\ look_rel g g0 /\ gmove (g_fd g) p s0 s).
  { eapply mspec_bind; [apply (gz_look_m Y C g p s0 Em (Hon g eq_refl))|].
    intros [g' r]. apply mspec_ret. intros s mo (H & Hlr & Hmv & _). cbn [fst].
    (* zlib 1.4: gz_skip_have on what gz_look buffered, which is nothing *)
    assert (Eg : gz_skip_have g' = g').
    { destruct (h_ok_Some _ _ _ _ _ (proj2 H)) as (_ & _ & _ & _ & Hgok' & _).
      pose proof (gz_ok_seek g' Hgok') as Hse'.
      assert (Hsk' : 0 <= g_skip g') by (unfold gz_ok in Hgok'; tauto).
      apply skip_have0; [| exact Hsk'| exact Hse'].
      destruct Hlr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E11). rewrite E11. exact Eh. }
    rewrite Eg. exact (conj H (conj Hlr Hmv)). }
  intros g0. apply mspec_ret. intros s mo (H & Hlr & Hmv).
  split; [exact H|]. split; [exact (look_step g g0 0 ltac:(lia) Hlr)|].
  split; [intros g1 g1' E1 _ Hw; injection E1 as <-; rewrite Em in Hw; discriminate Hw|].
  split; [intros g1 E1; injection E1 as <-; exact Hmv| intros E; discriminate E].
Qed.

(** gzoffset: lseek(fd, 0, SEEK_CUR); the handle as it was. *)
Lemma gzoffset_m : gzoffset_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzoffset_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzoffset gzoffset64 gret gzops]. apply mspec_ret. intros s mo [-> H].
      exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzoffset, gzoffset64. cbn [gret gbind gzops].
  destruct (not_rw g) eqn:Enrw.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & Hm & _ & _ & (Hfd & HW & HR)).
  assert (Hrw : rd_emptyb s0 (g_fd g) = true \/ wr_roomb s0 (g_fd g) 0 = true)
    by (destruct Hm as [Hm|Hm]; [left; exact (proj1 (HR Hm))| right; exact (proj1 (HW Hm))]).
  destruct (seek_cur0 s0 (g_fd g) p Hfd (Hon g eq_refl) Hrw) as (Hok0 & Hres).
  assert (HP : forall s mo, own_g (hblk (Some g) ++ Y) s mo -> (exists v, lseek_res_g s0 (g_fd g) 0 SEEK_CUR v s) ->
     h_own Y C (Some g) s mo /\ gz_step (Some g) (Some g) 0 /\ w_grow obound wcost s0 s (Some g) (Some g) 0
     /\ (forall g', Some g = Some g' -> gmove (g_fd g') p s0 s)
     /\ (Some g = None -> Some g = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0)).
  { intros s mo Ho' (v & Hv). destruct (Hres v s Hv) as (Hmv & _ & HR' & HW' & Hfl & HO').
    split.
    { split; [exact Ho'|]. apply (h_ok_file dsinv obound s0 s g C Hok). split; [exact Hfd|]. split.
      - intros Hw. destruct (HW Hw) as (W1 & W2 & W3). split; [exact (HW' W1)|]. rewrite Hfl. split; assumption.
      - intros Hrd. destruct (HR Hrd) as (R1 & R2 & R3). split; [exact (HR' R1)| split; [exact (HO' R2)| exact R3]]. }
    split; [apply gz_step_same; lia|].
    split; [intros g1 g1' E1 E2 _; injection E1 as <-; injection E2 as <-; rewrite Hfl; pose proof (WC_nn 0 ltac:(lia)); lia|].
    split; [intros g1 E1; injection E1 as <-; exact Hmv| intros E; discriminate E]. }
  unfold c_lseek. cbn [gbind gret gzops gsys_lseek].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (hblk (Some g) ++ Y) s mo
                                              /\ exists v, lseek_res_g s0 (g_fd g) 0 SEEK_CUR v s).
  { eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_lseek_spec (hblk (Some g) ++ Y) (g_fd g) 0 SEEK_CUR s0)|]|].
    - intros s mo [-> ->]. split; [reflexivity|]. split; [exact Ho| exact Hok0].
    - intros v. apply mspec_ret. intros s mo (Ho' & Hv). split; [exact Ho'| exists v; exact Hv]. }
  intros r. destruct r as [o|e]; apply mspec_ret; intros s mo (Ho' & Hv); exact (HP s mo Ho' Hv).
Qed.

(** gzbuffer: a new [want] before the first allocation (for a size below 2^30: a read handle keeps [er_api]'s
    [want < 2^30]; the harness passes a byte). *)
Lemma gzbuffer_m : gzbuffer_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzbuffer_s. intros sz Hsz. unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzbuffer gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzbuffer. cbn [gret gzops].
  destruct (not_rw g) eqn:Enrw.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  destruct (negb (g_size g =? 0)) eqn:Es.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  destruct (sz >=? 2 ^ 31) eqn:Eb.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  apply negb_false_iff, Z.eqb_eq in Es. rewrite Z.geb_leb, Z.leb_gt in Eb.
  apply mspec_ret. intros s mo [-> (Ho & Hok)]. cbn [hd1 fst].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (Hsrc & Hwr & Her & Hm & Hgok & Hz & Hf).
  assert (Eb' : hblk (Some (set_want (Z.max sz 8) g)) = hblk (Some g)) by (rewrite !hblk_eq; reflexivity).
  assert (Eob : obound (set_want (Z.max sz 8) g) = obound g) by (apply OB_frame; reflexivity).
  split.
  { split; [rewrite Eb'; exact Ho|]. apply h_ok_intro.
    - exact Hsrc.
    - (* zlib 1.4: wr_api's size / want clause holds with size 0 *)
      intros Hw. destruct (Hwr Hw) as (W1 & W2 & W3 & W4 & W5 & W6 & _).
      refine (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 _)))))). left. exact Es.
    - unfold er_api in *. intros Hrd. destruct (Her Hrd) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
      cbn [g_how g_direct g_strm g_eof g_x g_size g_want g_fd g_err g_msg g_out set_want].
      repeat (split; [assumption|]). split; [left; exact Es|]. split; [lia|]. repeat (split; [assumption|]). exact A13.
    - exact Hm.
    - unfold gz_ok in *. cbn [set_want g_x g_mode g_fd g_size g_want g_direct g_how g_start g_eof g_past g_level
                              g_strategy g_reset g_skip g_seek g_err g_strm g_in g_out g_path].
      destruct Hgok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 &
                        O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
      unfold out_live in *. cbn [set_want g_size g_mode g_direct g_out].
      repeat (split; [assumption|]). split; [lia|]. repeat (split; [assumption|]). first [exact O25 | assumption].
    - destruct Hz as (Z1 & Z2 & Z3 & _ & Z5). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
      split; [left; exact Es| exact Z5].
    - unfold h_file in *. destruct Hf as (F1 & F2 & F3). split; [exact F1|]. split; [| exact F3].
      intros Hw. destruct (F2 Hw) as (G1 & G2 & G3). split; [exact G1|]. split; [| exact G3].
      rewrite Eob. exact G2. }
  split.
  { split; [intros E; discriminate E|]. intros g1 g2 E3 E4. injection E3 as <-. injection E4 as <-.
    split; [reflexivity|]. split; [reflexivity|]. unfold gz_used. cbn. lia. }
  split.
  { intros g1 g2 E3 E4 Hw. injection E3 as <-. injection E4 as <-.
    rewrite Eob. pose proof (WC_nn 0 ltac:(lia)). cbn [g_fd set_want]. lia. }
  split; [intros g1 _; apply gmove_refl| intros E; discriminate E].
Qed.

(** gz_error(state, err, NULL) owning only the message's block of the handle's (gzclose_r calls it with the
    buffers and inflate's state already freed). *)
Lemma gz_error_none_k : forall X (g : G) err F FS, msg_ok g ->
  mspec (own_k (oblk (option_map fst (g_msg g)) ++ X) F FS) (gz_error gops g err None)
        (fun g' s mo => own_k X F FS s mo /\ g_self g' = g_self g /\ g_path g' = g_path g /\ g_fd g' = g_fd g).
Proof.
  intros X g err F FS Hmo. unfold gz_error. cbn [gbind gret gfree gmalloc gzops].
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k X F FS s mo /\ g1 = set_msg None g).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; pose proof (Hmo E) as E'; congruence).
      replace (negb (g_err g =? Z_MEM_ERROR)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hne); reflexivity).
      cbv iota. eapply mspec_seq; [apply (g_free_spec_k X p F FS)|].
      intros _. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
    + apply mspec_ret. intros s mo H. split; [exact H|]. rewrite <- Em. symmetry. apply set_msg_same.
  - intros g1. apply mspec_pure. intros ->. cbv zeta. apply mspec_ret. intros s mo H.
    split; [exact H|]. destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); repeat split.
Qed.

(** gzclose_r, the read arm of gzclose: inflate's state and the buffers freed, then the message, the path, the fd
    closed (lps removes its entry) and the handle. *)
Lemma gzclose_r_m : gzclose_r_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                      d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzclose_r_s, gzclose_arm_s. intros Y C g p s0 Hm Hon Hcap.
  unfold gzclose_r. cbn [gret gbind gfree gzops gi_end].
  replace (negb (g_mode g =? GZ_READ)) with false by (rewrite Hm; reflexivity). cbv iota.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & Her & _ & _ & Hzk & (Hfd & _ & _)).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & A11 & A12 & _).
  destruct Hon as (e & He & Hp).
  set (F := gs_fds s0). set (FS := gs_fs s0).
  (* inflate's state and the buffers *)
  eapply mspec_seq with
    (R := own_k (fst (g_self g) :: fst (fst (g_path g)) :: oblk (option_map fst (g_msg g)) ++ Y) F FS).
  { destruct (negb (g_size g =? 0)) eqn:Es.
    - apply negb_true_iff, Z.eqb_neq in Es. destruct (A11 Es) as (is & Ez). rewrite Ez. cbv iota.
      eapply mspec_seq.
      { eapply mspec_seq.
        { eapply mspec_pre; [apply (I_END_K (oblk (b_ptr (g_out g)) ++ oblk (b_ptr (g_in g))
                                              ++ fst (g_self g) :: fst (fst (g_path g))
                                              :: oblk (option_map fst (g_msg g)) ++ Y) F FS is
                                              (proj2 (proj2 (proj2 (proj2 (proj2 Hzk)))) Hm is Ez))|].
          intros s mo [-> ->]. eapply own_k_perm; [| apply own_k_intro; exact Ho].
          rewrite hblk_eq. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Es).
          rewrite Ez. cbn [zblk]. apply perm_close_big. }
        intros _. apply mspec_ret. intros s mo H. exact H. }
      intros _. eapply mspec_seq; [apply g_free_o_spec_k|]. intros _. apply g_free_o_spec_k.
    - apply negb_false_iff, Z.eqb_eq in Es. apply mspec_ret. intros s mo [-> ->].
      eapply own_k_perm; [| apply own_k_intro; exact Ho].
      rewrite hblk_eq, Es, (A10 Es). cbn [Z.eqb zblk app]. rewrite app_nil_r. apply Permutation_refl. }
  intros _. cbv zeta.
  (* gz_error(state, Z_OK, NULL): the message *)
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k (fst (g_self g) :: fst (fst (g_path g)) :: Y) F FS s mo
                                               /\ g_self g1 = g_self g /\ g_path g1 = g_path g /\ g_fd g1 = g_fd g).
  { eapply mspec_pre; [apply (gz_error_none_k (fst (g_self g) :: fst (fst (g_path g)) :: Y) g Z_OK F FS A12)|].
    intros s mo Hk. eapply own_k_perm; [| exact Hk].
    exact (Permutation_app_swap_app [fst (g_self g); fst (fst (g_path g))] (oblk (option_map fst (g_msg g))) Y). }
  intros g1. apply mspec_pointwise. intros s2 mo2 ((Hk2 & E1 & E2) & Esf & Epa & Efd).
  rewrite Epa, Efd, Esf.
  (* the path *)
  eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k (fst (g_self g) :: Y) (fst (g_path g)) F FS)|]|].
  { intros s mo [-> ->]. eapply own_k_perm; [apply perm_swap|]. split; [exact Hk2| split; assumption]. }
  intros _.
  (* close(fd) *)
  unfold c_close. cbn [gbind gret gzops gsys_close].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (fst (g_self g) :: Y) s mo
                                              /\ gs_fds s = fd_remove F (wz (g_fd g)) /\ gs_fs s = FS).
  { apply mspec_pointwise. intros s3 mo3 (Hk3 & E31 & E32).
    eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_close_open (fst (g_self g) :: Y) (g_fd g) s3 e Hfd)|]|].
    - unfold gfd. rewrite E31. exact He.
    - intros s mo [-> ->]. split; [reflexivity| exact Hk3].
    - intros r. cbv zeta. apply mspec_ret. intros s mo (Hk4 & ->). split; [exact Hk4|].
      unfold close_ghost. cbn [set_ghost gs_fds gs_fs]. rewrite E31, E32. split; reflexivity. }
  (* the handle *)
  intros rc. apply mspec_pointwise. intros s4 mo4 (Hk4 & E41 & E42).
  eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k Y (g_self g) (gs_fds s4) (gs_fs s4))|]|].
  { intros s mo [-> ->]. split; [exact Hk4| split; reflexivity]. }
  intros _. apply mspec_ret. intros s mo (Hk5 & E51 & E52).
  split; [exact Hk5|]. split; [rewrite E51, E41; reflexivity| left; rewrite E52, E42; reflexivity].
Qed.


(* ------------------------------------------------------------------------- *)
(* gz_fetch, gz_skip, gz_read on a read handle                               *)
(* ------------------------------------------------------------------------- *)

(** What the read path keeps of a read handle: the blocks' owners, the mode, the fd, a pending seek, and the
    position (never lowered). *)
Definition rdrel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_seek g' = g_seek g
  /\ x_pos (g_x g) <= x_pos (g_x g').

Lemma rdrel_refl : forall g : G, rdrel g g.
Proof. intros g. repeat split. lia. Qed.

Lemma rdrel_trans : forall g1 g2 g3 : G, rdrel g1 g2 -> rdrel g2 g3 -> rdrel g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia].
Qed.

Lemma look_rdrel : forall g g' : G, look_rel g g' -> rdrel g g'.
Proof.
  intros g g' (E1 & E2 & E3 & E4 & _ & _ & _ & _ & E9 & E10 & _).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E9| lia].
Qed.

Lemma upd_pos : forall (g : G) k, x_pos (g_x (PRead.pr_upd g k)) = x_pos (g_x g) + k.
Proof. reflexivity. Qed.

Lemma upd_have : forall (g : G) k, x_have (g_x (PRead.pr_upd g k)) = x_have (g_x g) - k.
Proof. reflexivity. Qed.

Lemma upd_rdrel : forall (g : G) k, 0 <= k -> rdrel g (PRead.pr_upd g k).
Proof. intros g k Hk. repeat split. rewrite upd_pos. lia. Qed.

Lemma past_rdrel : forall g : G, rdrel g (set_past 1 g).
Proof. intros g. repeat split. change (x_pos (g_x g) <= x_pos (g_x g)). lia. Qed.

Lemma hblk_upd : forall (g : G) k, hblk (Some (PRead.pr_upd g k)) = hblk (Some g).
Proof. intros g k. rewrite !hblk_eq. reflexivity. Qed.

Lemma rd_at_upd : forall Y (g : G) k p s0 s mo, rd_at Y g p s0 s mo -> rd_at Y (PRead.pr_upd g k) p s0 s mo.
Proof. intros Y g k p s0 s mo H. exact (rd_at_same dblocks iblocks Y g _ p s0 s mo (hblk_upd g k) eq_refl H). Qed.

Lemma rd_at_past : forall Y (g : G) p s0 s mo, rd_at Y g p s0 s mo -> rd_at Y (set_past 1 g) p s0 s mo.
Proof.
  intros Y g p s0 s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H).
  rewrite !hblk_eq. reflexivity.
Qed.

Lemma rd_at_seek0 : forall Y (g : G) p s0 s mo, rd_at Y g p s0 s mo -> rd_at Y (set_seek 0 g) p s0 s mo.
Proof.
  intros Y g p s0 s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H).
  rewrite !hblk_eq. reflexivity.
Qed.

Lemma rfacts_upd : forall (g : G) k, rfacts g -> 0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX ->
  rfacts (PRead.pr_upd g k).
Proof.
  intros g k (Hm & Her & Hok & Hsrc & Hio & Hz) Hk Hp.
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (Her Hm) as (_ & _ & _ & _ & A5 & _).
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) (PRead.pr_upd_er g k Hgr Hm Hk) _ eq_refl)|].
  split; [exact (PRead.pr_upd_ok g k Hok A5 Hk Hp)|]. split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

Lemma rfacts_past : forall g : G, rfacts g -> rfacts (set_past 1 g).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz).
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) (PRead.pr_past_er g Hgr) _ eq_refl)|].
  split; [exact (PRead.pr_past_ok g Hok)|]. split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** the end of a skip (gz_skip_loop's eof arm): skip 0 (so seek 0, by the law) and
    past set. *)
Lemma rfacts_skip0 : forall g : G, rfacts g -> rfacts (set_past 1 (set_skip14 0 g)).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz).
  split; [exact Hm|]. split; [exact Her|]. split.
  - unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj _ (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    + change (in_int 1). unfold in_int. lia.
    + change (0 <= 0 < 2 ^ 63). lia.
    + reflexivity.
  - split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

Lemma used_ge_pos : forall g : G, gz_ok g -> x_pos (g_x g) <= gz_used g.
Proof.
  intros g Hok. unfold gz_used.
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O16 & _).
  destruct (g_seek g =? 0); lia.
Qed.

(** [h_own] of a read handle from [rfacts], its own blocks, its fd that of [g] and its file still empty. *)
Lemma h_own_rd : forall Y C (g g' : G) s mo, rfacts g' -> g_fd g' = g_fd g -> fd_rangeb (g_fd g) = true ->
  own_g (hblk (Some g') ++ Y) s mo -> rd_emptyb s (g_fd g) = true -> rd_offb s (g_fd g) = true ->
  h_own Y C (Some g') s mo.
Proof.
  intros Y C g g' s mo (Hm & Her & Hok & Hsrc & Hio & Hz & Hst & Hinv) Efd Hfd Ho He Hof.
  split; [exact Ho|]. apply h_ok_read_intro; try assumption; rewrite Efd; assumption.
Qed.

(** an [rd_at] after a call that kept the ghost ([own_k] at the call's entry). *)
Lemma rd_at_k : forall Y (g g' : G) p s0 s mo s' mo', rd_at Y g p s0 s mo -> g_fd g' = g_fd g ->
  own_k (hblk (Some g') ++ Y) (gs_fds s) (gs_fs s) s' mo' -> rd_at Y g' p s0 s' mo'.
Proof.
  intros Y g g' p s0 s mo s' mo' (Ho & He & Hon & Hmv & Hof) Efd (Ho' & E1 & E2).
  destruct (ghost_same_facts s s' (g_fd g) p E1 E2 He Hon) as (He' & Hon' & Hmv').
  split; [exact Ho'|]. rewrite Efd. split; [exact He'|]. split; [exact Hon'|].
  split; [exact (gmove_trans _ _ _ _ _ Hmv Hmv')| exact (offb_same s s' (g_fd g) E1 Hof)].
Qed.

(** zlib 1.4: gz_error(state, Z_BUF_ERROR, "unexpected end of file") on a GZIP read handle at the end of the file,
    with nothing in [out]. *)
Lemma rfacts_buf : forall (g g' : G), rfacts g -> g_how g = GZIP -> g_eof g <> 0 -> x_have (g_x g) = 0 ->
  err_result g Z_BUF_ERROR g' -> msg_ok g' ->
  rfacts g' /\ look_rel g g' /\ g_eof g' = g_eof g /\ g_size g' = g_size g
  /\ s_aout (g_strm g') = s_aout (g_strm g) /\ s_nout (g_strm g') = s_nout (g_strm g) /\ g_how g' = g_how g.
Proof.
  intros g g' (Hm & Her & Hok & Hsrc & Hio & Hz & Hst) Hhow Heof Hh0 (h & e & m' & -> & He & Hh) Hmo.
  pose proof (Her Hm) as (_ & _ & _ & A4 & _).
  assert (Eh : h = 0) by (destruct Hh as [-> | ->]; [reflexivity| exact Hh0]). subst h.
  assert (E1 : g_eof g = 1) by (destruct A4 as [E|E]; [contradiction| exact E]).
  assert (Hie : in_int e) by (destruct He as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia).
  split; [| split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; reflexivity]]]]].
  - split; [exact Hm|].
    split; [exact (PDecomp.pd_ge_er g 0 e m' Her Hm He (fun _ => conj E1 Hhow) (or_introl eq_refl) Hmo)|].
    split; [exact (PDecomp.pd_ge_ok g 0 e m' Hok (or_introl eq_refl) Hie)|].
    split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
  - repeat split; first [left; reflexivity | symmetry; exact Hh0].
Qed.

(** gz_fetch's GZIP arm sets [avail_out] / [next_out] to the whole of [out] first. *)
Lemma rfacts_out : forall g : G, rfacts g ->
  rfacts (set_nout 0 (set_aout (g_size g * 2) g)) /\ look_rel g (set_nout 0 (set_aout (g_size g * 2) g)).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz & Hst).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|]. split; [exact Her|]. split.
  - unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj _ (conj _
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    + change (0 <= 0 <= 2 * g_size g). lia.
    + change (0 <= g_size g * 2 < 2 ^ 32 /\ (g_mode g <> GZ_READ -> g_size g * 2 <= 2 * g_size g)). split; lia.
  - split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
Qed.

(** zlib 1.4: gz_decomp on a GZIP read handle at the empty file (gz_fetch's GZIP arm): gz_avail reads nothing, so
    "unexpected end of file" (Z_BUF_ERROR, again being 0), and nothing is produced. *)
Lemma gz_decomp_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> g_how g = GZIP ->
  x_have (g_x g) = 0 -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> 0 <= s_nout (g_strm g) <= 2 * g_size g ->
  mspec (rd_at Y g p s0) (gz_decomp gops gfuel g false)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ look_rel g (fst (fst r))
                       /\ snd r = 0 /\ g_eof (fst (fst r)) <> 0 /\ g_size (fst (fst r)) <> 0
                       /\ x_have (g_x (fst (fst r))) = 0 /\ g_how (fst (fst r)) = GZIP).
Proof.
  intros Y g p s0 Hrf Hfd Hhow Hh0 Herr Hno.
  pose proof Hrf as (Hm & Her & Hgok & _).
  pose proof (Her Hm) as (A1 & _ & Hain & A4 & _ & _ & _ & _ & _ & _ & _ & A12 & _ & _ & _ & Hag).
  assert (Hsz : g_size g <> 0)
    by (destruct A1 as [E|(_ & _ & E)]; [rewrite Hhow in E; unfold GZIP, LOOK in E; lia| exact E]).
  unfold gz_decomp. cbv zeta.
  eapply mspec_bind with (Q1 := fun x s mo => rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
      /\ look_rel g (fst (fst x)) /\ snd (fst x) = [] /\ snd x = Z_OK /\ g_eof (fst (fst x)) <> 0
      /\ s_aout (g_strm (fst (fst x))) = s_aout (g_strm g) /\ s_nout (g_strm (fst (fst x))) = s_nout (g_strm g)
      /\ g_size (fst (fst x)) = g_size g /\ g_how (fst (fst x)) = GZIP).
  2:{ intros [[g1 acc] rc]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo (Hrd1 & Hrf1 & Hlr1 & -> & -> & Heof1 & Eao & Eno & Esz & Ehow1).
      cbv beta zeta. rewrite Eao. replace (s_aout (g_strm g) - s_aout (g_strm g)) with 0 by lia.
      change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
      apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
      replace (s_nout (g_strm (set_have 0 g1)) - 0) with (s_nout (g_strm g)) by (cbn [g_strm set_have set_x]; lia).
      pose proof Hrf1 as (Hm1 & Her1 & Hok1 & Hsrc1 & Hio1 & Hz1 & Hst1).
      split.
      { refine (rd_at_same dblocks iblocks Y g1 _ p s0 s mo _ eq_refl Hrd1). rewrite !hblk_eq. reflexivity. }
      split.
      { split; [exact Hm1|]. split; [exact (PDecomp.pd_er_h g1 (s_nout (g_strm g)) Her1)|].
        split; [apply PDecomp.pd_ok_h; [exact Hok1| rewrite Esz; exact Hno]|].
        split; [exact Hsrc1|]. split; [exact Hio1|]. split; [exact Hz1| exact Hst1]. }
      split.
      { destruct Hlr1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & _).
        refine (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 (conj E10 _)))))))))).
        exact (eq_sym Hh0). }
      split; [reflexivity|]. split; [exact Heof1|]. split; [change (g_size g1 <> 0); rewrite Esz; exact Hsz|].
      split; [reflexivity| exact Ehow1]. }
  pose proof fuel_pos as FP. destruct gfuel as [|n]; [lia|].
  cbn [gz_decomp_loop gbind gret gzops]. rewrite Hain. cbn [Z.eqb].
  eapply mspec_bind; [apply (gz_avail_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                               i_init2 i_inflate i_reset i_end (S n) Y g p s0 ltac:(lia) Hm Her Hsz Hfd)|].
  intros [ga ra]. apply mspec_pointwise. intros s mo Hav. cbn [fst snd] in Hav.
  destruct Hav as [(-> & -> & Hn1 & Hn2 & Hrd')|[(-> & -> & Heof & Hrd')|(-> & -> & Hrd')]].
  - exfalso. destruct Herr as [E|E]; [exact (Hn1 E)| exact (Hn2 E)].
  - (* eof already: gz_error(Z_BUF_ERROR) at once *)
    cbn [Z.eqb Pos.eqb]. rewrite Hain. cbn [Z.eqb]. rewrite Hag. cbn [Z.eqb].
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y g Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s) (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrd'). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf g g' Hrf Hhow Heof Hh0 Herr' Hmo') as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y g g' p s0 s mo s' mo' Hrd' (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact Hlr'|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite Eeof'; exact Heof|]. split; [exact Eao'|]. split; [exact Eno'|].
    split; [exact Esz'| rewrite Ehow'; exact Hhow].
  - (* the read of 0 bytes ([PAvail.pa_after]), then gz_error(Z_BUF_ERROR) *)
    destruct (rfacts_after g Hrf) as (Hrfa & Hlra).
    assert (Hrda : rd_at Y (PAvail.pa_after g) p s0 s mo)
      by exact (rd_at_same dblocks iblocks Y g _ p s0 s mo (hblk_pa_after dblocks iblocks g) eq_refl Hrd').
    cbn [Z.eqb Pos.eqb].
    replace (s_ain (g_strm (PAvail.pa_after g)) =? 0) with true by reflexivity. cbv beta iota.
    replace (g_again (PAvail.pa_after g) =? 0) with true by reflexivity. cbv beta iota.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y (PAvail.pa_after g) Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s)
                                  (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrda). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf (PAvail.pa_after g) g' Hrfa Hhow ltac:(change (1 <> 0); lia) Hh0 Herr' Hmo')
      as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y (PAvail.pa_after g) g' p s0 s mo s' mo' Hrda (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact (look_rel_trans _ _ _ Hlra Hlr')|]. split; [reflexivity|].
    split; [reflexivity|]. split; [rewrite Eeof'; change (1 <> 0); lia|]. split; [exact Eao'|]. split; [exact Eno'|].
    split; [exact Esz'| rewrite Ehow'; exact Hhow].
Qed.

(** zlib 1.4: gz_fetch's loop on a GZIP read handle at the empty file: one decompress that produces nothing. *)
Lemma fetch_gz : forall n Y (g : G) p s0, (1 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true -> g_how g = GZIP ->
  x_have (g_x g) = 0 -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  mspec (rd_at Y g p s0) (gz_fetch_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ snd r = 0 /\ g_eof (fst r) <> 0 /\ g_size (fst r) <> 0 /\ x_have (g_x (fst r)) = 0).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hhow Hh0 Herr. destruct n as [|n]; [lia|].
  destruct (rfacts_out g Hrf) as (Hrfo & Hlro).
  pose proof Hrf as (Hm & _ & Hgok & _).
  assert (Hsz6 : 0 <= g_size g < 2 ^ 31) by (unfold gz_ok in Hgok; tauto).
  cbn [gz_fetch_loop gbind gret gzops]. rewrite Hhow.
  replace (GZIP =? LOOK) with false by reflexivity. replace (GZIP =? COPY) with false by reflexivity.
  replace (GZIP =? GZIP) with true by reflexivity. cbv beta iota zeta.
  eapply mspec_bind with (Q1 := fun x s mo => snd x = false /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo
      /\ rfacts (fst (fst x)) /\ look_rel g (fst (fst x)) /\ g_eof (fst (fst x)) <> 0 /\ g_size (fst (fst x)) <> 0
      /\ x_have (g_x (fst (fst x))) = 0 /\ s_ain (g_strm (fst (fst x))) = 0).
  2:{ intros [[g1 r1] d]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo (-> & -> & Hrd1 & Hrf1 & Hlr1 & Heof1 & Hsz1 & Hh1 & Hain1).
      cbv beta iota. rewrite Hh1, Hain1.
      replace (g_eof g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Heof1). cbn [Z.eqb andb orb negb].
      apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
      split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hlr1|]. split; [reflexivity|].
      split; [exact Heof1|]. split; [exact Hsz1| exact Hh1]. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (gz_decomp_rd Y (set_nout 0 (set_aout (g_size g * 2) g)) p s0 Hrfo Hfd Hhow Hh0 Herr
                                ltac:(cbn [g_strm set_nout set_aout set_strm s_nout g_size]; lia))|].
    intros s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H). rewrite !hblk_eq. reflexivity. }
  intros [[gb acc] rb]. apply mspec_pointwise. intros s mo (Hrdb & Hrfb & Hlrb & Erb & Heofb & Hszb & Hhb & Hhowb).
  cbn [fst snd] in *. subst rb. cbn [Z.eqb Pos.eqb].
  apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
  pose proof Hrfb as (Hmb & Herb & _). pose proof (Herb Hmb) as (_ & _ & Hainb & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrdb|]. split; [exact Hrfb|].
  split; [exact (look_rel_trans _ _ _ Hlro Hlrb)|]. split; [exact Heofb|]. split; [exact Hszb|].
  split; [exact Hhb| exact Hainb].
Qed.

(** gz_fetch's loop on a read handle with nothing in [out] (zlib 1.4): gz_look, then (the 'G' arm) one decompress;
    the file is empty, so it ends at eof, or with a fatal error. *)
Lemma gz_fetch_loop_rd : forall n Y (g : G) p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  mspec (rd_at Y g p s0) (gz_fetch_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ ((snd r = 0 /\ g_eof (fst r) <> 0 /\ g_size (fst r) <> 0) \/ snd r = -1)).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hh0 Herr.
  pose proof Hrf as (Hm & Her & _). pose proof (Her Hm) as (A1 & _).
  destruct A1 as [Hlook|(Hgz & _ & _)].
  2:{ eapply mspec_conseq; [apply (fetch_gz n Y g p s0 ltac:(lia) Hrf Hfd Hgz Hh0 Herr)| intros s mo H; exact H|].
      intros r s mo (H1 & H2 & H3 & H4 & H5 & H6 & _). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
      left. split; [exact H4|]. split; [exact H5| exact H6]. }
  destruct n as [|n]; [lia|].
  cbn [gz_fetch_loop gbind gret gzops]. rewrite Hlook. replace (LOOK =? LOOK) with true by reflexivity. cbv beta iota.
  eapply mspec_bind with (Q1 := fun x s mo =>
      (snd x = true /\ (rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x)) /\ look_rel g (fst (fst x))
         /\ ((snd (fst x) = 0 /\ g_eof (fst (fst x)) <> 0 /\ g_size (fst (fst x)) <> 0) \/ snd (fst x) = -1)))
      \/ (snd x = false /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
          /\ look_rel g (fst (fst x)) /\ g_how (fst (fst x)) = GZIP /\ g_size (fst (fst x)) <> 0
          /\ g_err (fst (fst x)) = g_err g)).
  2:{ intros [[g1 r1] d]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo [(-> & HQ)|(-> & -> & Hrd1 & Hrf1 & Hlr1 & Hgz1 & Hsz1 & Eerr1)].
      - cbv beta iota. apply mspec_ret. intros s' mo' [-> ->]. exact HQ.
      - cbv beta iota.
        pose proof Hlr1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & _ & _ & Eh1).
        pose proof Hrf1 as (Hm1 & Her1 & _). pose proof (Her1 Hm1) as (_ & _ & Hain1 & _).
        rewrite Eh1, Hh0, Hain1. cbn [Z.eqb andb negb].
        destruct (g_eof g1 =? 0) eqn:Ee1; cbn [orb andb].
        + (* nothing read yet: the GZIP arm *)
          eapply mspec_conseq; [apply (fetch_gz n Y g1 p s0 ltac:(lia) Hrf1 ltac:(rewrite Efd1; exact Hfd) Hgz1
                                 ltac:(rewrite Eh1; exact Hh0) ltac:(rewrite Eerr1; exact Herr))| |].
          * intros s' mo' [-> ->]. exact Hrd1.
          * intros r s' mo' (H1 & H2 & H3 & H4 & H5 & H6 & _). split; [exact H1|]. split; [exact H2|].
            split; [exact (look_rel_trans _ _ _ Hlr1 H3)|]. left. split; [exact H4|]. split; [exact H5| exact H6].
        + apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
          split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hlr1|]. left. split; [reflexivity|].
          split; [apply Z.eqb_neq; exact Ee1| exact Hsz1]. }
  eapply mspec_bind; [apply (gz_look_rd Y g p s0 Hrf Hfd)|].
  intros [ga ra]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd' & Hrf' & Hlr & Hres).
  pose proof Hrf' as (Hm' & Her' & _).
  destruct Hres as [(-> & Hsz & Eerr & Heof)|[(-> & Hsz & Eerr & Hgz)|(-> & _)]].
  - cbn [Z.eqb Pos.eqb].
    destruct (g_how ga =? LOOK) eqn:El; apply mspec_ret; intros s' mo' [-> ->]; cbn [fst snd].
    + left. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr|].
      left. split; [reflexivity|]. split; [exact Heof| exact Hsz].
    + right. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|].
      split; [exact Hlr|]. split; [| split; [exact Hsz| exact Eerr]].
      destruct (Her' Hm') as ([E|(E & _)] & _); [apply Z.eqb_neq in El; contradiction| exact E].
  - cbn [Z.eqb Pos.eqb]. rewrite Hgz. replace (GZIP =? LOOK) with false by reflexivity. cbv beta iota.
    apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    right. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|].
    split; [exact Hlr|]. split; [exact Hgz|]. split; [exact Hsz| exact Eerr].
  - cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    left. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr| right; reflexivity].
Qed.

(** gz_fetch (zlib 1.4): after a serious error, -1 at once; else its loop. *)
Lemma gz_fetch_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gz_fetch gops gfuel g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ ((snd r = 0 /\ g_eof (fst r) <> 0 /\ g_size (fst r) <> 0) \/ snd r = -1)).
Proof.
  intros Y g p s0 Hrf Hfd Hh0. unfold gz_fetch.
  pose proof Hrf as (Hm & Her & _).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  rewrite Hag. cbn [Z.eqb].
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eok; cbn [negb andb].
  - apply (gz_fetch_loop_rd gfuel Y g p s0 ltac:(pose proof fuel_pos; lia) Hrf Hfd Hh0).
    apply orb_true_iff in Eok. destruct Eok as [E|E]; apply Z.eqb_eq in E; [left| right]; exact E.
  - apply mspec_ret. intros s mo H. split; [exact H|]. split; [exact Hrf|].
    split; [apply look_rel_refl| right; reflexivity].
Qed.

(** What zlib 1.4's skip keeps of a read handle: the blocks' owners, the mode, the fd; the position not lowered, the
    position used (with a pending skip) not grown. *)
Definition skrel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ x_pos (g_x g) <= x_pos (g_x g') /\ gz_used g' <= gz_used g.

Lemma skrel_trans : forall g1 g2 g3 : G, skrel g1 g2 -> skrel g2 g3 -> skrel g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; lia.
Qed.

Lemma look_skrel : forall g g' : G, look_rel g g' -> skrel g g'.
Proof.
  intros g g' (E1 & E2 & E3 & E4 & _ & _ & _ & E8 & E9 & E10 & _).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [lia|].
  unfold gz_used. rewrite E8, E9, E10. lia.
Qed.

Lemma used_skip0 : forall g : G, gz_used (set_past 1 (set_skip14 0 g)) = x_pos (g_x g).
Proof. intros g. unfold gz_used. cbn. lia. Qed.

(** zlib 1.4: at the end of input inside a gzip member with no error yet, "unexpected end of file" (gz_skip's and
    gz_read's eof arms). *)
Lemma eof_err_rd : forall Y (g : G) p s0, rfacts g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  mspec (rd_at Y g p s0)
    (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
     else gret gops g)
    (fun g' s mo => rd_at Y g' p s0 s mo /\ rfacts g' /\ look_rel g g' /\ g_eof g' = g_eof g /\ g_size g' = g_size g
                    /\ g_past g' = g_past g).
Proof.
  intros Y g p s0 Hrf Hh0 Heof. pose proof Hrf as (Hm & Her & _).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12 & _).
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ec.
  - apply andb_true_iff in Ec as [Eh _]. apply Z.eqb_eq in Eh.
    apply mspec_pointwise. intros s mo Hrd.
    eapply mspec_conseq; [apply (gz_error_m Y g Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s) (gs_fs s) A12)| |].
    + intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrd).
    + intros g' s' mo' (Hk & Herr' & Hmo' & _).
      destruct (rfacts_buf g g' Hrf Eh Heof Hh0 Herr' Hmo') as (Hrf' & Hlr' & Eeof' & Esz' & _ & _ & _).
      split; [exact (rd_at_k Y g g' p s0 s mo s' mo' Hrd (proj1 (proj2 (proj2 Hlr'))) Hk)|].
      split; [exact Hrf'|]. split; [exact Hlr'|]. split; [exact Eeof'|]. split; [exact Esz'|].
      destruct Herr' as (h & e & m' & -> & _). reflexivity.
  - cbn [gret gzops]. apply mspec_ret. intros s mo H. split; [exact H|]. split; [exact Hrf|].
    split; [apply look_rel_refl|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** zlib 1.4's gz_skip_loop at the end of the file (nothing in [out], eof set): past set, skip 0. *)
Lemma skip_eof14 : forall n Y (g : G) p s0, (1 <= n)%nat -> rfacts g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  mspec (rd_at Y g p s0) (gz_skip_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros n Y g p s0 Hn Hrf Hh He. destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & Hgok & _). pose proof (Her Hm) as (_ & _ & Hain & _).
  cbn [gz_skip_loop gbind gret gzops]. rewrite Hh, Hain.
  replace (negb (g_eof g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact He).
  cbn [Z.eqb negb andb].
  eapply mspec_bind with (Q1 := fun x s mo => snd x = true /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo
       /\ rfacts (fst (fst x)) /\ skrel g (fst (fst x)) /\ g_skip (fst (fst x)) = 0
       /\ g_size (fst (fst x)) = g_size g).
  2:{ intros [[g1 r1] st]. cbn [fst snd]. apply mspec_pointwise. intros s mo (-> & -> & Hrd1 & Hrf1 & Hsk1 & Es1 & Esz1).
      cbv beta iota. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
      split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hsk1|]. split; [left; reflexivity|].
      split; [intros _; exact Es1| intros _ Hs; rewrite Esz1; exact Hs]. }
  eapply mspec_bind; [apply (eof_err_rd Y g p s0 Hrf Hh He)|].
  intros g'. apply mspec_ret. intros s mo (Hrd' & Hrf' & Hlr' & Eeof' & Esz' & Epa'). cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|].
  split; [refine (rd_at_same dblocks iblocks Y g' _ p s0 s mo _ eq_refl Hrd'); rewrite !hblk_eq; reflexivity|].
  split; [exact (rfacts_skip0 g' Hrf')|].
  split; [| split; [reflexivity| exact Esz']].
  destruct Hlr' as (E1 & E2 & E3 & E4 & _ & _ & _ & _ & _ & E10 & _).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
  split; [change (x_pos (g_x g) <= x_pos (g_x g')); lia|].
  rewrite used_skip0, E10. exact (used_ge_pos g Hgok).
Qed.

(** zlib 1.4's gz_skip_loop with nothing in [out]: the end of the file, or a fetch (which reads nothing) and then the
    end, or the fetch's fatal error. *)
Lemma skip_B14 : forall n Y (g : G) p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gz_skip_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hh.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He0].
  2:{ exact (skip_eof14 n Y g p s0 ltac:(lia) Hrf Hh He0). }
  destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & Hgok & _). pose proof (Her Hm) as (_ & _ & Hain & _).
  cbn [gz_skip_loop gbind gret gzops]. rewrite Hh, Hain, He0. cbn [Z.eqb negb andb].
  eapply mspec_bind with (Q1 := fun x s mo =>
     (snd x = true /\ snd (fst x) = -1 /\ rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
      /\ skrel g (fst (fst x)))
     \/ (snd x = false /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
         /\ look_rel g (fst (fst x)) /\ g_eof (fst (fst x)) <> 0 /\ g_size (fst (fst x)) <> 0)).
  2:{ intros [[g1 r1] st]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo [(-> & -> & Hrd1 & Hrf1 & Hsk1)|(-> & -> & Hrd1 & Hrf1 & Hlr1 & Heof1 & Hsz1)].
      - cbv beta iota. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hsk1|]. split; [right; reflexivity|].
        split; intros E; exfalso; apply E; reflexivity.
      - cbv beta iota.
        pose proof Hlr1 as (_ & _ & _ & _ & _ & _ & _ & Esk1 & Ese1 & Epos1 & Eh1).
        destruct (g_skip g1 =? 0) eqn:Esk0.
        + apply Z.eqb_eq in Esk0. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
          split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact (look_skrel _ _ Hlr1)|].
          split; [left; reflexivity|]. split; [intros _; exact Esk0| intros _ _; exact Hsz1].
        + eapply mspec_conseq; [apply (skip_eof14 n Y g1 p s0 ltac:(lia) Hrf1 ltac:(rewrite Eh1; exact Hh) Heof1)|
                                intros s' mo' [-> ->]; exact Hrd1|].
          intros r s' mo' (H1 & H2 & H3 & H4 & H5 & H6).
          split; [exact H1|]. split; [exact H2|]. split; [exact (skrel_trans _ _ _ (look_skrel _ _ Hlr1) H3)|].
          split; [exact H4|]. split; [exact H5| intros E _; exact (H6 E Hsz1)]. }
  eapply mspec_bind; [apply (gz_fetch_rd Y g p s0 Hrf Hfd Hh)|].
  intros [ga ra]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd' & Hrf' & Hlr & Hres).
  pose proof Hlr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eha).
  rewrite Eha, Hh.
  destruct Hres as [(-> & Heofa & Hsza)| ->].
  - cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    right. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|].
    split; [exact Hlr|]. split; [exact Heofa| exact Hsza].
  - cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    left. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'| exact (look_skrel _ _ Hlr)].
Qed.

(** zlib 1.4's gz_skip_loop: what [out] holds is skipped first ([gz_skip_have]); then as [skip_B14]. *)
Lemma skip_C14 : forall n Y (g : G) p s0, (3 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true -> g_skip g <> 0 ->
  x_pos (g_x g) + g_skip g <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_skip_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hs0 Hp. pose proof Hrf as (Hm & Her & Hgok & Hsrc & Hio & Hz).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh|Hh].
  { exact (skip_B14 n Y g p s0 ltac:(lia) Hrf Hfd Hh). }
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (Her Hm) as (_ & _ & _ & _ & A5 & _).
  assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
  assert (Hsk : 0 <= g_skip g) by (unfold gz_ok in Hgok; tauto).
  pose proof (gz_ok_seek g Hgok) as Hse.
  destruct n as [|n]; [lia|].
  cbn [gz_skip_loop gbind gret gzops]. rewrite (proj2 (Z.eqb_neq _ _) Hh). cbn [negb].
  rewrite PRead.pr_skip_have_eq.
  set (k := Z.min (g_skip g) (x_have (g_x g))).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= g_skip g) by (unfold k; lia).
  set (g1 := PRead.ps_upd g k).
  assert (Hrf1 : rfacts g1).
  { split; [exact Hm|].
    split; [exact (proj1 (GzReadContracts.gz_er_api _) (PRead.ps_upd_er g k Hgr Hm (proj1 Hk)) _ eq_refl)|].
    split; [exact (PRead.ps_upd_ok g k Hgok A5 (proj1 Hk) (proj2 Hk) ltac:(lia))|].
    split; [exact Hsrc|]. split; [exact Hio| exact Hz]. }
  assert (Hsk1 : skrel g g1).
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [change (x_pos (g_x g) <= x_pos (g_x g) + k); lia|].
    unfold gz_used. rewrite Hse. change (x_pos (g_x g1)) with (x_pos (g_x g) + k).
    change (g_seek g1) with (if g_skip g - k =? 0 then 0 else 1). change (g_skip g1) with (g_skip g - k).
    destruct (Z.eqb_spec (g_skip g) 0) as [E0|E0]; [lia|]. cbn [Z.eqb].
    destruct (Z.eqb_spec (g_skip g - k) 0) as [E1|E1]; cbn [Z.eqb]; lia. }
  assert (Hrdk : forall s mo, rd_at Y g p s0 s mo -> rd_at Y g1 p s0 s mo).
  { intros s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H). rewrite !hblk_eq. reflexivity. }
  eapply mspec_bind with (Q1 := fun x s mo => x = (g1, 0, false) /\ rd_at Y g p s0 s mo).
  { apply mspec_ret. intros s mo H. split; [reflexivity| exact H]. }
  intros x. apply mspec_pointwise. intros s mo (-> & H). cbv beta iota.
  change (g_skip g1 =? 0) with ((g_skip g - k) =? 0).
  destruct (Z.eqb_spec (g_skip g - k) 0) as [E0|E0].
  - apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    split; [exact (Hrdk s mo H)|]. split; [exact Hrf1|]. split; [exact Hsk1|]. split; [left; reflexivity|].
    split; [intros _; exact E0| intros _ Hs; exact Hs].
  - (* [out] emptied: skip_B14 from there *)
    assert (Ek : k = x_have (g_x g)) by (unfold k in *; lia).
    eapply mspec_conseq; [apply (skip_B14 n Y g1 p s0 ltac:(lia) Hrf1 Hfd ltac:(change (x_have (g_x g) - k = 0); lia))|
                          intros s' mo' [-> ->]; exact (Hrdk s mo H)|].
    intros r s' mo' (H1 & H2 & H3 & H4 & H5 & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact (skrel_trans _ _ _ Hsk1 H3)|].
    split; [exact H4|]. split; [exact H5| exact H6].
Qed.

(** zlib 1.4's gz_skip_pending: a pending skip consumed ([gz_skip]); the position used not grown. *)
Lemma skip_pending_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> gz_used g <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_skip_pending gops gfuel g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros Y g p s0 Hrf Hfd Hu. pose proof Hrf as (Hm & Her & Hgok & _). unfold gz_skip_pending. cbn [gret gzops].
  pose proof (gz_ok_seek g Hgok) as Hse.
  destruct (negb (g_skip g =? 0)) eqn:Es.
  - apply negb_true_iff, Z.eqb_neq in Es. unfold gz_skip.
    assert (Hu' : x_pos (g_x g) + g_skip g <= POS_MAX).
    { unfold gz_used in Hu. rewrite Hse in Hu. destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; [contradiction|].
      cbn [Z.eqb] in Hu. exact Hu. }
    exact (skip_C14 gfuel Y g p s0 ltac:(pose proof fuel_pos; lia) Hrf Hfd Es Hu').
  - apply negb_false_iff, Z.eqb_eq in Es. apply mspec_ret. intros s mo H. cbn [fst snd].
    split; [exact H|]. split; [exact Hrf|].
    split; [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; lia|].
    split; [left; reflexivity|]. split; [intros _; exact Es| intros _ Hs; exact Hs].
Qed.

(** x.have cleared on a read handle (gz_decomp's [x.have] after a decompress into the
    caller's buffer). *)
Lemma rfacts_h0 : forall g : G, rfacts g -> rfacts (set_have 0 g).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz & Hst).
  assert (Hx : 0 <= x_next (g_x g) <= 2 * g_size g) by (unfold gz_ok in Hok; tauto).
  change (set_have 0 g) with (PDecomp.pd_h (x_next (g_x g)) g).
  split; [exact Hm|]. split; [exact (PDecomp.pd_er_h g _ Her)|].
  split; [exact (PDecomp.pd_ok_h g _ Hok Hx)|]. split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
Qed.

Lemma h0_look : forall g : G, x_have (g_x g) = 0 -> look_rel g (set_have 0 g).
Proof. intros g H. repeat split; first [left; reflexivity | symmetry; exact H]. Qed.

Lemma h0_rdrel : forall g : G, rdrel g (set_have 0 g).
Proof. intros g. repeat split. change (x_pos (g_x g) <= x_pos (g_x g)). lia. Qed.

(** zlib 1.4: gz_read's large GZIP arm sets [avail_out] to the length wanted ([k < 2^32]). *)
Lemma rfacts_aout : forall (g : G) k, rfacts g -> 0 <= k < 2 ^ 32 -> rfacts (set_aout k g) /\ look_rel g (set_aout k g).
Proof.
  intros g k (Hm & Her & Hok & Hsrc & Hio & Hz & Hst) Hk.
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|]. split; [exact Her|]. split.
  - unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj _
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    change (0 <= k < 2 ^ 32 /\ (g_mode g <> GZ_READ -> k <= 2 * g_size g)). split; [lia| intros E; contradiction].
  - split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
Qed.

(** zlib 1.4: gz_decomp into the caller's buffer (gz_read's large GZIP arm) on a read handle at the empty file:
    gz_avail reads nothing, so "unexpected end of file" (Z_BUF_ERROR) and 0; or -1 after a fatal error already.
    Nothing is produced. *)
Lemma gz_decomp_rdu : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> g_how g = GZIP ->
  x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gz_decomp gops gfuel g true)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ look_rel g (fst (fst r))
                       /\ x_have (g_x (fst (fst r))) = 0
                       /\ ((snd r = 0 /\ g_eof (fst (fst r)) <> 0) \/ snd r = -1)).
Proof.
  intros Y g p s0 Hrf Hfd Hhow Hh0.
  pose proof Hrf as (Hm & Her & Hgok & _).
  pose proof (Her Hm) as (A1 & _ & Hain & A4 & _ & _ & _ & _ & A9 & _ & _ & A12 & _ & _ & _ & Hag).
  assert (Hsz : g_size g <> 0)
    by (destruct A1 as [E|(_ & _ & E)]; [rewrite Hhow in E; unfold GZIP, LOOK in E; lia| exact E]).
  unfold gz_decomp. cbv zeta.
  eapply mspec_bind with (Q1 := fun x s mo => rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
      /\ look_rel g (fst (fst x)) /\ s_aout (g_strm (fst (fst x))) = s_aout (g_strm g)
      /\ ((snd x = Z_OK /\ g_eof (fst (fst x)) <> 0) \/ (snd x <> Z_OK /\ snd x <> Z_STREAM_END))).
  2:{ intros [[g1 acc] rc]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo (Hrd1 & Hrf1 & Hlr1 & Eao & Hrc).
      cbv beta zeta. rewrite Eao. replace (s_aout (g_strm g) - s_aout (g_strm g)) with 0 by lia.
      assert (Hh1 : x_have (g_x g1) = 0)
        by (destruct Hlr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E11); rewrite E11; exact Hh0).
      assert (Hrd2 : rd_at Y (set_have 0 g1) p s0 s mo).
      { refine (rd_at_same dblocks iblocks Y g1 _ p s0 s mo _ eq_refl Hrd1). rewrite !hblk_eq. reflexivity. }
      pose proof (look_rel_trans _ _ _ Hlr1 (h0_look g1 Hh1)) as Hlr2.
      destruct Hrc as [(-> & Heof1)|(Hn1 & Hn2)].
      - change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
        apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Hrd2|]. split; [exact (rfacts_h0 g1 Hrf1)|]. split; [exact Hlr2|].
        split; [reflexivity|]. left. split; [reflexivity| exact Heof1].
      - rewrite (proj2 (Z.eqb_neq _ _) Hn2), (proj2 (Z.eqb_neq _ _) Hn1). cbv beta iota.
        apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Hrd2|]. split; [exact (rfacts_h0 g1 Hrf1)|]. split; [exact Hlr2|].
        split; [reflexivity| right; reflexivity]. }
  pose proof fuel_pos as FP. destruct gfuel as [|n]; [lia|].
  cbn [gz_decomp_loop gbind gret gzops]. rewrite Hain. cbn [Z.eqb].
  eapply mspec_bind; [apply (gz_avail_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                               i_init2 i_inflate i_reset i_end (S n) Y g p s0 ltac:(lia) Hm Her Hsz Hfd)|].
  intros [ga ra]. apply mspec_pointwise. intros s mo Hav. cbn [fst snd] in Hav.
  destruct Hav as [(-> & -> & Hn1 & Hn2 & Hrd')|[(-> & -> & Heof & Hrd')|(-> & -> & Hrd')]].
  - (* a fatal error already: gz_avail gives -1, the handle as it was *)
    cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    split; [exact Hrd'|]. split; [exact Hrf|]. split; [apply look_rel_refl|]. split; [reflexivity|].
    right. split; [exact Hn1|]. clear -A9 Hn1 Hn2.
    unfold Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR, Z_STREAM_END in *. lia.
  - (* eof already: gz_error(Z_BUF_ERROR) at once *)
    cbn [Z.eqb Pos.eqb]. rewrite Hain. cbn [Z.eqb]. rewrite Hag. cbn [Z.eqb].
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y g Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s) (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrd'). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf g g' Hrf Hhow Heof Hh0 Herr' Hmo') as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y g g' p s0 s mo s' mo' Hrd' (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact Hlr'|]. split; [exact Eao'|].
    left. split; [reflexivity| rewrite Eeof'; exact Heof].
  - (* the read of 0 bytes ([PAvail.pa_after]), then gz_error(Z_BUF_ERROR) *)
    destruct (rfacts_after g Hrf) as (Hrfa & Hlra).
    assert (Hrda : rd_at Y (PAvail.pa_after g) p s0 s mo)
      by exact (rd_at_same dblocks iblocks Y g _ p s0 s mo (hblk_pa_after dblocks iblocks g) eq_refl Hrd').
    cbn [Z.eqb Pos.eqb].
    replace (s_ain (g_strm (PAvail.pa_after g)) =? 0) with true by reflexivity. cbv beta iota.
    replace (g_again (PAvail.pa_after g) =? 0) with true by reflexivity. cbv beta iota.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y (PAvail.pa_after g) Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s)
                                  (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrda). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf (PAvail.pa_after g) g' Hrfa Hhow ltac:(change (1 <> 0); lia) Hh0 Herr' Hmo')
      as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y (PAvail.pa_after g) g' p s0 s mo s' mo' Hrda (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact (look_rel_trans _ _ _ Hlra Hlr')|]. split; [exact Eao'|].
    left. split; [reflexivity| rewrite Eeof'; change (1 <> 0); lia].
Qed.

(** zlib 1.4's gz_read loop, one copy out of [out] (it stops after it on [len] reached or a deferred error). *)
Lemma read_step14 : forall n (g : G) len acc, x_have (g_x g) <> 0 -> 0 < len < 2 ^ 31 ->
  gz_read_loop gops gfuel (S n) g len acc =
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then gret gops (PRead.pr_upd g (Z.min len (x_have (g_x g))),
                   acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                   len - Z.min len (x_have (g_x g)))
   else gz_read_loop gops gfuel n (PRead.pr_upd g (Z.min len (x_have (g_x g)))) (len - Z.min len (x_have (g_x g)))
          (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))).
Proof.
  intros n g len acc Hh Hl. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite (proj2 (Z.eqb_neq _ _) Hh). reflexivity.
Qed.

(** zlib 1.4's gz_read loop at the end of the file: "unexpected end of file" inside a gzip member, then it stops. *)
Lemma read_eof14 : forall n Y (g : G) len acc p s0, (1 <= n)%nat -> rfacts g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  mspec (rd_at Y g p s0) (gz_read_loop gops gfuel n g len acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) = x_pos (g_x g)).
Proof.
  intros n Y g len acc p s0 Hn Hrf Hh He. destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & _). pose proof (Her Hm) as (_ & _ & Hain & _).
  cbn [gz_read_loop gbind gret gzops]. cbv zeta. rewrite Hh, Hain.
  replace (negb (g_eof g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact He).
  cbn [Z.eqb negb andb].
  eapply mspec_bind; [apply (eof_err_rd Y g p s0 Hrf Hh He)|].
  intros g'. apply mspec_ret. intros s mo (Hrd' & Hrf' & Hlr' & _). cbn [fst].
  split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact (look_rdrel _ _ Hlr')|].
  destruct Hlr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & E10 & _). exact E10.
Qed.

(** zlib 1.4's gz_read loop with nothing in [out]: the end of the file; or a fetch (which reads nothing) and then
    the end, or its fatal error; or (GZIP, a large [len]) a decompress into the caller's buffer that produces
    nothing, then the end or its error.  (A read handle is LOOK or GZIP, never COPY.) *)
Lemma read_B14 : forall n Y (g : G) len acc p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 -> 0 < len < 2 ^ 31 ->
  mspec (rd_at Y g p s0) (gz_read_loop gops gfuel n g len acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) = x_pos (g_x g)).
Proof.
  intros n Y g len acc p s0 Hn Hrf Hfd Hh Hl.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He0].
  2:{ exact (read_eof14 n Y g len acc p s0 ltac:(lia) Hrf Hh He0). }
  destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & _). pose proof (Her Hm) as (A1 & _ & Hain & _).
  cbn [gz_read_loop gbind gret gzops]. cbv zeta. rewrite Hh, Hain, He0. cbn [Z.eqb negb andb].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  destruct ((g_how g =? LOOK) || (len <? g_size g * 2)) eqn:Ef.
  - (* a fetch *)
    eapply mspec_bind; [apply (gz_fetch_rd Y g p s0 Hrf Hfd Hh)|].
    intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hres).
    pose proof Hlr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Eh1).
    rewrite Eh1, Hh.
    destruct Hres as [(-> & Heof1 & _) | ->].
    + cbn [Z.eqb Pos.eqb andb].
      eapply mspec_conseq; [apply (read_eof14 n Y g1 len acc p s0 ltac:(lia) Hrf1 ltac:(rewrite Eh1; exact Hh) Heof1)| |].
      * intros s' mo' [-> ->]. exact Hrd1.
      * intros r s' mo' (Hrd2 & Hrf2 & Hrel2 & Ep2).
        split; [exact Hrd2|]. split; [exact Hrf2|].
        split; [exact (rdrel_trans _ _ _ (look_rdrel _ _ Hlr1) Hrel2)| rewrite Ep2; exact Ep1].
    + cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
      split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact (look_rdrel _ _ Hlr1)| exact Ep1].
  - (* GZIP, a large len: decompress into the caller's buffer *)
    apply orb_false_iff in Ef as [El _]. apply Z.eqb_neq in El.
    assert (Hgz : g_how g = GZIP) by (destruct A1 as [E|(E & _)]; [contradiction| exact E]).
    rewrite Hgz. replace (GZIP =? COPY) with false by reflexivity. cbv beta iota.
    destruct (rfacts_aout g len Hrf ltac:(lia)) as (Hrfa & Hlra).
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_decomp_rdu Y (set_aout len g) p s0 Hrfa Hfd Hgz Hh)|].
      intros s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H). rewrite !hblk_eq. reflexivity. }
    intros [[g1 got] r1]. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hh1 & Hres). cbn [fst snd] in *.
    cbv beta iota zeta. rewrite Hh1.
    replace (x_pos (g_x g1) + 0) with (x_pos (g_x g1)) by lia. replace (len - 0) with len by lia.
    change (set_pos (x_pos (g_x g1)) (set_have 0 g1)) with (set_have 0 g1).
    replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
    pose proof (look_rel_trans _ _ _ Hlra Hlr1) as Hlr.
    pose proof Hlr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & _).
    assert (Hrd2 : rd_at Y (set_have 0 g1) p s0 s mo).
    { refine (rd_at_same dblocks iblocks Y g1 _ p s0 s mo _ eq_refl Hrd1). rewrite !hblk_eq. reflexivity. }
    pose proof (rdrel_trans _ _ _ (look_rdrel _ _ Hlr) (h0_rdrel g1)) as Hrel2.
    destruct Hres as [(-> & Heof1) | ->].
    + cbn [Z.eqb Pos.eqb].
      eapply mspec_conseq; [apply (read_eof14 n Y (set_have 0 g1) len (acc ++ got) p s0 ltac:(lia) (rfacts_h0 g1 Hrf1)
                                     eq_refl Heof1)| |].
      * intros s' mo' [-> ->]. exact Hrd2.
      * intros r s' mo' (Hrd3 & Hrf3 & Hrel3 & Ep3).
        split; [exact Hrd3|]. split; [exact Hrf3|].
        split; [exact (rdrel_trans _ _ _ Hrel2 Hrel3)| rewrite Ep3; exact Ep1].
    + cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
      split; [exact Hrd2|]. split; [exact (rfacts_h0 g1 Hrf1)|]. split; [exact Hrel2| exact Ep1].
Qed.

(** zlib 1.4's gz_read loop: the bytes in [out] copied (then a stop on [len] reached or a deferred error), then as
    [read_B14]; the position grown by at most [len]. *)
Lemma read_C14 : forall n Y (g : G) len acc p s0, (3 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  0 < len < 2 ^ 31 -> x_pos (g_x g) + len <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_read_loop gops gfuel n g len acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) <= x_pos (g_x g) + len).
Proof.
  intros n Y g len acc p s0 Hn Hrf Hfd Hl Hp. pose proof Hrf as (Hm & Her & Hgok & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh|Hh].
  { eapply mspec_conseq; [apply (read_B14 n Y g len acc p s0 ltac:(lia) Hrf Hfd Hh Hl)| intros s mo H; exact H|].
    intros r s mo (Hrd1 & Hrf1 & Hrel & Ep). split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hrel| lia]. }
  assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
  destruct n as [|n]; [lia|]. rewrite (read_step14 n g len acc Hh Hl).
  set (k := Z.min len (x_have (g_x g))).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= len) by (unfold k; lia).
  pose proof (rfacts_upd g k Hrf (proj1 Hk) ltac:(lia)) as Hrf1.
  destruct ((len - k =? 0) || negb (g_err g =? Z_OK)) eqn:E0.
  - apply mspec_ret. intros s mo H. cbn [fst].
    split; [exact (rd_at_upd Y g k p s0 s mo H)|]. split; [exact Hrf1|].
    split; [apply upd_rdrel; lia| rewrite upd_pos; lia].
  - apply orb_false_iff in E0 as [E0 _]. apply Z.eqb_neq in E0.
    assert (Ek : k = x_have (g_x g)) by (unfold k in *; lia).
    eapply mspec_conseq; [apply (read_B14 n Y (PRead.pr_upd g k) (len - k) _ p s0 ltac:(lia) Hrf1 Hfd
                                          ltac:(rewrite upd_have; lia) ltac:(lia))| apply rd_at_upd|].
    intros r s mo (Hrd1 & Hrf2 & Hrel & Ep). rewrite upd_pos in Ep.
    split; [exact Hrd1|]. split; [exact Hrf2|].
    split; [exact (rdrel_trans _ _ _ (upd_rdrel g k ltac:(lia)) Hrel)| lia].
Qed.

(** gz_read (zlib 1.4) on a read handle of the empty file: a pending skip consumed, then the bytes in [out], then
    past set if bytes were still wanted at the end; the position used grown by at most [len]. *)
Lemma gz_read_rd : forall Y (g : G) len p s0, rfacts g -> fd_rangeb (g_fd g) = true -> 0 <= len < 2 ^ 31 ->
  gz_used g + len <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_read gops gfuel g len)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ g_mode (fst r) = g_mode g
                       /\ g_fd (fst r) = g_fd g /\ gz_used (fst r) <= gz_used g + len
                       /\ x_pos (g_x g) <= x_pos (g_x (fst r))).
Proof.
  intros Y g len p s0 Hrf Hfd Hl Hu. unfold gz_read. cbn [gbind gret gzops].
  destruct (len =? 0) eqn:El.
  { apply mspec_ret. intros s mo H. cbn [fst].
    split; [exact H|]. split; [exact Hrf|]. split; [reflexivity|]. split; [reflexivity|]. split; lia. }
  apply Z.eqb_neq in El.
  eapply mspec_bind; [apply (skip_pending_rd Y g p s0 Hrf Hfd ltac:(lia))|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise.
  intros s mo (Hrd1 & Hrf1 & (E1 & E2 & E3 & E4 & E5 & E6) & Hr1 & Hs1 & _).
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
    split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact E2|]. split; [exact E3|]. split; lia. }
  specialize (Hs1 Er).
  pose proof Hrf1 as (_ & _ & Hgok1 & _).
  assert (Es1 : g_seek g1 = 0) by (rewrite (gz_ok_seek g1 Hgok1), Hs1; reflexivity).
  pose proof (PRead.pr_used0 _ Es1) as Eu1.
  eapply mspec_bind; [eapply mspec_pre; [apply (read_C14 gfuel Y g1 len [] p s0 ltac:(pose proof fuel_pos; lia) Hrf1
                                                 ltac:(rewrite E3; exact Hfd) ltac:(lia) ltac:(lia))|]|].
  { intros s' mo' [-> ->]. exact Hrd1. }
  intros [[g2 got] lft]. apply mspec_ret. intros s' mo' (Hrd2 & Hrf2 & (F1 & F2 & F3 & F4 & F5 & F6) & Hp2).
  cbn [fst snd] in *.
  pose proof (PRead.pr_used0 g2 ltac:(congruence)) as Eu2.
  destruct (negb (lft =? 0) && negb (g_eof g2 =? 0)); cbn [fst].
  - split; [exact (rd_at_past Y g2 p s0 s' mo' Hrd2)|]. split; [exact (rfacts_past g2 Hrf2)|].
    change (g_mode g2 = g_mode g /\ g_fd g2 = g_fd g /\ gz_used g2 <= gz_used g + len /\ x_pos (g_x g) <= x_pos (g_x g2)).
    split; [congruence|]. split; [congruence|]. split; lia.
  - split; [exact Hrd2|]. split; [exact Hrf2|]. split; [congruence|]. split; [congruence|]. split; lia.
Qed.

(** gz_read at [h_own]: the read rows' common call. *)
Lemma gz_read_api : forall Y C (g : G) len p s0, g_mode g = GZ_READ -> 0 <= len < 2 ^ 31 -> gz_room (Some g) len ->
  fd_on s0 (g_fd g) p ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gz_read gops gfuel g len)
        (fun r s mo => h_own Y C (Some (fst r)) s mo /\ gz_step (Some g) (Some (fst r)) len
                       /\ gmove (g_fd g) p s0 s /\ g_again (fst r) = 0).
Proof.
  intros Y C g len p s0 Hm Hl Hroom Hon.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd).
  assert (Hu : gz_used g + len <= POS_MAX) by (unfold gz_used; exact (Hroom g eq_refl)).
  pose proof (offb_of_h_ok s0 g C Hok Hm) as Hof.
  eapply mspec_conseq; [apply (gz_read_rd Y g len p s0 Hrf Hfd Hl Hu)| |].
  - intros s mo [-> ->]. split; [exact Ho|]. split; [exact Hrd|]. split; [exact Hon|].
    split; [apply gmove_refl| exact Hof].
  - intros r s mo ((Ho' & He' & Hon' & Hmv' & Hof') & Hrf1 & Em1 & Efd1 & Hu1 & Hp1).
    pose proof Hrf1 as (Hm1 & Her1 & _).
    pose proof (Her1 Hm1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag1).
    rewrite Efd1 in He', Hon', Hmv', Hof'.
    split; [exact (h_own_rd Y C g (fst r) s mo Hrf1 Efd1 Hfd Ho' He' Hof')|]. split; [| split; [exact Hmv'| exact Hag1]].
    split; [intros E; discriminate E|]. intros g' g'' E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Em1|]. split; [exact Efd1|]. split; lia.
Qed.

(** not_reading is false only on a read handle. *)
Lemma reading_mode : forall g : G, not_reading g = false -> g_mode g = GZ_READ.
Proof.
  intros g E. unfold not_reading in E. apply orb_false_iff in E as [E _]. apply negb_false_iff, Z.eqb_eq in E. exact E.
Qed.

(** zlib 1.4's read_unstall on a read handle at [h_own]: the identity (no stall: [er_api]'s slot 16). *)
Lemma read_unstall_m : forall Y C (g : G) s0, g_mode g = GZ_READ ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (read_unstall gops g)
        (fun g' s mo => (s = s0 /\ h_own Y C (Some g) s mo) /\ g' = g).
Proof.
  intros Y C g s0 Hm. apply mspec_pointwise. intros s mo [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as ((Hm' & Her & _) & _).
  pose proof (Her Hm') as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb gret gzops].
  apply mspec_ret. intros s' mo' [-> ->]. split; [| reflexivity]. split; [reflexivity|]. split; assumption.
Qed.

(** The post of a read row from gz_read_api's. *)
Lemma read_row_post : forall Y C (g g1 : G) k p s0 s mo, g_mode g = GZ_READ ->
  h_own Y C (Some g1) s mo -> gz_step (Some g) (Some g1) k -> gmove (g_fd g) p s0 s ->
  h_own Y C (Some g1) s mo /\ gz_step (Some g) (Some g1) k /\ w_grow obound wcost s0 s (Some g) (Some g1) k
  /\ (forall g', Some g = Some g' -> gmove (g_fd g') p s0 s)
  /\ (Some g = None -> Some g1 = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
Proof.
  intros Y C g g1 k p s0 s mo Hm H1 H2 H3. split; [exact H1|]. split; [exact H2|].
  split; [intros g' g'' E1 _ Hw; injection E1 as <-; rewrite Hm in Hw; discriminate Hw|].
  split; [intros g' E1; injection E1 as <-; exact H3| intros E; discriminate E].
Qed.

(** gzread (for a C int [len]; zlib 1.4: read_unstall first, and a stall after no output is Z_ERRNO, which a read
    handle here never meets: [again] stays 0). *)
Lemma gzread_m : forall len, 0 <= len < 2 ^ 31 ->
  api_s dblocks iblocks dsinv obound wcost len hd2 (fun f => gzread gops gfuel f len).
Proof.
  intros len Hl. unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzread gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo len ltac:(lia) H). }
  unfold gzread. cbn [gret gbind gzops].
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo len ltac:(lia) H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->.
  replace (len >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  eapply mspec_bind; [apply (gz_read_api Y C g len p s0 Hm Hl Hroom (Hon g eq_refl))|].
  intros [g1 got]. cbn [fst snd]. cbv zeta. apply mspec_pointwise. intros s mo (H1 & H2 & H3 & Hag1).
  rewrite Hag1. cbn [Z.eqb negb]. rewrite andb_false_r. cbv beta iota.
  destruct ((zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)));
    apply mspec_ret; intros s' mo' [-> ->]; exact (read_row_post Y C g g1 len p s0 s mo Hm H1 H2 H3).
Qed.

(** gzfread (gzfread_stmt's sizes). *)
Lemma gzfread_m : forall sz n, 0 <= sz < 2 ^ 31 -> 0 <= n < 2 ^ 31 -> sz * n < 2 ^ 31 ->
  api_s dblocks iblocks dsinv obound wcost (sz * n) hd2 (fun f => gzfread gops gfuel sz n f).
Proof.
  intros sz n Hs Hn Hsn. assert (Hk : 0 <= sz * n) by nia.
  unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzfread gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo _ Hk H). }
  unfold gzfread. cbn [gret gbind gzops].
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo _ Hk H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->. cbv zeta.
  replace ((n * sz) mod 2 ^ 64) with (sz * n) by (rewrite Z.mod_small; nia).
  replace (negb (sz =? 0) && negb (sz * n / sz =? n)) with false.
  2:{ destruct (Z.eq_dec sz 0) as [-> | Hz]; [reflexivity|].
      rewrite (Z.mul_comm sz n), Z.div_mul by exact Hz. rewrite Z.eqb_refl. cbn [negb]. rewrite andb_false_r.
      reflexivity. }
  destruct (sz * n =? 0) eqn:Ez.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo _ Hk H). }
  eapply mspec_bind; [apply (gz_read_api Y C g (sz * n) p s0 Hm ltac:(lia) Hroom (Hon g eq_refl))|].
  intros [g1 got]. cbn [fst snd]. apply mspec_ret. intros s mo (H1 & H2 & H3 & _).
  exact (read_row_post Y C g g1 (sz * n) p s0 s mo Hm H1 H2 H3).
Qed.

(** gzgetc: a byte out of [out], or gz_read of one (zlib 1.4: read_unstall first). *)
Lemma gzgetc_m : gzgetc_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                   d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzgetc_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzgetc gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 1 ltac:(lia) H). }
  unfold gzgetc. cbn [gret gbind gzops].
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 1 ltac:(lia) H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->.
  destruct (negb (x_have (g_x g) =? 0)) eqn:Eh.
  - apply negb_true_iff, Z.eqb_neq in Eh. apply mspec_ret. intros s mo [-> (Ho & Hok)].
    destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd). pose proof Hrf as (_ & _ & Hgok & _).
    assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
    pose proof (used_ge_pos g Hgok) as Hup. pose proof (Hroom g eq_refl) as Hr. fold (gz_used g) in Hr.
    pose proof (rfacts_upd g 1 Hrf ltac:(lia) ltac:(lia)) as Hrf1.
    change (set_xnext (x_next (g_x g) + 1) (set_pos (x_pos (g_x g) + 1) (set_have (x_have (g_x g) - 1) g)))
      with (PRead.pr_upd g 1).
    apply (read_row_post Y C g _ 1 p s0 s0 mo Hm).
    + rewrite <- (hblk_upd g 1) in Ho.
      exact (h_own_rd Y C g _ s0 mo Hrf1 eq_refl Hfd Ho Hrd (offb_of_h_ok s0 g C Hok Hm)).
    + split; [intros E; discriminate E|]. intros g' g'' E1 E2. injection E1 as <-. injection E2 as <-.
      split; [reflexivity|]. split; [reflexivity|]. unfold gz_used. rewrite upd_pos. split; [| lia].
      change (g_seek (PRead.pr_upd g 1)) with (g_seek g). change (g_skip (PRead.pr_upd g 1)) with (g_skip g). lia.
    + apply gmove_refl.
  - eapply mspec_bind; [apply (gz_read_api Y C g 1 p s0 Hm ltac:(lia) Hroom (Hon g eq_refl))|].
    intros [g1 got]. cbn [fst snd]. apply mspec_ret. intros s mo (H1 & H2 & H3 & _).
    exact (read_row_post Y C g g1 1 p s0 s mo Hm H1 H2 H3).
Qed.


(* ------------------------------------------------------------------------- *)
(* gzgets                                                                    *)
(* ------------------------------------------------------------------------- *)

(** gz_skip's and gzgets' copy, in form. *)
Lemma sk_eq : forall (g : G) k,
  set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)) = PRead.pr_upd g k.
Proof. reflexivity. Qed.

(** memchr's hit in the window of [k] bytes: within it. *)
Lemma gets_k : forall (l : list Z) off k i c, 0 <= k ->
  find (fun p => snd p =? 10) (combine (seq 0 (length (lsub l off k))) (lsub l off k)) = Some (i, c) ->
  0 < Z.of_nat i + 1 <= k.
Proof.
  intros l off k i c Hk Hf. apply find_some in Hf as [Hin _]. apply in_combine_l, in_seq in Hin.
  unfold lsub in Hin. rewrite length_firstn in Hin. lia.
Qed.

(** gzgets' loop with nothing in [out] (zlib 1.4): a fetch, then the end of the file, or the fetch's failure with no
    output. *)
Lemma gets_A : forall n Y (g : G) left acc p s0, (1 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gzgets_loop gops gfuel n g left acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) = x_pos (g_x g)).
Proof.
  intros n Y g left acc p s0 Hn Hrf Hfd Hh. destruct n as [|n]; [lia|].
  cbn [gzgets_loop gbind gret gzops]. rewrite Hh, Z.eqb_refl.
  eapply mspec_bind; [apply (gz_fetch_rd Y g p s0 Hrf Hfd Hh)|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hres).
  pose proof Hlr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Eh1).
  rewrite Eh1, Hh.
  destruct Hres as [(-> & _) | ->].
  - cbn [Z.eqb Pos.eqb andb].
    apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
    split; [exact (rd_at_past Y g1 p s0 s mo Hrd1)|]. split; [exact (rfacts_past g1 Hrf1)|].
    split; [exact (rdrel_trans _ _ _ (look_rdrel _ _ Hlr1) (past_rdrel g1))| exact Ep1].
  - cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
    split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact (look_rdrel _ _ Hlr1)| exact Ep1].
Qed.

(** gzgets' loop: up to a newline or [left] bytes out of [out], then as [gets_A]; the position grown by at most
    [left]. *)
Lemma gets_B : forall n Y (g : G) left acc p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  0 < left -> x_pos (g_x g) + left <= POS_MAX ->
  mspec (rd_at Y g p s0) (gzgets_loop gops gfuel n g left acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) <= x_pos (g_x g) + left).
Proof.
  intros n Y g left acc p s0 Hn Hrf Hfd Hl Hp. pose proof Hrf as (Hm & Her & Hgok & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh|Hh].
  { eapply mspec_conseq; [apply (gets_A n Y g left acc p s0 ltac:(lia) Hrf Hfd Hh)| intros s mo H; exact H|].
    intros r s mo (H1 & H2 & H3 & H4). split; [exact H1|]. split; [exact H2|]. split; [exact H3| lia]. }
  assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
  destruct n as [|n]; [lia|]. cbn [gzgets_loop gbind gret gzops].
  rewrite (proj2 (Z.eqb_neq _ _) Hh). cbn [Z.eqb Pos.eqb].
  eapply mspec_bind with (Q1 := fun x s mo => x = (g, 0) /\ rd_at Y g p s0 s mo).
  { apply mspec_ret. intros s mo H. split; [reflexivity| exact H]. }
  intros [g1 r1]. apply mspec_pointwise. intros s mo (E & Hrd). injection E as -> ->.
  cbn [Z.eqb Pos.eqb andb]. rewrite (proj2 (Z.eqb_neq _ _) Hh). cbv zeta.
  set (k := Z.min (x_have (g_x g)) left).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= left) by (unfold k; lia).
  assert (POST : forall k', 0 < k' <= k ->
     rd_at Y (PRead.pr_upd g k') p s0 s mo /\ rfacts (PRead.pr_upd g k') /\ rdrel g (PRead.pr_upd g k')
     /\ x_pos (g_x (PRead.pr_upd g k')) <= x_pos (g_x g) + left).
  { intros k' Hk'. split; [exact (rd_at_upd Y g k' p s0 s mo Hrd)|].
    split; [exact (rfacts_upd g k' Hrf ltac:(lia) ltac:(lia))|]. split; [apply upd_rdrel; lia| rewrite upd_pos; lia]. }
  destruct (find (fun p0 => snd p0 =? 10) _) as [[i c]|] eqn:Ef.
  - (* a newline: the copy ends after it *)
    pose proof (gets_k (b_data (g_out g)) (x_next (g_x g)) k i c ltac:(lia) Ef) as Hi.
    cbv beta iota. rewrite ?sk_eq. cbn [negb]. rewrite andb_false_r.
    apply mspec_ret. intros s' mo' [-> ->]. cbn [fst]. exact (POST (Z.of_nat i + 1) ltac:(lia)).
  - cbv beta iota. rewrite ?sk_eq. cbn [negb]. rewrite andb_true_r.
    destruct (left - k =? 0) eqn:Ez; cbn [negb].
    + apply mspec_ret. intros s' mo' [-> ->]. cbn [fst]. exact (POST k ltac:(lia)).
    + (* [out] emptied: as gets_A from there *)
      apply Z.eqb_neq in Ez.
      assert (Ek : k = x_have (g_x g)) by (unfold k in *; lia).
      eapply mspec_conseq; [apply (gets_A n Y (PRead.pr_upd g k) (left - k) _ p s0 ltac:(lia)
                                          (rfacts_upd g k Hrf (proj1 Hk) ltac:(lia)) Hfd ltac:(rewrite upd_have; lia))|
                            intros s' mo' [-> ->]; exact (rd_at_upd Y g k p s0 s mo Hrd)|].
      intros r s' mo' (H1 & H2 & H3 & H4). rewrite upd_pos in H4.
      split; [exact H1|]. split; [exact H2|]. split; [exact (rdrel_trans _ _ _ (upd_rdrel g k ltac:(lia)) H3)| lia].
Qed.

(** A read row's handle after the read path: [h_own], the step, the ghost's move. *)
Lemma rd_api_post : forall Y C (g g1 : G) k p s0 s mo, fd_rangeb (g_fd g) = true ->
  rd_at Y g1 p s0 s mo -> rfacts g1 -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g ->
  gz_used g1 <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g1) ->
  h_own Y C (Some g1) s mo /\ gz_step (Some g) (Some g1) k /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g g1 k p s0 s mo Hfd (Ho' & He' & Hon' & Hmv' & Hof') Hrf1 Em1 Efd1 Hu1 Hp1.
  rewrite Efd1 in He', Hon', Hmv', Hof'.
  split; [exact (h_own_rd Y C g g1 s mo Hrf1 Efd1 Hfd Ho' He' Hof')|]. split; [| exact Hmv'].
  split; [intros E; discriminate E|]. intros g' g'' E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em1|]. split; [exact Efd1|]. split; lia.
Qed.

(** gzgets (for [len >= 0]: a negative [len] returns the handle as it was, and [gz_step f f len] needs
    [0 <= len]).  zlib 1.4: read_unstall first; a pending skip consumed; [len = 1] gives the empty string. *)
Lemma gzgets_m : forall len, 0 <= len ->
  api_s dblocks iblocks dsinv obound wcost len hd1 (fun f => gzgets gops gfuel f len).
Proof.
  intros len Hl. unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzgets gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo len Hl H). }
  unfold gzgets. cbn [gret gbind gzops].
  destruct (len <? 1) eqn:E1.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo len Hl H). }
  apply Z.ltb_ge in E1.
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo len Hl H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd).
  assert (Hu : gz_used g + len <= POS_MAX) by (unfold gz_used; exact (Hroom g eq_refl)).
  assert (Hrd0 : rd_at Y g p s0 s0 mo1).
  { split; [exact Ho|]. split; [exact Hrd|]. split; [exact (Hon g eq_refl)|].
    split; [apply gmove_refl| exact (offb_of_h_ok s0 g C Hok Hm)]. }
  eapply mspec_bind; [eapply mspec_pre; [apply (skip_pending_rd Y g p s0 Hrf Hfd ltac:(lia))| intros s mo [-> ->]; exact Hrd0]|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise.
  intros s mo (Hrd1 & Hrf1 & (E1' & Em1 & Efd1 & E4' & Ep1 & Eu1) & Hr1 & Hs1 & _).
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g1 len p s0 s mo Hfd Hrd1 Hrf1 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g1 len p s0 s mo Hm H1 H2 H3). }
  specialize (Hs1 Er).
  pose proof Hrf1 as (_ & _ & Hgok1 & _).
  assert (Es1 : g_seek g1 = 0) by (rewrite (gz_ok_seek g1 Hgok1), Hs1; reflexivity).
  pose proof (PRead.pr_used0 _ Es1) as Eu1'.
  destruct (len - 1 =? 0) eqn:E2.
  { apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g1 len p s0 s mo Hfd Hrd1 Hrf1 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g1 len p s0 s mo Hm H1 H2 H3). }
  apply Z.eqb_neq in E2.
  eapply mspec_bind; [eapply mspec_pre; [apply (gets_B gfuel Y g1 (len - 1) [] p s0 ltac:(pose proof fuel_pos; lia) Hrf1
                                                 ltac:(rewrite Efd1; exact Hfd) ltac:(lia) ltac:(lia))|]|].
  { intros s' mo' [-> ->]. exact Hrd1. }
  intros [[g2 got] failed]. cbn [fst snd].
  apply mspec_ret. intros s' mo' (Hrd2 & Hrf2 & (F1 & F2 & F3 & F4 & F5 & F6) & Hp2).
  pose proof (PRead.pr_used0 g2 ltac:(congruence)) as Eu2.
  destruct (rd_api_post Y C g g2 len p s0 s' mo' Hfd Hrd2 Hrf2 ltac:(congruence) ltac:(congruence) ltac:(lia) ltac:(lia))
    as (H1 & H2 & H3).
  exact (read_row_post Y C g g2 len p s0 s' mo' Hm H1 H2 H3).
Qed.


(* ------------------------------------------------------------------------- *)
(* gzungetc                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma lput_len : forall (l : list Z) off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma lput_bytes : forall (l : list Z) off bs, Forall (fun c => 0 <= c < 256) l -> Forall (fun c => 0 <= c < 256) bs ->
  Forall (fun c => 0 <= c < 256) (lput l off bs).
Proof.
  intros l off bs Hl Hb. unfold lput. apply Forall_app. split.
  - rewrite <- (firstn_skipn (Z.to_nat off) l) in Hl. apply Forall_app in Hl as [H _]. exact H.
  - apply Forall_app. split; [exact Hb|].
    rewrite <- (firstn_skipn (Z.to_nat off + length bs) l) in Hl. apply Forall_app in Hl as [_ H]. exact H.
Qed.

Lemma land255 : forall c, 0 <= c -> 0 <= Z.land c 255 < 256.
Proof. intros c Hc. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. apply Z.mod_pos_bound. lia. Qed.

(** gzungetc's handle: x.have, x.next, x.pos and [out]'s bytes set, past cleared. *)
Definition ug (g : G) (h n pos : Z) (ob : list Z) : G := set_past 0 (set_pos pos (set_outb ob (set_xnext n (set_have h g)))).

Lemma hblk_ug : forall (g : G) h n pos ob, hblk (Some (ug g h n pos ob)) = hblk (Some g).
Proof. intros g h n pos ob. rewrite !hblk_eq. reflexivity. Qed.

Lemma used_ug : forall (g : G) h n pos ob, g_seek g = 0 -> gz_used (ug g h n pos ob) = pos.
Proof.
  intros g h n pos ob Hs. unfold gz_used. change (g_seek (ug g h n pos ob)) with (g_seek g). rewrite Hs.
  change (x_pos (g_x (ug g h n pos ob))) with pos. cbn [Z.eqb]. lia.
Qed.

Lemma rfacts_ug : forall (g : G) h n pos ob, rfacts g -> g_size g <> 0 -> 0 < h < 2 ^ 31 -> 0 <= n ->
  n + h = 2 * g_size g -> - POS_MAX <= pos <= POS_MAX -> zlen ob = 2 * g_size g ->
  Forall (fun c => 0 <= c < 256) ob -> rfacts (ug g h n pos ob).
Proof.
  intros g h n pos ob (Hm & Her & Hok & Hsrc & Hio & Hz) Hs Hh Hn Hnh Hp Hl Hb.
  destruct (Her Hm) as (A1 & A2 & A3 & A4 & _ & A6 & A7 & A8 & A9 & A10 & A11 & A12 & _ & A14 & A15 & A16).
  split; [exact Hm|].
  split.
  { intros _. refine (conj A1 (conj A2 (conj A3 (conj A4 (conj _ (conj A6 (conj A7 (conj A8 (conj A9 (conj A10
                       (conj A11 (conj A12 (conj Hb (conj A14 (conj A15 A16))))))))))))))). intros _. exact Hnh. }
  split.
  { unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
           (conj H22 (conj _ (conj H24 (conj H25 H26))))))))))))))))))))))))).
    - change (0 <= h < 2 ^ 31). lia.
    - change (0 <= n <= 2 * g_size g). lia.
    - exact Hp.
    - change (in_int 0). unfold in_int. lia.
    - intros _. change (zlen ob = (if g_mode g =? GZ_READ then 2 else 1) * g_size g). rewrite Hm. exact Hl. }
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** gz_error(state, err, msg) on a read handle: x.have kept or cleared, the error Z_MEM_ERROR or Z_DATA_ERROR. *)
Lemma rfacts_seterr : forall (g : G) h e m, rfacts g -> (h = 0 \/ h = x_have (g_x g)) ->
  (e = Z_MEM_ERROR \/ e = Z_DATA_ERROR) -> msg_ok (set_msg m (set_err e (set_have h g))) ->
  rfacts (set_msg m (set_err e (set_have h g))).
Proof.
  intros g h e m (Hm & Her & Hok & Hsrc & Hio & Hz) Hh He Hmo.
  destruct (Her Hm) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _ & A10 & A11 & _ & A13 & A14 & _ & A16).
  split; [exact Hm|].
  split.
  { intros _. refine (conj A1 (conj A2 (conj A3 (conj A4 (conj _ (conj A6 (conj A7 (conj A8 (conj _ (conj A10
                     (conj A11 (conj Hmo (conj A13 (conj A14 (conj _ A16))))))))))))))).
    - change (h <> 0 -> x_next (g_x g) + h = 2 * g_size g). intros Hn.
      destruct Hh as [-> | ->]; [contradiction| exact (A5 Hn)].
    - change (e = Z_OK \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_BUF_ERROR).
      destruct He as [-> | ->]; [right; left| right; right; left]; reflexivity.
    - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP). intros E. exfalso.
      destruct He as [-> | ->]; unfold Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in E; lia. }
  split.
  { unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    - change (0 <= h < 2 ^ 31). destruct Hh as [-> | ->]; lia.
    - change (in_int e). destruct He as [-> | ->]; unfold in_int, Z_MEM_ERROR, Z_DATA_ERROR; lia. }
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

Lemma look_used : forall g g' : G, look_rel g g' -> gz_used g' = gz_used g.
Proof. intros g g' (_ & _ & _ & _ & _ & _ & _ & E8 & E9 & E10 & _). unfold gz_used. rewrite E8, E9, E10. reflexivity. Qed.

(** The read row's post for gzungetc's handle. *)
Lemma ug_post : forall Y C (g g1 : G) h n pos ob p s0 s mo, fd_rangeb (g_fd g) = true ->
  rd_at Y g1 p s0 s mo -> rfacts (ug g1 h n pos ob) -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_seek g1 = 0 ->
  pos <= gz_used g + 1 -> Z.min 0 (x_pos (g_x g)) - 1 <= pos ->
  h_own Y C (Some (ug g1 h n pos ob)) s mo /\ gz_step (Some g) (Some (ug g1 h n pos ob)) 1 /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g g1 h n pos ob p s0 s mo Hfd Hrd Hrf Em Efd Es Hu Hp.
  apply (rd_api_post Y C g _ 1 p s0 s mo Hfd).
  - exact (rd_at_same dblocks iblocks Y g1 _ p s0 s mo (hblk_ug g1 h n pos ob) eq_refl Hrd).
  - exact Hrf.
  - exact Em.
  - exact Efd.
  - rewrite (used_ug g1 h n pos ob Es). lia.
  - exact Hp.
Qed.

(** zlib 1.4's read_unstall on a read handle, on [rd_at]: the identity (no stall: [er_api]'s slot 16). *)
Lemma read_unstall_rd : forall Y (g : G) p s0, rfacts g ->
  mspec (rd_at Y g p s0) (read_unstall gops g) (fun g' s mo => rd_at Y g p s0 s mo /\ g' = g).
Proof.
  intros Y g p s0 (Hm & Her & _).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb gret gzops].
  apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

(** gzungetc (zlib 1.4): gz_look first on a new read handle; after a serious error with no buffer, -1; else
    read_unstall, a pending skip consumed, then the byte put back before [x.next] (at [out]'s end when it is empty,
    the data slid to the end when it starts at [out]), also after a serious error; [out] full raises Z_DATA_ERROR
    unless a serious error is pending.  x.pos lowered by one, which [gz_low1] leaves room for. *)
Lemma gzungetc_m : gzungetc_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzungetc_s, api_s. intros c Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzungetc gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 1 ltac:(lia) H). }
  unfold gzungetc. cbn [gret gbind gzops].
  destruct (g_mode g =? GZ_READ) eqn:Em.
  2:{ (* a write handle: -1 *)
      cbn [negb]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 1 ltac:(lia) H). }
  apply Z.eqb_eq in Em. cbn [negb].
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Em) as (Hrf & Hfd & Hrd).
  pose proof Hrf as (_ & Her & Hgok & _). pose proof (Her Em) as (A1 & _ & _ & _ & A5 & _).
  assert (Hrd0 : rd_at Y g p s0 s0 mo1).
  { split; [exact Ho|]. split; [exact Hrd|]. split; [exact (Hon g eq_refl)|].
    split; [apply gmove_refl| exact (offb_of_h_ok s0 g C Hok Em)]. }
  pose proof (Hlow g eq_refl) as Hlo. pose proof (Hroom g eq_refl) as Hr. fold (gz_used g) in Hr.
  (* on a new handle, gz_look *)
  eapply mspec_bind with (Q1 := fun g0 s mo => rd_at Y g0 p s0 s mo /\ rfacts g0 /\ look_rel g g0
                                  /\ (g_size g0 <> 0 \/ (g_err g0 <> Z_OK /\ g_err g0 <> Z_BUF_ERROR))).
  { destruct ((g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:Eh.
    - eapply mspec_bind; [eapply mspec_pre; [apply (gz_look_rd Y g p s0 Hrf Hfd)| intros s mo [-> ->]; exact Hrd0]|].
      intros [g' r]. cbn [fst snd]. apply mspec_ret. intros s mo (H1 & H2 & H3 & H4).
      split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
      destruct H4 as [(_ & Hs & _)|[(_ & Hs & _)|(_ & Hf)]]; [left; exact Hs| left; exact Hs| right; exact Hf].
    - apply mspec_ret. intros s mo [-> ->].
      split; [exact Hrd0|]. split; [exact Hrf|]. split; [apply look_rel_refl|].
      left. apply andb_false_iff in Eh as [Eh|Eh]; apply Z.eqb_neq in Eh.
      + (* GZIP: the buffers are there *) destruct A1 as [E|(_ & _ & E)]; [contradiction| exact E].
      + intros Hs. pose proof (A5 Eh) as H5. unfold gz_ok in Hgok. lia. }
  intros g0. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hsz1).
  pose proof Hlr1 as (_ & Em0 & Efd0 & _ & _ & _ & _ & _ & _ & Ep0 & _).
  pose proof (look_used g g0 Hlr1) as Eu0.
  pose proof Hrf1 as (Hm0 & Her0 & _).
  pose proof (Her0 Hm0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag0).
  destruct (negb ((g_err g0 =? Z_OK) || (g_err g0 =? Z_BUF_ERROR)) && (g_again g0 =? 0) && (g_size g0 =? 0)) eqn:Eblk.
  { (* a serious error and no buffer: -1 *)
    apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g0 1 p s0 s mo Hfd Hrd1 Hrf1 Em0 Efd0 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g0 1 p s0 s mo Em H1 H2 H3). }
  assert (Hsz0 : g_size g0 <> 0).
  { destruct Hsz1 as [H|(Hf1 & Hf2)]; [exact H|]. intros E0.
    rewrite Hag0, E0, (proj2 (Z.eqb_neq _ _) Hf1), (proj2 (Z.eqb_neq _ _) Hf2) in Eblk. cbn in Eblk.
    discriminate Eblk. }
  (* read_unstall: the identity *)
  eapply mspec_bind; [eapply mspec_pre; [apply (read_unstall_rd Y g0 p s0 Hrf1)| intros s' mo' [-> ->]; exact Hrd1]|].
  intros g0'. cbv beta. apply mspec_pure. intros ->.
  (* a pending skip *)
  eapply mspec_bind; [apply (skip_pending_rd Y g0 p s0 Hrf1 ltac:(rewrite Efd0; exact Hfd) ltac:(lia))|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise.
  intros s2 mo2 (Hrd2 & Hrf2 & (E1 & E2 & E3 & E4 & E5 & E6) & Hr2 & Hs2 & Hsz2).
  assert (Em1 : g_mode g1 = g_mode g) by congruence. assert (Efd1 : g_fd g1 = g_fd g) by congruence.
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g1 1 p s0 s2 mo2 Hfd Hrd2 Hrf2 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g1 1 p s0 s2 mo2 Em H1 H2 H3). }
  pose proof Hrf2 as (Hm2 & Her2 & Hgok2 & _).
  assert (Es2 : g_seek g1 = 0) by (rewrite (gz_ok_seek g1 Hgok2), (Hs2 Er); reflexivity).
  pose proof (PRead.pr_used0 _ Es2) as Eu1.
  destruct (c <? 0) eqn:Ec.
  { apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g1 1 p s0 s2 mo2 Hfd Hrd2 Hrf2 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g1 1 p s0 s2 mo2 Em H1 H2 H3). }
  apply Z.ltb_ge in Ec. cbv zeta.
  pose proof (Hsz2 Er Hsz0) as Hsz.
  pose proof (Her2 Hm2) as (_ & _ & _ & _ & B5 & B6 & B7 & _ & _ & _ & _ & B12 & B13 & _).
  pose proof (land255 c Ec) as Hb.
  pose proof Hgok2 as (G1 & G2 & G3 & _ & _ & G6 & _).
  assert (Hol : zlen (b_data (g_out g1)) = 2 * g_size g1).
  { pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O23 & _).
    specialize (O23 (conj Hsz (or_introl Hm2))). rewrite Hm2 in O23. exact O23. }
  assert (Hcp : g_size g1 * 2 < 2 ^ 31) by (destruct B6 as [B6|B6]; [contradiction| lia]).
  destruct (x_have (g_x g1) =? 0) eqn:Eh1.
  - (* [out] empty: the byte at its end *)
    apply Z.eqb_eq in Eh1. apply mspec_ret. intros s' mo' [-> ->].
    assert (Hrfu : rfacts (ug g1 1 (g_size g1 * 2 - 1) (x_pos (g_x g1) - 1)
                             (lset1 (b_data (g_out g1)) (g_size g1 * 2 - 1) (Z.land c 255)))).
    { apply rfacts_ug; try exact Hrf2; try lia.
      - unfold lset1. rewrite lput_len; [lia| lia| change (zlen [Z.land c 255]) with 1; lia].
      - apply lput_bytes; [exact B13| repeat constructor; lia]. }
    destruct (ug_post Y C g g1 _ _ _ _ p s0 s2 mo2 Hfd Hrd2 Hrfu Em1 Efd1 Es2 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g _ 1 p s0 s2 mo2 Em H1 H2 H3).
  - apply Z.eqb_neq in Eh1.
    destruct (x_have (g_x g1) =? g_size g1 * 2) eqn:Ec2.
    + (* [out] full: gz_error(state, Z_DATA_ERROR, "out of room to push characters"), unless a serious error is
         pending *)
      destruct ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)) eqn:Eok.
      * eapply mspec_bind; [eapply mspec_pre; [apply (gz_error_m Y g1 Z_DATA_ERROR (Some msg_no_room) (gs_fds s2)
                                                     (gs_fs s2) B12)| intros s' mo' [-> ->]; apply own_k_intro;
                                                exact (proj1 Hrd2)]|].
        intros g'. apply mspec_ret. intros s' mo' ((Ho3 & E1' & E2') & Herr & Hmo3 & _).
        destruct Herr as (h & e & m & -> & He & Hh).
        assert (He' : e = Z_MEM_ERROR \/ e = Z_DATA_ERROR) by (destruct He as [-> | ->]; [right| left]; reflexivity).
        pose proof (rfacts_seterr g1 h e m Hrf2 Hh He' Hmo3) as Hrf3.
        destruct Hrd2 as (_ & He2 & Hon2 & Hmv2 & Hof2).
        destruct (ghost_same_facts s2 s' (g_fd g1) p E1' E2' He2 Hon2) as (He3 & Hon3 & Hmv3).
        assert (Hrd3 : rd_at Y (set_msg m (set_err e (set_have h g1))) p s0 s' mo').
        { split; [exact Ho3|]. split; [exact He3|]. split; [exact Hon3|].
          split; [exact (gmove_trans _ _ _ _ _ Hmv2 Hmv3)| exact (offb_same s2 s' (g_fd g1) E1' Hof2)]. }
        destruct (rd_api_post Y C g _ 1 p s0 s' mo' Hfd Hrd3 Hrf3 Em1 Efd1
                    ltac:(change (gz_used g1 <= Z.max 0 (gz_used g) + 1); lia)
                    ltac:(change (Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g1)); lia)) as (H1 & H2 & H3).
        exact (read_row_post Y C g _ 1 p s0 s' mo' Em H1 H2 H3).
      * eapply mspec_bind with (Q1 := fun g' s mo => g' = g1 /\ s = s2 /\ mo = mo2).
        { apply mspec_ret. intros s3 mo3 [-> ->]. auto. }
        intros g'. apply mspec_pointwise. intros s3 mo3 (-> & -> & ->). apply mspec_ret. intros s' mo' [-> ->].
        destruct (rd_api_post Y C g g1 1 p s0 s2 mo2 Hfd Hrd2 Hrf2 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
        exact (read_row_post Y C g g1 1 p s0 s2 mo2 Em H1 H2 H3).
    + (* room: slide the data to [out]'s end if it starts at [out], then the byte before x.next *)
      apply Z.eqb_neq in Ec2. pose proof (B5 Eh1) as Hnh.
      destruct (x_next (g_x g1) =? 0) eqn:En.
      * (* data at [out]'s start: never, since a read handle's data ends at [out]'s end ([er_api]) *)
        apply Z.eqb_eq in En. exfalso. lia.
      * apply Z.eqb_neq in En.
        assert (Hrfu : rfacts (ug g1 (x_have (g_x g1) + 1) (x_next (g_x g1) - 1) (x_pos (g_x g1) - 1)
                                 (lset1 (b_data (g_out g1)) (x_next (g_x g1) - 1) (Z.land c 255)))).
        { apply rfacts_ug; try exact Hrf2; try lia.
          - unfold lset1. rewrite lput_len; [lia| lia| change (zlen [Z.land c 255]) with 1; lia].
          - apply lput_bytes; [exact B13| repeat constructor; lia]. }
        apply mspec_ret. intros s' mo' [-> ->].
        destruct (ug_post Y C g g1 _ _ _ _ p s0 s2 mo2 Hfd Hrd2 Hrfu Em1 Efd1 Es2 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
        exact (read_row_post Y C g _ 1 p s0 s2 mo2 Em H1 H2 H3).
Qed.


(* ------------------------------------------------------------------------- *)
(* The rows as MApiS states them with their size premises                    *)
(* ------------------------------------------------------------------------- *)

Lemma gzread_row : gzread_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                     d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzread_m. Qed.

Lemma gzfread_row : gzfread_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                      d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzfread_m. Qed.

Lemma gzgets_row : gzgets_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                     d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzgets_m. Qed.

(* ------------------------------------------------------------------------- *)
(* gzseek                                                                    *)
(* ------------------------------------------------------------------------- *)

(** obound counts a pending seek's zeros: a new skip of [j] zeros costs at most what the call's [k]
    and the old skip pay for ([obound_skp] with [wcost k = DW * k + 9 * FK]). *)
Hypothesis OB_SEEK2 : forall (g : G) k j, 0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  obound (set_skip j (set_seek 1 g)) <= obound g + wcost k.

(** The record's projections over its setters, on the goal only. *)
Local Ltac prj :=
  cbn [g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past
       g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm g_junk g_again x_have x_next x_pos s_src s_ain s_nout
       s_aout s_z
       set_x set_mode set_fd set_size set_want set_in set_out set_direct set_how set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_seek set_err set_msg set_strm set_have set_xnext set_pos set_src
       set_ain set_nout set_aout set_z set_inb set_outb set_skip14 set_junk set_again PRead.pr_upd].

Lemma upd0 : forall g : G, PRead.pr_upd g 0 = g.
Proof.
  intros g. unfold PRead.pr_upd. rewrite !Z.add_0_r, Z.sub_0_r.
  destruct g as [s [h n p] ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]. reflexivity.
Qed.

(** gzseek stores the skip with [set_skip14] (the ghost seek follows it). *)
Lemma hblk_skip14 : forall (g : G) j, hblk (Some (set_skip14 j g)) = hblk (Some g).
Proof. intros g j. rewrite !hblk_eq. reflexivity. Qed.

Lemma used_skip14 : forall (g : G) j, gz_used (set_skip14 j g) = x_pos (g_x g) + j.
Proof.
  intros g j. unfold gz_used. change (x_pos (g_x (set_skip14 j g))) with (x_pos (g_x g)).
  change (g_seek (set_skip14 j g)) with (if j =? 0 then 0 else 1). change (g_skip (set_skip14 j g)) with j.
  destruct (Z.eqb_spec j 0) as [E|E]; cbn [Z.eqb]; lia.
Qed.

Lemma rfacts_skip14 : forall (g : G) j, rfacts g -> 0 <= j < 2 ^ 63 -> rfacts (set_skip14 j g).
Proof.
  intros g j (Hm & Her & Hok & Hsrc & Hio & Hz) Hj.
  split; [exact Hm|]. split; [exact Her|].
  split.
  { unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    - change (0 <= j < 2 ^ 63). exact Hj.
    - reflexivity. }
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** A read handle with a skip stored, at [h_own]. *)
Lemma rd_skip14_own : forall Y C (g : G) j s mo, h_own Y C (Some g) s mo -> g_mode g = GZ_READ -> 0 <= j < 2 ^ 63 ->
  h_own Y C (Some (set_skip14 j g)) s mo.
Proof.
  intros Y C g j s mo (Ho & Hok) Hm Hj. destruct (rfacts_of_h_ok s g C Hok Hm) as (Hrf & Hfd & Hrd).
  apply (h_own_rd Y C g _ s mo (rfacts_skip14 g j Hrf Hj) eq_refl Hfd);
    [rewrite hblk_skip14; exact Ho| exact Hrd| exact (offb_of_h_ok s g C Hok Hm)].
Qed.

(** [OB_SEEK2] for 1.4's store: a skip of 0 clears the seek ([ob_unseek]). *)
Lemma ob_skip14 : forall (g : G) k j, 0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  obound (set_skip14 j g) <= obound g + wcost k.
Proof.
  intros g k j Hk Hj. unfold set_skip14.
  destruct (Z.eqb_spec j 0) as [E|E].
  - subst j. pose proof (OB_SEEK2 g k 0 Hk Hj) as H1.
    pose proof (ob_unseek _ _ OBL (set_skip 0 (set_seek 1 g)) ltac:(cbn; lia)) as H2.
    change (obound (set_seek 0 (set_skip 0 (set_seek 1 g))) <= obound g + wcost k). lia.
  - change (obound (set_skip j (set_seek 1 g)) <= obound g + wcost k). exact (OB_SEEK2 g k j Hk Hj).
Qed.

(** The row's post, the handle changed only in x and its pending seek, the ghost as it was. *)
Lemma row_post4 : forall Y C (g g' : G) k p s0 s mo (r : Z),
  h_own Y C (Some g') s mo -> gz_step (Some g) (Some g') k -> w_grow obound wcost s0 s (Some g) (Some g') k ->
  gmove (g_fd g) p s0 s ->
  h_own Y C (hd1 (Some g) (Some g', r)) s mo /\ gz_step (Some g) (hd1 (Some g) (Some g', r)) k
  /\ w_grow obound wcost s0 s (Some g) (hd1 (Some g) (Some g', r)) k
  /\ (forall g0, Some g = Some g0 -> gmove (g_fd g0) p s0 s)
  /\ (Some g = None -> hd1 (Some g) (Some g', r) = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
Proof.
  intros Y C g g' k p s0 s mo r H1 H2 H3 H4. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [intros g0 E; injection E as <-; exact H4| intros E; discriminate E].
Qed.

(** zlib 1.4: [ml_h_ok_xs] with the seek law, junk and again. *)
Lemma seek_post14 : forall Y C (g g' : G) k p s0 mo, 0 <= k ->
  own_g (hblk (Some g) ++ Y) s0 mo -> h_ok dsinv obound s0 (Some g) C -> MLib.ml_rel g g' ->
  0 <= x_have (g_x g') < 2 ^ 31 -> 0 <= x_next (g_x g') <= 2 * g_size g -> - POS_MAX <= x_pos (g_x g') <= POS_MAX ->
  g_seek g' = (if g_skip g' =? 0 then 0 else 1) -> 0 <= g_skip g' < 2 ^ 63 ->
  (g_mode g = GZ_READ -> x_have (g_x g') <> 0 -> x_next (g_x g') + x_have (g_x g') = 2 * g_size g) ->
  (g_mode g = GZ_WRITE -> x_next (g_x g') = x_next (g_x g) /\ 0 <= x_pos (g_x g') /\ obound g' <= obound g + wcost k) ->
  g_junk g' = g_junk g -> g_again g' = g_again g ->
  gz_used g' <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g') ->
  w_cap obound wcost s0 (Some g) k C ->
  h_own Y C (Some g') s0 mo /\ gz_step (Some g) (Some g') k /\ w_grow obound wcost s0 s0 (Some g) (Some g') k
  /\ gmove (g_fd g) p s0 s0.
Proof.
  intros Y C g g' k p s0 mo Hk Ho Hok R Hh Hn Hp Hse Hsk HRd HWr Hj Hag Hu Hlo Hcap.
  pose proof R as (_ & Em & Efd & _).
  split.
  { split; [rewrite (MLib.ml_rel_blk dblocks iblocks g g' R); exact Ho|].
    refine (MLib.ml_h_ok_xs dsinv obound s0 g g' C Hok R Hh Hn Hp Hse Hsk HRd _ Hj Hag).
    intros Hw. destruct (HWr Hw) as (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|].
    pose proof (Hcap g eq_refl Hw). lia. }
  split.
  { split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Em|]. split; [exact Efd|]. split; assumption. }
  split; [| apply gmove_refl].
  intros g0 g1 E1 E2 Hw. injection E1 as <-. injection E2 as <-. rewrite Efd.
  destruct (HWr Hw) as (_ & _ & W3). lia.
Qed.

(** gzseek forward on a write handle: the offset becomes a pending skip of zeros. *)
Lemma seek_wskip_post14 : forall Y C (g : G) k j p s0 mo, 0 <= k -> g_mode g = GZ_WRITE ->
  own_g (hblk (Some g) ++ Y) s0 mo -> h_ok dsinv obound s0 (Some g) C -> w_cap obound wcost s0 (Some g) k C ->
  0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) -> j < 2 ^ 63 -> x_pos (g_x g) + j <= Z.max 0 (gz_used g) + k ->
  h_own Y C (Some (set_skip14 j g)) s0 mo /\ gz_step (Some g) (Some (set_skip14 j g)) k
  /\ w_grow obound wcost s0 s0 (Some g) (Some (set_skip14 j g)) k /\ gmove (g_fd g) p s0 s0.
Proof.
  intros Y C g k j p s0 mo Hk Hw Ho Hok Hcap Hj Hj63 Hu.
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & Hgok & Hz & _).
  pose proof Hgok as (G1 & G2 & G3 & _).
  apply (seek_post14 Y C g _ k p s0 mo Hk Ho Hok); try exact Hcap.
  - unfold MLib.ml_rel. prj. repeat split.
  - exact G1.
  - exact G2.
  - exact G3.
  - reflexivity.
  - change (0 <= j < 2 ^ 63). lia.
  - intros Hr. rewrite Hw in Hr. discriminate Hr.
  - intros _. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz)))) Hw)|].
    exact (ob_skip14 g k j Hk Hj).
  - reflexivity.
  - reflexivity.
  - rewrite used_skip14. exact Hu.
  - change (Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g)). lia.
Qed.

(** gzseek forward on a read handle: [n] bytes skipped out of [out], then the rest ([j]) stored as the skip. *)
Lemma seek_rfwd_post14 : forall Y C (g : G) k n j p s0 mo, 0 <= k -> g_mode g = GZ_READ ->
  own_g (hblk (Some g) ++ Y) s0 mo -> h_ok dsinv obound s0 (Some g) C -> w_cap obound wcost s0 (Some g) k C ->
  0 <= n <= x_have (g_x g) -> 0 <= j < 2 ^ 63 -> x_pos (g_x g) + n + j <= Z.max 0 (gz_used g) + k ->
  x_pos (g_x g) + n <= POS_MAX ->
  h_own Y C (Some (set_skip14 j (PRead.pr_upd g n))) s0 mo
  /\ gz_step (Some g) (Some (set_skip14 j (PRead.pr_upd g n))) k
  /\ w_grow obound wcost s0 s0 (Some g) (Some (set_skip14 j (PRead.pr_upd g n))) k /\ gmove (g_fd g) p s0 s0.
Proof.
  intros Y C g k n j p s0 mo Hk Hm Ho Hok Hcap Hn Hj Hu Hp.
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & Her & _ & Hgok & _ & _).
  pose proof Hgok as (G1 & G2 & G3 & _).
  destruct (Her Hm) as (_ & _ & _ & _ & A5 & _).
  assert (Hnx : 0 <= x_next (g_x g) + n <= 2 * g_size g).
  { destruct (Z.eq_dec (x_have (g_x g)) 0) as [E|E]; [lia|]. pose proof (A5 E). lia. }
  apply (seek_post14 Y C g _ k p s0 mo Hk Ho Hok); try exact Hcap.
  - unfold MLib.ml_rel. prj. repeat split.
  - change (0 <= x_have (g_x g) - n < 2 ^ 31). lia.
  - change (0 <= x_next (g_x g) + n <= 2 * g_size g). exact Hnx.
  - change (- POS_MAX <= x_pos (g_x g) + n <= POS_MAX). lia.
  - reflexivity.
  - change (0 <= j < 2 ^ 63). exact Hj.
  - intros _ H. change (x_have (g_x g) - n <> 0) in H.
    change (x_next (g_x g) + n + (x_have (g_x g) - n) = 2 * g_size g).
    assert (E : x_have (g_x g) <> 0) by lia. pose proof (A5 E). lia.
  - intros Hw. rewrite Hm in Hw. discriminate Hw.
  - reflexivity.
  - reflexivity.
  - rewrite used_skip14. change (x_pos (g_x (PRead.pr_upd g n))) with (x_pos (g_x g) + n). lia.
  - change (Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g) + n). lia.
Qed.

(** gzseek back on a read handle, after the rewind: the rewound handle [gr] with the offset stored as the skip. *)
Lemma seek_rback_post14 : forall Y C (g gr : G) k j p s0 s mo, 0 <= k -> g_mode g = GZ_READ ->
  h_own Y C (Some gr) s mo -> g_mode gr = g_mode g -> g_fd gr = g_fd g -> x_pos (g_x gr) = 0 ->
  0 <= j < 2 ^ 63 -> j <= Z.max 0 (gz_used g) + k -> gmove (g_fd g) p s0 s ->
  h_own Y C (Some (set_skip14 j gr)) s mo /\ gz_step (Some g) (Some (set_skip14 j gr)) k
  /\ w_grow obound wcost s0 s (Some g) (Some (set_skip14 j gr)) k /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g gr k j p s0 s mo Hk Hm Ho Em Efd Ep Hj Hu Hmv.
  split; [apply rd_skip14_own; [exact Ho| rewrite Em; exact Hm| exact Hj]|].
  split; [| split; [intros g0 g1 E1 _ Hw; injection E1 as <-; rewrite Hm in Hw; discriminate Hw| exact Hmv]].
  split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|].
  change (x_pos (g_x (set_skip14 j gr))) with (x_pos (g_x gr)). rewrite used_skip14, Ep. lia.
Qed.

(** A read handle as it was, after a failed rewind ([h_own] given). *)
Lemma seek_same_post : forall Y C (g : G) k p s0 s mo, 0 <= k -> g_mode g = GZ_READ ->
  h_own Y C (Some g) s mo -> gmove (g_fd g) p s0 s ->
  h_own Y C (Some g) s mo /\ gz_step (Some g) (Some g) k
  /\ w_grow obound wcost s0 s (Some g) (Some g) k /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g k p s0 s mo Hk Hm Ho Hmv.
  split; [exact Ho|].
  split; [| split; [intros g0 g1 E1 _ Hw; injection E1 as <-; rewrite Hm in Hw; discriminate Hw| exact Hmv]].
  split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.

(** gzseek64 (gzseek), zlib 1.4 with PR #1361: the absolute position first (a pending skip counted only before the
    end of the file), refused on overflow or before the start; on a read handle forward by skipping what [out] holds
    and storing the rest as the skip, back by gzrewind then storing the offset as the skip; on a write handle forward
    as a skip of zeros.  A read handle is never COPY, so the raw-copy arm is dead. *)
Lemma gzseek_m : gzseek_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                   d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzseek_s, api_s. intros off w Hoff Y C f p s0 Hroom Hlow Hon Hcap.
  assert (Hk : 0 <= Z.max 0 off) by lia.
  destruct f as [g|].
  2:{ cbn [gzseek gzseek64 gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo _ Hk H). }
  unfold gzseek, gzseek64. cbn [gret gbind gzops].
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & Her & Hm & Hgok & Hz & _).
  pose proof Hgok as (G1 & G2 & G3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G16 & _).
  pose proof (Hroom g eq_refl) as Hr. fold (gz_used g) in Hr.
  pose proof (Hlow g eq_refl) as Hlo.
  pose proof (gz_used_ok g Hgok) as Hu0.
  assert (Enrw : not_rw g = false) by (unfold not_rw; destruct Hm as [E|E]; rewrite E; reflexivity).
  rewrite Enrw.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Eerr.
  { apply mspec_ret. intros s mo [-> ->]. exact (post_same Y C (Some g) p s0 mo1 _ Hk (conj Ho Hok)). }
  destruct (negb ((w =? SEEK_SET) || (w =? SEEK_CUR))) eqn:Ewh.
  { apply mspec_ret. intros s mo [-> ->]. exact (post_same Y C (Some g) p s0 mo1 _ Hk (conj Ho Hok)). }
  cbv zeta.
  set (pos0 := if w =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)).
  assert (Hpos0 : (w = SEEK_SET /\ pos0 = 0) \/ (w = SEEK_CUR /\ x_pos (g_x g) <= pos0 <= x_pos (g_x g) + g_skip g)).
  { apply negb_false_iff, orb_true_iff in Ewh.
    destruct Ewh as [Ew|Ew]; apply Z.eqb_eq in Ew; [left| right]; (split; [exact Ew|]); unfold pos0; rewrite Ew.
    - rewrite Z.eqb_refl. reflexivity.
    - change (SEEK_CUR =? SEEK_SET) with false. cbv beta iota. destruct (negb (g_past g =? 0)); lia. }
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) eqn:Eov.
  { apply mspec_ret. intros s mo [-> ->]. exact (post_same Y C (Some g) p s0 mo1 _ Hk (conj Ho Hok)). }
  destruct (off <? - pos0) eqn:Ebs.
  { apply mspec_ret. intros s mo [-> ->]. exact (post_same Y C (Some g) p s0 mo1 _ Hk (conj Ho Hok)). }
  apply Z.ltb_ge in Ebs.
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)) eqn:Eneg.
  { apply mspec_ret. intros s mo [-> ->]. exact (post_same Y C (Some g) p s0 mo1 _ Hk (conj Ho Hok)). }
  assert (Hcopy : (g_mode g =? GZ_READ) && (g_how g =? COPY) = false).
  { destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Er|Er]; [|reflexivity].
    destruct (Her Er) as (Hhow & _). destruct Hhow as [E|(E & _)]; rewrite E; reflexivity. }
  rewrite Hcopy. cbv beta iota.
  assert (Hb : 0 <= pos0 + off <= POS_MAX /\ pos0 + off <= Z.max 0 (gz_used g) + Z.max 0 off).
  { destruct Hpos0 as [(_ & E)|(_ & E)]; lia. }
  assert (Hb63 : pos0 + off - x_pos (g_x g) < 2 ^ 63) by (unfold POS_MAX in *; lia).
  destruct (Z.ltb_spec (pos0 + off) (x_pos (g_x g))) as [Hback|Hfwd].
  - (* a backward seek *)
    destruct Hm as [Er|Ew].
    + (* reading: gzrewind, then the offset from the start stored as the skip *)
      replace (negb (g_mode g =? GZ_READ)) with false by (rewrite Er; reflexivity). cbv beta iota.
      eapply mspec_bind with (Q1 := fun (x : G * bool) s mo =>
          (snd x = false /\ fst x = g /\ h_own Y C (Some g) s mo /\ gmove (g_fd g) p s0 s)
          \/ (snd x = true /\ h_own Y C (Some (fst x)) s mo /\ gmove (g_fd g) p s0 s
              /\ exists g5, fst x = set_ain 0 (set_pos 0 g5)
                 /\ err_result (set_skip14 0 (set_again 0 (set_junk (-1)
                                  (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))))) Z_OK g5)).
      { eapply mspec_bind; [eapply mspec_pre; [apply (ml_rewind_st Y C g p s0 Er (Hon g eq_refl))|
                                              intros s mo [-> ->]; split; [reflexivity| exact (conj Ho Hok)]]|].
        intros [g' r]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hown' & Hmv & Hrr).
        apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        destruct Hrr as [(-> & ->)|(-> & Hrr)].
        - left. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hown'| exact Hmv].
        - right. split; [reflexivity|]. split; [exact Hown'|]. split; [exact Hmv| exact Hrr]. }
      intros [g2 ok]. cbn [fst snd]. apply mspec_pointwise. intros s mo HQ.
      destruct HQ as [(-> & -> & Hown' & Hmv)|(-> & Hown' & Hmv & g5 & -> & Her5)].
      * cbn [negb]. apply mspec_ret. intros s' mo' [-> ->].
        destruct (seek_same_post Y C g _ p s0 s mo Hk Er Hown' Hmv) as (H1 & H2 & H3 & H4).
        eapply row_post4; [exact H1| exact H2| exact H3| exact H4].
      * cbn [negb].
        destruct Her5 as (h & e & m & -> & He & Hh).
        assert (Eh : h = 0) by (destruct Hh as [-> | ->]; reflexivity). subst h.
        match goal with |- context [set_ain 0 (set_pos 0 ?X)] => set (gr := set_ain 0 (set_pos 0 X)) in * end.
        assert (Egm : g_mode gr = g_mode g) by reflexivity.
        assert (Egfd : g_fd gr = g_fd g) by reflexivity.
        assert (Egp : x_pos (g_x gr) = 0) by reflexivity.
        assert (Egh : x_have (g_x gr) = 0) by reflexivity.
        clearbody gr.
        rewrite ?sk_eq.
        replace (g_mode gr =? GZ_READ) with true by (rewrite Egm, Er; reflexivity).
        cbv beta iota.
        rewrite Egp, Egh. replace (pos0 + off - 0) with (pos0 + off) by lia.
        replace (if 0 >? pos0 + off then pos0 + off else 0) with 0 by (destruct (Z.gtb_spec 0 (pos0 + off)); lia).
        rewrite upd0. replace (pos0 + off - 0) with (pos0 + off) by lia. cbv beta iota.
        apply mspec_ret. intros s' mo' [-> ->].
        destruct (seek_rback_post14 Y C g gr _ (pos0 + off) p s0 s mo Hk Er Hown' Egm Egfd Egp
                    ltac:(unfold POS_MAX in *; lia) ltac:(lia) Hmv) as (H1 & H2 & H3 & H4).
        eapply row_post4; [exact H1| exact H2| exact H3| exact H4].
    + (* a write handle cannot seek back *)
      replace (negb (g_mode g =? GZ_READ)) with true by (rewrite Ew; reflexivity). cbv beta iota.
      eapply mspec_bind with (Q1 := fun x s mo => x = (g, false) /\ s = s0 /\ mo = mo1).
      { apply mspec_ret. intros s mo [-> ->]. split; [reflexivity| split; reflexivity]. }
      intros x. apply mspec_pointwise. intros s mo (-> & -> & ->). cbn [negb].
      apply mspec_ret. intros s mo [-> ->]. exact (post_same Y C (Some g) p s0 mo1 _ Hk (conj Ho Hok)).
  - (* a forward seek *)
    eapply mspec_bind with (Q1 := fun x s mo => x = (g, true) /\ s = s0 /\ mo = mo1).
    { apply mspec_ret. intros s mo [-> ->]. split; [reflexivity| split; reflexivity]. }
    intros x. apply mspec_pointwise. intros s mo (-> & -> & ->). cbn [negb].
    destruct Hm as [Er|Ew].
    + (* reading: skip what is in [out], then store the rest as the skip *)
      replace (g_mode g =? GZ_READ) with true by (rewrite Er; reflexivity).
      cbv beta iota zeta. rewrite ?sk_eq.
      set (n := if x_have (g_x g) >? pos0 + off - x_pos (g_x g) then pos0 + off - x_pos (g_x g) else x_have (g_x g)).
      assert (Hn : 0 <= n <= x_have (g_x g) /\ n <= pos0 + off - x_pos (g_x g)).
      { unfold n. destruct (Z.gtb_spec (x_have (g_x g)) (pos0 + off - x_pos (g_x g))); lia. }
      apply mspec_ret. intros s mo [-> ->].
      destruct (seek_rfwd_post14 Y C g _ n (pos0 + off - x_pos (g_x g) - n) p s0 mo1 Hk Er Ho Hok Hcap ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (H1 & H2 & H3 & H4).
      eapply row_post4; [exact H1| exact H2| exact H3| exact H4].
    + (* writing: the whole offset becomes a skip of zeros *)
      replace (g_mode g =? GZ_READ) with false by (rewrite Ew; reflexivity).
      cbv beta iota zeta.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Hz)))) Ew) as Hp0.
      assert (Hj : 0 <= pos0 + off - x_pos (g_x g) <= Z.max 0 off + (if g_seek g =? 0 then 0 else g_skip g)).
      { rewrite (gz_ok_seek g Hgok).
        destruct Hpos0 as [(_ & E)|(_ & E)]; destruct (Z.eqb_spec (g_skip g) 0); cbn [Z.eqb]; lia. }
      apply mspec_ret. intros s mo [-> ->].
      destruct (seek_wskip_post14 Y C g _ (pos0 + off - x_pos (g_x g)) p s0 mo1 Hk Ew Ho Hok Hcap Hj ltac:(lia)
                  ltac:(lia)) as (H1 & H2 & H3 & H4).
      eapply row_post4; [exact H1| exact H2| exact H3| exact H4].
Qed.

End Rows.

End WithCeiling.
