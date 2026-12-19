(** * MgTG.TdGzCloseW —         (minigzip (b), 2026-11-03, TL 12:07Z item 2): S3's TD_gzclose_w at        's
      [MgT.TdW.tdoW], every block of the handle freed

    gzclose on a write handle is gzclose_w: a pending seek (none here), gz_comp(Z_FINISH), then the tail that frees
    deflate's state and the buffers, clears the message, frees the path, closes the fd and frees the state.
    - [td_close_tail]: the tail, from any handle gz_comp may leave (buffers with a deflate stream, or none): defined,
      every block freed (blocks the tail does not free leave the account), the fd gone from lps's table.  The free
      walk is my TdGzCloseR's [td_gzclose_r] at the write side; [gd_end_k] is GzMW/MWInst's [mi_DEND] at [own_k];
      [gz_error_none_kD] is TdGzCloseR's [gz_error_none_kM] without [msg_ok].
    - [td_gzclose_w_of_comp]: gzclose from a TD fact of gz_comp(Z_FINISH) whose post gives the tail's premises.
    - [td_dloop_fin]:        's [MgWClose.dloop_fin] loop at TD, with TdGzWrite's measure: the session's output so
      far, at most [S5B] ([TdS5Bud.s5_run_bud]: a Z_FINISH call costs no more than a Z_NO_FLUSH one).
    - [td_comp_fin]: gz_comp(Z_FINISH) on a session handle.
    - [tdW_gzclose_w]: S3's TD_gzclose_w (with the lv / st range of                          ), all three WP cases;
      the fresh and failed handles run gz_init again inside gz_comp. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
(* the deflate side first, so that GzDefs' Z_OK / Z_FINISH / set_strm .. are the names in scope *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz E_Pot.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgGzLemmas MgS5Sess MgWSess MgWWrite
  MgWFirst MgWFail MgWClose MgS3C.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzKit TdGzCloseR TdS5Bud TdGzWrite TdGzInit TdGzWriteTop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section CloseTail.
Context {CE__ : Ceiling}.

(** The account may forget blocks, at a fixed ghost. *)
Lemma own_k_sub : forall (L L' Y : list bptr) F FS (s : GSt) mo,
  Permutation L (L' ++ Y) -> own_k L F FS s mo -> own_k L' F FS s mo.
Proof.
  intros L L' Y F FS s mo HP [H G]. split; [| exact G]. apply (own_g_app_l_b3 L' Y). exact (own_g_perm _ _ _ _ HP H).
Qed.

Lemma own_k_drop_hd : forall (x : bptr) (L : list bptr) F FS (s : GSt) mo, own_k (x :: L) F FS s mo -> own_k L F FS s mo.
Proof. intros x L F FS s mo H. apply (own_k_sub (x :: L) L [x]); [apply Permutation_cons_append| exact H]. Qed.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).

(** deflateEnd frees the stream's five blocks (MWInst's [mi_DEND], at [own_k]). *)
Lemma gd_end_k : forall X (d : GDS) F FS,
  mspec (own_k (dblk gr_dblocks d ++ X) F FS) (gr_d_end d) (fun _ => own_k X F FS).
Proof.
  intros X d F FS. unfold gr_d_end, gd_end_of.
  apply (mspec_pre _ (own_k (fst (dd_b d) :: fst (dd_h d) :: fst (dd_p d) :: fst (dd_w d) :: fst (dd_s d) :: X) F FS)).
  2: { intros s mo H. eapply own_k_perm; [| exact H]. unfold dblk, ablk, gr_dblocks, dblocks. cbn [map app fst].
       apply Permutation_sym, perm5_b3. }
  eapply mspec_seq; [apply (g_free_spec_k _ (dd_b d) F FS)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_k _ (dd_h d) F FS)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_k _ (dd_p d) F FS)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_k _ (dd_w d) F FS)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_k _ (dd_s d) F FS)|]; intros _.
  apply mspec_ret. intros s mo H. exact H.
Qed.

(** gz_error(err, NULL) frees the message unless an earlier Z_MEM_ERROR kept it; either way it leaves the handle and
    the account (TdGzCloseR's [gz_error_none_kM], no [msg_ok]). *)
Lemma gz_error_none_kD : forall X (g : G) err F FS,
  mspec (own_k (oblk (option_map fst (g_msg g)) ++ X) F FS) (gz_error gops g err None)
        (fun g' s mo => own_k X F FS s mo /\ g_self g' = g_self g /\ g_path g' = g_path g /\ g_fd g' = g_fd g).
Proof.
  intros X g err F FS. unfold gz_error. cbn [gbind gret gfree gmalloc gzopsMg].
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k X F FS s mo /\ g1 = set_msg None g).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + destruct (negb (g_err g =? Z_MEM_ERROR)); cbv iota.
      * eapply mspec_seq; [apply (g_free_spec_k X p F FS)|].
        intros _. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
      * eapply mspec_seq; [apply mspec_ret; intros s mo H; exact H|].
        intros _. apply mspec_ret. intros s mo H. split; [| reflexivity].
        cbn [oblk option_map app fst] in H. exact (own_k_drop_hd _ _ _ _ _ _ H).
    + apply mspec_ret. intros s mo H. split; [exact H|]. rewrite <- Em. symmetry. apply set_msg_same.
  - intros g1. apply mspec_pure. intros ->. cbv zeta. apply mspec_ret. intros s mo H.
    split; [exact H|]. destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); repeat split.
Qed.

(** gzclose_w after gz_comp: GzWrite's text with [ops] at [gzopsMg]. *)
Definition close_tail (g2 : G) (rv : Z) : M GSt (option G * Z) :=
  gbind gops
    (if negb (g_size g2 =? 0) then
       gbind gops
         (if g_direct g2 =? 0 then
            gbind gops
              (match s_z (g_strm g2) with
               | ZDef d => gbind gops (gd_end gops d) (fun _ => gret gops tt)
               | _ => gunr gops
               end)
              (fun _ => gfree gops (b_ptr (g_out g2)))
          else gret gops tt)
         (fun _ => gfree gops (b_ptr (g_in g2)))
     else gret gops tt)
    (fun _ =>
       gbind gops (gz_error gops g2 Z_OK None) (fun g3 =>
       gbind gops (gfree gops (Some (fst (g_path g3)))) (fun _ =>
       gbind gops (c_close gops (g_fd g3)) (fun rc =>
       let rv3 := match rc with inr _ => Z_ERRNO | inl _ => rv end in
       gbind gops (gfree gops (Some (g_self g3))) (fun _ =>
       gret gops (None, rv3)))))).

(** The tail frees every block of the handle and leaves no lps entry at its fd. *)
Lemma td_close_tail : forall (g2 : G) (rv : Z) (s0 : GSt),
  fd_rangeb (g_fd g2) = true ->
  (g_size g2 = 0 \/ (g_size g2 <> 0 /\ g_direct g2 = 0 /\ exists d, s_z (g_strm g2) = ZDef d)) ->
  tdoW (hb g2) (fun s => s = s0) (close_tail g2 rv) (fun _ => [])
       (fun _ s => fd_lookup (gs_fds s) (wz (g_fd g2)) = None).
Proof.
  intros g2 rv s0 Hfd Hz X. unfold close_tail. cbn [gret gbind gfree gzopsMg gd_end gunr].
  apply mspec_pointwise. intros s1 mo1 [-> [Ho Hw]].
  set (F := gs_fds s0). set (FS := gs_fs s0).
  (* deflate's state and the buffers *)
  eapply mspec_seq with
    (R := own_k (fst (g_self g2) :: fst (fst (g_path g2)) :: oblk (option_map fst (g_msg g2)) ++ X) F FS).
  { destruct Hz as [Es | (Es & Ed & d & Ez)].
    - replace (negb (g_size g2 =? 0)) with false by (rewrite Es; reflexivity). cbv iota.
      apply mspec_ret. intros s mo [-> ->].
      apply (own_k_sub (hb g2 ++ X) _ (MHandle.zblk gr_dblocks gr_iblocks (s_z (g_strm g2))));
        [| apply own_k_intro; exact Ho].
      rewrite hblk_eq, Es. cbn [Z.eqb app]. apply perm_skip, perm_skip. rewrite <- !app_assoc.
      apply Permutation_app_head, Permutation_app_comm.
    - replace (negb (g_size g2 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Es).
      replace (g_direct g2 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Ed).
      cbv iota. rewrite Ez. cbv iota.
      eapply mspec_seq.
      { eapply mspec_seq.
        { eapply mspec_seq.
          { eapply mspec_pre; [apply (gd_end_k (oblk (b_ptr (g_out g2)) ++ oblk (b_ptr (g_in g2))
                                                 ++ fst (g_self g2) :: fst (fst (g_path g2))
                                                 :: oblk (option_map fst (g_msg g2)) ++ X) d F FS)|].
            intros s mo [-> ->]. eapply own_k_perm; [| apply own_k_intro; exact Ho].
            rewrite hblk_eq. replace (g_size g2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Es).
            rewrite Ez. cbn [zblk]. apply perm_close_bigM. }
          intros _. apply mspec_ret. intros s mo H. exact H. }
        intros _. apply g_free_o_spec_k. }
      intros _. apply g_free_o_spec_k. }
  intros _.
  (* gz_error(state, Z_OK, NULL): the message *)
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k (fst (g_self g2) :: fst (fst (g_path g2)) :: X) F FS s mo
                                               /\ g_self g1 = g_self g2 /\ g_path g1 = g_path g2 /\ g_fd g1 = g_fd g2).
  { eapply mspec_pre; [apply (gz_error_none_kD (fst (g_self g2) :: fst (fst (g_path g2)) :: X) g2 Z_OK F FS)|].
    intros s mo Hk. eapply own_k_perm; [| exact Hk].
    exact (Permutation_app_swap_app [fst (g_self g2); fst (fst (g_path g2))] (oblk (option_map fst (g_msg g2))) X). }
  intros g1. apply mspec_pointwise. intros s2 mo2 ((Hk2 & E1 & E2) & Esf & Epa & Efd).
  rewrite Epa, Efd, Esf.
  (* the path *)
  eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k (fst (g_self g2) :: X) (fst (g_path g2)) F FS)|]|].
  { intros s mo [-> ->]. eapply own_k_perm; [apply perm_swap|]. split; [exact Hk2| split; assumption]. }
  intros _.
  (* close(fd) *)
  unfold c_close. cbn [gbind gret gzopsMg gsys_close].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (fst (g_self g2) :: X) s mo /\ gwf s
                                              /\ fd_lookup (gs_fds s) (wz (g_fd g2)) = None).
  { apply mspec_pointwise. intros s3 mo3 (Hk3 & E31 & E32).
    eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_close_gone (fst (g_self g2) :: X) (g_fd g2) s3 Hfd)|]|].
    - intros s mo [-> ->]. split; [reflexivity|]. split; [exact Hk3|].
      unfold gwf, chan012 in Hw |- *. rewrite E31, E32. exact Hw.
    - intros v. apply mspec_ret. intros s mo ((Ho' & Hw') & L & _). split; [exact Ho'|]. split; [exact Hw'| exact L]. }
  (* the handle *)
  intros rc. cbv zeta. apply mspec_pointwise. intros s4 mo4 (Hk4 & Hw4 & L4).
  eapply mspec_bind; [eapply mspec_pre; [apply (g_free_spec_k X (g_self g2) (gs_fds s4) (gs_fs s4))|]|].
  { intros s mo [-> ->]. apply own_k_intro. exact Hk4. }
  intros u5. apply mspec_ret. intros s mo (Ho5 & E51 & E52). split.
  - rewrite E51. exact L4.
  - split; [exact Ho5|]. unfold gwf, chan012 in Hw4 |- *. rewrite E51, E52. exact Hw4.
Qed.

(** What gz_comp(Z_FINISH) must give the tail. *)
Definition PT (g : G) (r : G * Z) : Prop :=
  fd_rangeb (g_fd (fst r)) = true /\ g_fd (fst r) = g_fd g
  /\ (g_size (fst r) = 0 \/ (g_size (fst r) <> 0 /\ g_direct (fst r) = 0 /\ exists d, s_z (g_strm (fst r)) = ZDef d)).

Variable gfuel : nat.

(** gzclose of a write handle with no seek pending, from gz_comp(Z_FINISH)'s TD fact. *)
(* zlib 1.4 (s2, 2026-11-12): the pending seek gzclose_w tests is [skip] (1.3.1: [seek]) *)
Lemma td_gzclose_w_of_comp : forall (g : G) (s0 : GSt), g_mode g = GZ_WRITE -> g_skip g = 0 ->
  tdoW (hb g) (fun s => s = s0) (gz_comp gops gfuel g Z_FINISH) (fun r => hb (fst r)) (fun r _ => PT g r) ->
  tdoW (hb g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
       (fun _ s => fd_lookup (gs_fds s) (wz (g_fd g)) = None).
Proof.
  intros g s0 Hm Hk HC.
  unfold gzclose. replace (g_mode g =? GZ_READ) with false by (rewrite Hm; reflexivity). cbv iota.
  unfold gzclose_w. replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hm; reflexivity). cbv iota.
  unfold gz_seek_pending. rewrite Hk. cbn [negb Z.eqb].
  eapply (tdoW_bind (hb g) (fun s => s = s0)) with (O1 := fun _ => hb g) (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g1 r1]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota zeta.
  eapply tdoW_bind; [exact HC|].
  intros [g2 r2]. apply tdoW_pointwise. intros s H. destruct H as (Hfd2 & Efd & Hz). cbn [fst] in Hfd2, Efd, Hz.
  cbv beta iota zeta.
  rewrite <- Efd. exact (td_close_tail g2 _ s Hfd2 Hz).
Qed.

End CloseTail.

(* ------------------------------------------------------------------------- *)
(* gz_comp(Z_FINISH) on a session                                            *)
(* ------------------------------------------------------------------------- *)

Section FinLoop.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).
(* #2049 (       m8): the .gz file is named by its inode (MgWFile m3) *)
Variable p : Fs.ino.
Variable x0 : deflate_state.
(** The session's start: deflateInit2's state, at a level and strategy in range ([TdS5Bud.s5_dinit_bud]). *)
Hypothesis Hq0 : dinvq x0.
Hypothesis Hb0 : 0 <= ebud x0 <= 23.
(** S5's Z_FINISH facts in session form (       's B6: Mg3/MgWClose's FIN1T / FIN2T), and [x0] a deflateInit2
    state in range (MgWClose's X0); carried here by          *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis X0 : exists (Gj : N -> Z -> Z) (lv st : Z),
  0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ x0 = dinitG2_of Gj cs0 lv st.

(** A session within the fed bound, Z_FINISH calls allowed: its file and pending output are below [S5B]. *)
Lemma wsessF_bound : forall (g : G) (s : GSt) (fed : list Z),
  wsessF p x0 g s fed -> zlen fed <= MG_MAXSIZE ->
  exists file, wfile s (g_fd g) p file /\ zlen file + zlen (out_pend g) <= S5B.
Proof.
  intros g s fed Hs Hf.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Hft & Efed & Eav & Hby & Hsh & Hw
                  & Hfile).
  assert (Hfo : zlen (s5_fed ops) <= MG_MAXSIZE)
    by (rewrite Efed, zlen_app' in Hf; pose proof (zlen_nn_b3 added); lia).
  assert (Hops' : Forall (fun o => 0 <= op_ao o < 2 ^ 31 /\ nf_or_fin (op_flush o)) ops).
  { eapply Forall_impl; [| exact Hops]. intros o [H1 H2]. split; [lia| exact H2]. }
  destruct (s5_run_bud ops x0 [] (dd_x d) u codes outs Hq0 ltac:(lia) Hops'
              ltac:(change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE in Hfo; lia) Erun) as [H1 H2].
  change (zlen (@nil Z)) with 0 in H1. pose proof (zlen_nn_b3 u).
  destruct (Hfile ltac:(unfold MG_MAXSIZE in *; lia)) as (file & Eo & Hwf).
  exists file. split; [exact Hwf|]. rewrite Eo, zlen_app' in H1. unfold S5B. lia.
Qed.

(** gz_comp's deflate loop at Z_FINISH (       's [dloop_fin]), defined: fuel above what the session may still
    write.  The handle's blocks are kept. *)
Lemma td_dloop_fin : forall (n : nat) (g : G) (s0 : GSt) (fed : list Z) (prev : Z) (O : list bptr),
  wsessF p x0 g s0 fed -> zlen fed <= MG_MAXSIZE -> bytes_ok fed ->
  (forall file, wfile s0 (g_fd g) p file -> S5B - (zlen file + zlen (out_pend g)) < Z.of_nat n) ->
  tdoW O (fun s => s = s0) (gz_dloop gops gfuel n g Z_FINISH prev) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  induction n as [|n IH]; intros g s0 fed prev O Hs Hf HB Hfu.
  { destruct (wsessF_bound g s0 fed Hs Hf) as (file & Hwf & Hb). specialize (Hfu file Hwf).
    cbn [Z.of_nat] in Hfu. lia. }
  (* the deflate call and what follows *)
  assert (STEP : forall (g2 : G) (s2 : GSt), wsessF p x0 g2 s2 fed -> 0 < s_aout (g_strm g2) ->
    (forall file, wfile s2 (g_fd g2) p file -> S5B - (zlen file + zlen (out_pend g2)) < Z.of_nat (S n)) ->
    hb g2 = hb g ->
    tdoW O (fun s => s = s2)
      (match s_z (g_strm g2) with
       | ZDef d =>
           in_read gops g2 (fun inb =>
           let have := s_aout (g_strm g2) in
           let '(d', used, outb, rc) := gd_deflate gops d inb have Z_FINISH in
           let g3 := out_put outb (in_advance used (set_z (ZDef d') g2)) in
           if rc =? Z_STREAM_ERROR
           then gbind gops (gz_error gops g3 Z_STREAM_ERROR (Some msg_deflate_corrupt)) (fun g' => gret gops (g', -1))
           else if have - s_aout (g_strm g3) =? 0 then gret gops (g3, 0) else gz_dloop gops gfuel n g3 Z_FINISH rc)
       | _ => gunr gops
       end) (fun _ => O) (fun r _ => hb (fst r) = hb g)).
  { intros g2 s2 Hs2 Hpos Hfu2 Hk2.
    pose proof Hs2 as (d & _ & _ & _ & _ & _ & Ez & _ & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
    (* zlib 1.4 line of the model (s2): deflate's input is read through [in_read]; this handle's source is long *)
    pose proof (hshape_long g2 Hsh2) as Hlong2.
    destruct Hsh2 as (_ & Hol2 & Hx2 & Hna2 & _).
    rewrite Ez. cbv beta iota. rewrite in_read_long by exact Hlong2. cbv beta zeta.
    change (gd_deflate gops d) with (gd_deflate_of d). rewrite gd_deflate_s5.
    remember (s5_call (dd_x d) (in_avail g2) (s_aout (g_strm g2)) Z_FINISH) as r eqn:Er.
    cbv beta iota.
    change (out_put (s5_out (fst r)) (in_advance (s5_used (fst r)) (set_z (ZDef (set_dx d (fst r))) g2)))
      with (g_after g2 d r).
    destruct (dcall_fin p x0 FIN1 FIN2 X0 g2 s2 fed d r Hs2 Ez Hpos Er HB ltac:(unfold MG_MAXSIZE in Hf; lia))
      as (Hrc & Hok & Hlive & Ha3 & ops & u & codes & outs & Ez3 & Erun3 & Hq3 & Hst3 & Hops3 & Hft3 & Efed3 & Eav3
          & Hby3 & Hsh3 & Hw3 & Hf3 & Hfe3).
    replace (snd r =? Z_STREAM_ERROR) with false
      by (symmetry; apply Z.eqb_neq; destruct Hrc as [E| E]; rewrite E; discriminate).
    rewrite Ha3. replace (s_aout (g_strm g2) - (s_aout (g_strm g2) - zlen (s5_out (fst r))))
      with (zlen (s5_out (fst r))) by lia.
    assert (HsF3 : wsessF p x0 (g_after g2 d r) s2 fed).
    { exists (set_dx d (fst r)), ops, u, (codes ++ [snd r]), outs, [].
      split; [exact Ez3|]. split; [exact Erun3|]. split; [exact Hq3|]. split; [exact Hst3|]. split; [exact Hops3|].
      split; [exact Hft3|].
      split; [rewrite app_nil_r; exact Efed3|]. split; [rewrite app_nil_r; exact Eav3|].
      split; [rewrite app_nil_r; exact Hby3|]. split; [exact Hsh3|]. split; [exact Hw3|].
      exact Hf3. }
    destruct (zlen (s5_out (fst r)) =? 0) eqn:E0.
    - cbn [gret gzopsMg]. apply tdoW_ret. intros _ _. cbn [fst]. rewrite (hb_after g2 d r Ez). exact Hk2.
    - apply Z.eqb_neq in E0.
      destruct Hsh3 as (_ & _ & _ & _ & Ha03 & _). rewrite Ha3 in Ha03.
      assert (Hz0 : 0 <= zlen (s5_out (fst r))) by (unfold zlen; lia).
      assert (Hfu3 : forall file, wfile s2 (g_fd (g_after g2 d r)) p file ->
                       S5B - (zlen file + zlen (out_pend (g_after g2 d r))) < Z.of_nat n).
      { intros file Hwf. rewrite ga_fd in Hwf. specialize (Hfu2 file Hwf).
        rewrite (ga_pend g2 d r Hx2 ltac:(lia)), zlen_app'. rewrite Nat2Z.inj_succ in Hfu2. lia. }
      eapply tdoW_conseq; [| exact (IH (g_after g2 d r) s2 fed (snd r) O HsF3 Hf HB Hfu3) |];
        [intros s' Hs'; exact Hs' | intros a s' Ha; cbv beta in Ha |- *; rewrite Ha, (hb_after g2 d r Ez); exact Hk2]. }
  pose proof Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Hft & Efed & Eav & Hby & Hsh & Hw
                    & Hfile).
  pose proof Hsh as (Hsz & Hol & Hx & Hna & Ha0 & Hfd & Hain & Hain31 & Hoff).
  (* #2049 (       m8): the fd's file and its room below 2^62 (wloop_ok's new premises), from [wsessF_bound] *)
  destruct (wsessF_bound g s0 fed Hs Hf) as (file0 & Hwf0 & Hbd0).
  assert (Hwb0 : zlen file0 + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62).
  { assert (Hp0 : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
    rewrite <- Hp0. unfold S5B, MG_MAXSIZE in Hbd0. lia. }
  (* zlib 1.4 (s2): gz_wloop's handle is [g] with some [again] (MgWLoop.wl_g) *)
  pose proof (wloop_ok vsnprintf gfuel g p s0 file0 Hwf0 Hfd Hx ltac:(lia) Hwb0) as WL.
  destruct (wl_g_eq g) as [ag Eag]. rewrite Eag in WL. clear Eag.
  cbn [gz_dloop].
  replace (negb (Z_FINISH =? Z_NO_FLUSH)) with true by reflexivity.
  replace (negb (Z_FINISH =? Z_FINISH)) with false by reflexivity. cbn [andb orb].
  (* the write-out, when out is full or the last call ended the stream (       's WOUT) *)
  assert (WOUT : forall (g2 : G), (s_aout (g_strm g) = 0 /\ g2 = set_xnext 0 (set_nout 0
                                     (set_aout (g_size (set_xnext (s_nout (g_strm g)) (set_again ag g))) (set_xnext (s_nout (g_strm g)) (set_again ag g)))))
                                \/ (s_aout (g_strm g) <> 0 /\ g2 = set_xnext (s_nout (g_strm g)) (set_again ag g)) ->
           forall s1, wfile_w s1 (g_fd g) p ->
           (forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
              wfile s1 (g_fd g) p (file ++ out_pend g)) ->
           wsessF p x0 g2 s1 fed /\ 0 < s_aout (g_strm g2) /\ out_pend g2 = []).
  { intros g2 Hg2 s1 Hw1 Hf1.
    assert (Ep2 : out_pend g2 = []).
    { destruct Hg2 as [[_ ->]| [_ ->]]; unfold out_pend; cbn; [reflexivity| rewrite Z.sub_diag; reflexivity]. }
    assert (Ef2 : g_fd g2 = g_fd g) by (destruct Hg2 as [[_ ->]| [_ ->]]; reflexivity).
    assert (Ei2 : in_avail g2 = in_avail g) by (destruct Hg2 as [[_ ->]| [_ ->]]; reflexivity).
    split; [| split; [| exact Ep2]].
    - exists d, ops, u, codes, outs, added.
      split; [destruct Hg2 as [[_ ->]| [_ ->]]; exact Ez|]. split; [exact Erun|]. split; [exact Hq|].
      split; [rewrite Ei2; exact Hst|]. split; [exact Hops|]. split; [exact Hft|]. split; [exact Efed|].
      split; [rewrite Ei2; exact Eav|].
      split; [exact Hby|].
      split.
      + destruct Hg2 as [[Ea ->]| [Ea ->]]; unfold hshape; cbn [g_size g_out g_x x_next g_strm s_nout s_aout g_fd s_ain
          set_xnext set_nout set_aout set_x GzDefs.set_strm set_again].
        * change (in_avail (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
            with (in_avail g).
          change (src_off (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
            with (src_off g).
          split; [exact Hsz|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hfd|].
          split; [exact Hain|]. split; [exact Hain31| exact Hoff].
        * change (in_avail (set_xnext (s_nout (g_strm g)) (set_again ag g))) with (in_avail g).
          change (src_off (set_xnext (s_nout (g_strm g)) (set_again ag g))) with (src_off g).
          split; [exact Hsz|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hfd|].
          split; [exact Hain|]. split; [exact Hain31| exact Hoff].
      + split; [rewrite Ef2; exact Hw1|].
        intros Hlt. destruct (Hfile Hlt) as (file & Eo & Hwf).
        exists (file ++ out_pend g). split.
        * rewrite Eo, Ep2, app_nil_r. reflexivity.
        * rewrite Ef2. apply Hf1; [exact Hwf|].
          assert (Hp : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
          rewrite Eo in Hlt. unfold zlen in Hlt, Hp |- *. rewrite length_app in Hlt. lia.
    - destruct Hg2 as [[Ea ->]| [Ea ->]]; cbn; lia. }
  (* the fuel after a write-out: the file grew by the pending bytes, which are now gone *)
  assert (FUEL : forall (g2 : G) s1 file, wfile s0 (g_fd g) p file ->
            zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
            wfile s1 (g_fd g) p (file ++ out_pend g) -> g_fd g2 = g_fd g -> out_pend g2 = [] ->
            forall file', wfile s1 (g_fd g2) p file' -> S5B - (zlen file' + zlen (out_pend g2)) < Z.of_nat (S n)).
  { intros g2 s1 file Hwf Hl Hwf2 Efd2 Ep2 file' Hwf'. rewrite Ep2. change (zlen (@nil Z)) with 0.
    rewrite Efd2 in Hwf'.
    rewrite (wfile_len s1 (g_fd g) p file' (file ++ out_pend g) Hwf' Hwf2), zlen_app'.
    specialize (Hfu file Hwf). lia. }
  destruct (s_aout (g_strm g) =? 0) eqn:Ea.
  - (* out is full: write it out, then reset it *)
    apply Z.eqb_eq in Ea. cbn [orb].
    destruct (wsessF_bound g s0 fed Hs Hf) as (file & Hwf & Hb).
    assert (Hp : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
    set (g2 := set_xnext 0 (set_nout 0 (set_aout (g_size (set_xnext (s_nout (g_strm g)) (set_again ag g)))
                                                (set_xnext (s_nout (g_strm g)) (set_again ag g))))).
    eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O)
      (Q := fun r s => r = (g2, 0) /\ wfile_w s (g_fd g) p
            /\ forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                 wfile s (g_fd g) p (file ++ out_pend g)).
    { eapply tdoW_bind.
      { exact (tdoW_sall O _ _ _ _ _
                 (td_wloop vsnprintf gfuel g p file O s0 Hwf Hfd Hx ltac:(lia) ltac:(unfold S5B, MG_MAXSIZE in *; lia)
                    ltac:(lia))
                 WL). }
      intros [g1 r1]. apply tdoW_pointwise. intros s1 (_ & E1 & E2 & Hw1 & Hf1). cbn [fst snd] in E1, E2.
      subst r1 g1. cbv beta iota.
      replace (0 =? -1) with false by reflexivity.
      replace (s_aout (g_strm (set_xnext (s_nout (g_strm g)) (set_again ag g))) =? 0) with true
        by (symmetry; apply Z.eqb_eq; exact Ea).
      cbv iota. cbn [gret gzopsMg]. apply tdoW_ret. intros s ->.
      split; [reflexivity|]. split; [exact Hw1| exact Hf1]. }
    intros [g2' r2]. apply tdoW_pointwise. intros s (E2 & Hw1 & Hf1). injection E2 as -> ->.
    cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    destruct (WOUT g2 (or_introl (conj Ea eq_refl)) s Hw1 Hf1) as (Hs2 & Hp2 & Hd2).
    apply (STEP g2 s Hs2 Hp2); [| unfold g2; rewrite !hblk_eq; reflexivity].
    exact (FUEL g2 s file Hwf ltac:(unfold S5B, MG_MAXSIZE in *; lia)
                (Hf1 file Hwf ltac:(unfold S5B, MG_MAXSIZE in *; lia)) eq_refl Hd2).
  - apply Z.eqb_neq in Ea. cbn [orb].
    destruct (prev =? Z_STREAM_END) eqn:Ep.
    + (* the stream ended: write out what is pending, keep the room *)
      destruct (wsessF_bound g s0 fed Hs Hf) as (file & Hwf & Hb).
      assert (Hp : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
      set (g2 := set_xnext (s_nout (g_strm g)) (set_again ag g)).
      eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O)
        (Q := fun r s => r = (g2, 0) /\ wfile_w s (g_fd g) p
              /\ forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                   wfile s (g_fd g) p (file ++ out_pend g)).
      { eapply tdoW_bind.
        { exact (tdoW_sall O _ _ _ _ _
                   (td_wloop vsnprintf gfuel g p file O s0 Hwf Hfd Hx ltac:(lia)
                      ltac:(unfold S5B, MG_MAXSIZE in *; lia) ltac:(lia))
                   WL). }
        intros [g1 r1]. apply tdoW_pointwise. intros s1 (_ & E1 & E2 & Hw1 & Hf1). cbn [fst snd] in E1, E2.
        subst r1 g1. cbv beta iota.
        replace (0 =? -1) with false by reflexivity.
        replace (s_aout (g_strm (set_xnext (s_nout (g_strm g)) (set_again ag g))) =? 0) with false
          by (symmetry; apply Z.eqb_neq; exact Ea).
        cbv iota. cbn [gret gzopsMg]. apply tdoW_ret. intros s ->.
        split; [reflexivity|]. split; [exact Hw1| exact Hf1]. }
      intros [g2' r2]. apply tdoW_pointwise. intros s (E2 & Hw1 & Hf1). injection E2 as -> ->.
      cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      destruct (WOUT g2 (or_intror (conj Ea eq_refl)) s Hw1 Hf1) as (Hs2 & Hp2 & Hd2).
      apply (STEP g2 s Hs2 Hp2); [| unfold g2; rewrite !hblk_eq; reflexivity].
      exact (FUEL g2 s file Hwf ltac:(unfold S5B, MG_MAXSIZE in *; lia)
                  (Hf1 file Hwf ltac:(unfold S5B, MG_MAXSIZE in *; lia)) eq_refl Hd2).
    + (* room and no stream end: deflate now *)
      eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, 0) /\ s = s0).
      { cbv iota. cbn [gret gzopsMg]. apply tdoW_ret. intros s ->. split; reflexivity. }
      intros [g' r']. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->.
      cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      exact (STEP g s0 Hs ltac:(lia) Hfu eq_refl).
Qed.

(** gz_comp(Z_FINISH) on a session handle (       's [comp_fin]), defined, the handle's blocks kept. *)
Lemma td_comp_fin : forall (g : G) (s0 : GSt) (fed : list Z) (O : list bptr),
  wsess p x0 g s0 fed -> g_direct g = 0 -> g_reset g = 0 -> zlen fed <= MG_MAXSIZE -> bytes_ok fed ->
  tdoW O (fun s => s = s0) (gz_comp gops gfuel g Z_FINISH) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  intros g s0 fed O Hs Hd Hr Hf HB.
  pose proof Hs as (d & ops & u & codes & outs & added & Ez & _ & _ & Hst & _ & _ & _ & _ & Hsh & _).
  pose proof Hsh as ((Hsz0 & Hsz1) & _).
  unfold gz_comp. cbn [gbind gret gzopsMg].
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g0 r0]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. rewrite Hd. cbv iota. cbn [negb Z.eqb].
  eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, false) /\ s = s0).
  { rewrite Hr. cbn [negb Z.eqb]. apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g1 st]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota.
  eapply tdoW_bind.
  { apply (td_dloop_fin gfuel g s0 fed Z_OK O (wsess_F p x0 g s0 fed Hs) Hf HB).
    intros file _. pose proof (zlen_nn_b3 file). pose proof (zlen_nn_b3 (out_pend g)). unfold S5B, MG_MAXSIZE. lia. }
  intros [g2 r2]. cbv beta iota. destruct (r2 =? -1).
  - apply tdoW_ret. intros s' H. exact H.
  - replace (Z_FINISH =? Z_FINISH) with true by reflexivity. cbv iota.
    apply tdoW_ret. intros s' H. cbn [fst] in H |- *. rewrite <- H. rewrite !hblk_eq. reflexivity.
Qed.

End FinLoop.

(* ------------------------------------------------------------------------- *)
(* S3's TD_gzclose_w                                                         *)
(* ------------------------------------------------------------------------- *)

Section CloseTop.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).
(* the inode the handle's write fd holds (State.FdFileW; Mg3.MgS3C's [WP]) *)
Variable pOUT : Fs.ino.
(*        's B6, carried here by          S5's Z_FINISH facts in session form (Mg3/MgWClose). *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.

(** gz_comp(Z_FINISH) on a session handle, with what the tail needs. *)
Lemma td_comp_fin_ws : forall (Gj : N -> Z -> Z) (lv st : Z) (g : G) (s0 : GSt) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> wstate pOUT (dinitG2_of Gj cs0 lv st) g s0 fed -> zlen fed <= MG_MAXSIZE ->
  bytes_ok fed ->
  tdoW (hb g) (fun s => s = s0) (gz_comp gops gfuel g Z_FINISH) (fun r => hb (fst r)) (fun r _ => PT g r).
Proof.
  intros Gj lv st g s0 fed Hlv Hst (Hs & (Hm1 & Hm2 & Hd & Hr & Hk) & _ & _) Hf HB.
  assert (HX0 : exists (Gj' : N -> Z -> Z) (lv' st' : Z),
            0 <= lv' <= 9 /\ 0 <= st' <= Z_FIXED /\ dinitG2_of Gj cs0 lv st = dinitG2_of Gj' cs0 lv' st')
    by (exists Gj, lv, st; split; [exact Hlv|]; split; [exact Hst| reflexivity]).
  assert (Hq0 : dinvq (dinitG2_of Gj cs0 lv st)) by (unfold dinitG2_of; apply dinvq_init; [exact Hlv| exact Hst]).
  assert (Hb0 : 0 <= ebud (dinitG2_of Gj cs0 lv st) <= 23) by (rewrite s5_dinit_bud; lia).
  apply tdoW_O_eq.
  eapply tdoW_conseq;
    [intros s Hs'; exact Hs'
    | exact (tdoW_sall _ _ _ _ _ _
               (td_comp_fin vsnprintf gfuel GFUEL pOUT _ Hq0 Hb0 FIN1 FIN2 HX0 g s0 fed (hb g) Hs Hd Hr Hf HB)
               (comp_fin vsnprintf gfuel pOUT _ FIN1 FIN2 HX0 g s0 fed HB ltac:(unfold MG_MAXSIZE in Hf; lia)
                  Hs Hd Hr))
    |].
  intros a s (Hk2 & E1 & E2 & Efd & Esz & Edir & Epath & Eself). split; [exact Hk2|].
  pose proof E2 as (d & ops & u & codes & outs & Ez & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
  destruct Hsh2 as ((Hsz0 & _) & _ & _ & _ & _ & Hfd2 & _).
  split; [exact Hfd2|]. split; [exact Efd|]. right. split; [lia|]. split; [rewrite Edir; exact Hd|].
  exists d. exact Ez.
Qed.

(** gz_comp(Z_FINISH) on a handle with no buffers (fresh, or its gz_init failed): gz_init, then on success the
    session's gz_comp. *)
Lemma td_comp_fin_fresh : forall (g : G) (s0 : GSt),
  wfresh_any pOUT g s0 -> 0 <= lv_of (g_level g) <= 9 -> 0 <= g_strategy g <= Z_FIXED ->
  tdoW (hb g) (fun s => s = s0) (gz_comp gops gfuel g Z_FINISH) (fun r => hb (fst r)) (fun r _ => PT g r).
Proof.
  intros g s0 Hfa Hlv Hst.
  pose proof Hfa as (Hsz & Hwant & Hm1 & Hm3 & Hm4 & Hm5 & Hain & Hoff & Hio & Hfd & Hwf & Hst2).
  assert (Hw8 : 8 <= g_want g) by (rewrite Hwant; unfold GZBUFSIZE; lia).
  unfold gz_comp. cbn [gbind gret gzopsMg].
  rewrite Hsz. cbn [Z.eqb]. cbv iota.
  eapply tdoW_bind.
  { exact (tdoW_sall _ _ _ _ _ _ (tdoW_gz_init vsnprintf g s0 Hsz Hm3 Hw8) (gz_init_any vsnprintf pOUT g s0 Hfa)). }
  intros [g0 r0]. apply tdoW_pointwise.
  intros s (Efd0 & Hq & [(E0 & Gj & Hw0 & Em0 & Ed0 & Er0 & Ek0) | (E0 & Hk0)]); cbn [fst snd] in *; subst r0;
    cbv beta iota.
  - (* the session started: gz_comp's rest is the session's gz_comp *)
    pose proof Hw0 as (d & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((Hsz0 & _) & _) & _).
    assert (Hq0 : dinvq (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)))
      by (unfold dinitG2_of; apply dinvq_init; [exact Hlv| exact Hst]).
    assert (Hb0 : 0 <= ebud (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) <= 23)
      by (rewrite s5_dinit_bud; lia).
    assert (HX0 : exists (Gj' : N -> Z -> Z) (lv' st' : Z),
              0 <= lv' <= 9 /\ 0 <= st' <= Z_FIXED
              /\ dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g) = dinitG2_of Gj' cs0 lv' st')
      by (exists Gj, (lv_of (g_level g)), (g_strategy g); split; [exact Hlv|]; split; [exact Hst| reflexivity]).
    assert (HB0 : bytes_ok []) by (unfold bytes_ok; constructor).
    pose proof (td_comp_fin vsnprintf gfuel GFUEL pOUT _ Hq0 Hb0 FIN1 FIN2 HX0 g0 s [] (hb g0) Hw0 Ed0 Er0
                  ltac:(change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE; lia) HB0) as H.
    pose proof (comp_fin vsnprintf gfuel pOUT _ FIN1 FIN2 HX0 g0 s [] HB0
                  ltac:(change (zlen (@nil Z)) with 0; lia) Hw0 Ed0 Er0) as HS.
    unfold gz_comp in H, HS. cbn [gbind gret gzopsMg] in H. cbn [gbind gret gr_opsMg gzopsMg] in HS.
    replace (g_size g0 =? 0) with false in H, HS by (symmetry; apply Z.eqb_neq; lia).
    cbv iota in H, HS. apply tdoW_bind_ret_l in H. apply SALL_bind_ret_l in HS. cbv beta iota in H, HS.
    replace (0 =? -1) with false in H, HS by reflexivity. cbv iota in H, HS.
    replace (0 =? -1) with false by reflexivity. cbv iota.
    apply tdoW_O_eq. eapply tdoW_conseq; [intros s' Hs'; exact Hs' | exact (tdoW_sall _ _ _ _ _ _ H HS) |].
    intros a s' (Hk2 & E1 & E2 & Efd & Esz & Edir & Epath & Eself). split; [exact Hk2|].
    pose proof E2 as (d2 & ops2 & u2 & codes2 & outs2 & Ez2 & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
    destruct Hsh2 as ((Hsz2 & _) & _ & _ & _ & _ & Hfd2 & _).
    split; [exact Hfd2|]. split; [rewrite Efd; exact Efd0|]. right. split; [lia|].
    split; [rewrite Edir; exact Ed0|]. exists d2. exact Ez2.
  - (* gz_init failed: no buffers, the handle's fd *)
    replace (-1 =? -1) with true by reflexivity. cbv iota.
    apply tdoW_ret'; [reflexivity|]. intros s' ->.
    destruct Hk0 as (K1 & K2 & K3 & _).
    unfold PT. cbn [fst]. split; [rewrite K3; exact Hfd|]. split; [exact K3|]. left. rewrite K1. exact Hsz.
Qed.

(** S3's TD_gzclose_w (with the level / strategy range of                          ), at [tdoW]. *)
Theorem tdW_gzclose_w : forall (g : G) (s0 : GSt) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP pOUT lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  tdoW (hb g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
       (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).
Proof.
  intros g s0 lv st fed Hlv Hst HB [(-> & Hfr & Elv & Est) | [(Gj & Hws) | (Hfa & He & Elv & Est)]] Hf.
  - subst lv st. pose proof Hfr as (_ & _ & (Hm1 & _ & _ & _ & Hm5) & _).
    apply (td_gzclose_w_of_comp vsnprintf gfuel g s0 Hm1 Hm5).
    exact (td_comp_fin_fresh g s0 (wfresh_any_of pOUT g s0 Hfr) Hlv Hst).
  - pose proof Hws as (_ & (Hm1 & _ & _ & _ & Hm5) & _ & _).
    apply (td_gzclose_w_of_comp vsnprintf gfuel g s0 Hm1 Hm5).
    exact (td_comp_fin_ws Gj lv st g s0 fed Hlv Hst Hws Hf HB).
  - subst lv st. pose proof Hfa as (_ & _ & Hm1 & _ & _ & Hm5 & _).
    apply (td_gzclose_w_of_comp vsnprintf gfuel g s0 Hm1 Hm5).
    exact (td_comp_fin_fresh g s0 Hfa Hlv Hst).
Qed.

End CloseTop.
