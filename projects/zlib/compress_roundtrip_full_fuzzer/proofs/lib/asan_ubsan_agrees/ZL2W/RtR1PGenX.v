(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtR1PGenX —          (team-lead    , N-11-25): ZL2W/RtPlainR1PB's PIO walk ([PIO_recv], [tok_prog_free])
      and ZL2W/RtR1PGenB's whole-program corollary at the safety [RtSafeX.r1p_pr] along [nstep_ok]. NEW;
      RtPlainR1PB and RtR1PGenB are unchanged.

    RtPlainR1PB.PIO_recv reads its node safety only at NRead (a device has no read answer) and NFstat
    (fstat_safe); [r1p_pr] is exactly that, and nothing at the memory requests (lps's nsafe is False at NMadvise,
    which the ASan free issues, so the whole [nsafe_rt] safety of the ASan program is false). tok_prog_free follows
    granted steps ([nstep_ok]) only. The proofs are RtPlainR1PB's, with the safety read at those two nodes.
             (G17, N-11-25): and at NOpenR (r1p_pr gained it:     / Da4's guard on the open). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg asan_ubsan_agrees.ZL2.RtMSpec asan_ubsan_agrees.ZL2.RtPairSim asan_ubsan_agrees.ZL2.RtPairA asan_ubsan_agrees.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_ubsan_agrees.ZL2W.RtExit02 asan_agrees.ZL2W.RtR1PG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtSafeX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtR1PGenB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** at every PIO node but a memory request, [r1p_pr]-safe: a granted answer, or the exit (RtPlainR1PB.PIO_recv) *)
Lemma PIO_recvX : forall n mo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.PIO n ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.INVF mo -> r1p_pr n mo -> ~ mem_node n ->
  (exists rsp mo' evs, nstep_ok n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo').
Proof.
  intros n mo HP HI HS Hm.
  destruct n; cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.PIO] in HP; try contradiction;
    try (exfalso; apply Hm; exact I).
  - (* NWritev *) left. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.r1p_writev_any fd bufs mo)
      as (rsp & evs & H). exists rsp, mo, evs. exact H.
  - (* NOpen *) left. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_nopen_err path mo HS) as (e & _ & H).
    exists (efferr e), mo, []. exact H.
  - (* NRead *) left. unfold FDOK in HP. pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.four096_lt64 as L64.
    assert (Hk : bv_unsigned (Z_to_bv 64 fd) = fd) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit; lia).
    cbn [r1p_pr nsafe_rt nsafe] in HS.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|] eqn:El.
    + destruct (HI _ _ El) as [Hlt|Hent]; [rewrite Hk in Hlt; lia|].
      try rewrite El in HS.
      destruct ent; cbv beta iota in Hent, HS; try contradiction.
      * (* FdFile *)
        match type of El with _ = Some (FdFile _ ?o) => destruct (rw_pos_einvalb o count) eqn:Ev end.
        -- exists (efferr EINVAL), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
           rewrite Ev. split; [reflexivity|]. split; reflexivity.
        -- do 2 eexists. exists []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
           rewrite Ev. split; [reflexivity|]. split; reflexivity.
      * (* FdDir *) exists (efferr EISDIR), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El.
        cbv beta iota. split; [reflexivity|]. split; reflexivity.
    + exists (efferr EBADF), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
      split; [reflexivity|]. split; reflexivity.
  - (* NClose *) left. unfold FDOK in HP. pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.four096_lt as L32.
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|] eqn:El.
    + exists (eff0 (Z_to_bv 64 0)), (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo), [].
      split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
      split; [reflexivity|]. split; [lia|]. split; reflexivity.
    + exists (efferr EBADF), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. rewrite El. cbv beta iota.
      split; [reflexivity|]. split; [lia|]. split; reflexivity.
  - (* NIoctl *) left. exists (efferr ENOTTY), mo, []. split; [| exact I]. cbn [nstep_rt nstep].
    split; [reflexivity|]. split; reflexivity.
  - (* NSetTid *) left. destruct (m_tid mo) as [t0|] eqn:Et.
    + exists (eff0 t0), mo, []. split; [| exact I]. cbn [nstep_rt nstep]. split; [reflexivity|].
      exists t0. split; [reflexivity|]. rewrite Et. split; reflexivity.
    + exists (eff0 (Z_to_bv 64 1)), (with_tid (Z_to_bv 64 1) mo), []. split; [| exact I]. cbn [nstep_rt nstep].
      split; [reflexivity|]. exists (Z_to_bv 64 1). split; [reflexivity|]. rewrite Et.
      split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_tid_one| reflexivity].
  - (* NExit *) right. exists (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)), (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mo).
    cbn [nexit]. split; reflexivity.
  - (* NFstat *) left. cbn [r1p_pr nsafe_rt nsafe] in HS.
    exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.r1p_fstat_any fd statbuf mo HS).
  - (* NGetcwd: the injected -ENOMEM *) left. exists (efferr ENOMEM), mo, []. split; [| exact I]. cbn [nstep_rt nstep].
    split; [reflexivity|]. split; [reflexivity|]. left. reflexivity.
  - (* NOpenR:          (G17), the safety r1p_pr now reads there (   's guard on the open) *)
    left. cbn [r1p_pr nsafe_rt] in HS.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNilB.pn_nopenr_err path mo HS) as (e & _ & H).
    exists (efferr e), mo, []. exact H.
Qed.

(** a PIO tree that is [r1p_pr]-safe along its granted steps from an INVF model is prog_free there *)
Lemma tok_prog_freeX : forall {A} (t : itree node (exc A)) (Q : A -> Prop) mo,
  tok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.PIO Q t ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.INVF mo -> tsafe nstep_ok r1p_pr t mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node t mo.
Proof.
  intros A t. induction t as [r|n k IH|k IH]; intros Q mo H HI HS;
    cbn [tok tsafe OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free] in *.
  - exact I.
  - destruct H as [Hn Hk]. destruct HS as [Hs Hks]. split.
    + intros Hm. exact (PIO_recvX n mo Hn HI Hs Hm).
    + intros rsp mo' evs Hst.
      exact (IH rsp Q mo' (Hk rsp) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.INVF_keep n mo rsp mo' evs Hn HI Hst)
               (Hks rsp mo' evs Hst)).
  - intros bs. exact (IH bs Q mo (H bs) HI (HS bs)).
Qed.

(** the whole program at any allocator of memory requests (RtR1PGenB.gm_rt_whole_prog_free at [r1p_pr]) *)
Corollary gm_rt_whole_prog_freeX {CE__ : Ceiling} : forall (al : rt_alloc),
  (forall n, mtree (al_dm al n)) -> (forall p, mtree (al_df al p)) ->
  (forall n, mtree (al_gm al n)) -> (forall p, mtree (al_gf al p)) ->
  forall cu u2win stage fuel argv (s : Prog.PState) mo, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainR1PB.INVF mo ->
  tsafe nstep_ok r1p_pr (rt_whole_g al cu u2win stage fuel argv s) mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.prog_free nstep_ok nexit mem_node (rt_whole_g al cu u2win stage fuel argv s) mo.
Proof.
  intros al Hdm Hdf Hgm Hgf cu u2win stage fuel argv s mo HI HS.
  exact (tok_prog_freeX _ _ mo
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtR1PGenB.gm_rt_whole_g al Hdm Hdf Hgm Hgf cu u2win stage fuel argv s)
           HI HS).
Qed.
