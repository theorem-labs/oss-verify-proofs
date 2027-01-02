(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzCallInstSA GzOpenSA
  GzDpostSeqA GzDpostMonoA GzStackDepthsSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadFileFrameA
  GzipGetcBufferedFrameA PublicWriteFrameA GzRdOpsNrPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation X d lib p g n := (fun a=>gzfpA (lm d lib) p g a \/ GzReadP.in_buf io n a).
Local Notation changed d lib p g := (GzOpenSA.gz_error_xA (lm d lib) p g).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation flagged := GzipReadFileErrorModel.flagged.

Lemma flagged_window map p g err a : gzfpA map p (flagged g err) a <-> gzfpA map p g a.
Proof. unfold flagged;destruct (err =? SysState.EAGAIN);reflexivity. Qed.

Section Post.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Theorem restore_at resv frame D T L R m st d lb lib fk ra sp tp fc lo B p g n sx dx mx libx fcx Rx h final :
  let top:=bv_unsigned sp in let child:=wz (top - frame) in
  0<frame -> frame mod 16=0 -> depth<=D-frame -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post depth child tp L R lb lib fk (changed d lib p g) lo m sx dx mx libx fcx B Rx ->
  handle mx dx libx p h -> munch [(p+16,p+24)] mx final -> wmono psegsAS mx final ->
  mem_inv psegsAS final -> stk psegsAS final lo top ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m sx dx final libx fcx B Rx.
Proof.
  intros top child nonnegative aligned enough before old report hand writes mono valid stack.
  pose proof before as [(hp & _ & _ & _ & upper & sys & _ & _ & page & _ & _ & _ & sh0 & shw & _)
    (thread & align & _ & _ & cap & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & lower).
  fold top in align,upper,lower. change (ATOP+4096<=lo) in page.
  pose proof GzRdOpsNrPfA.atop_geoA as (high & _).
  assert (qword:bv_unsigned child=top-frame) by (unfold child;apply wa_unsigned;unfold HIGHMEM_LO,depth in *;lia).
  assert (off:forall a,0<=a<2^47 -> ~changed d lib p g (shadow_of a)).
  { intros a band hit.
    destruct (PublicWriteFrameA.w0_errx_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g lib m (shadow_of a)
      (proj1 (proj1 old)) (proj2 old) hit) as (k & member & inside).
    assert (listed:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;now right).
    exact (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a hp listed band inside). }
  assert (full:post (D-frame) child tp L R lb lib fk (changed d lib p g) lo m sx dx mx libx fcx B Rx).
  { eapply GzDpostSeqA.gz_call_post_depthA with (aclientS:=C.gzc_aclientA AI)(RATPA:=C.gzc_RATPA)(Dk':=depth);
      [apply C.gzc_apres_clientA|apply C.gzc_aclient_stkshA|apply C.gzc_xsys_off_stkshA|
       unfold depth;lia|exact enough|rewrite qword;unfold depth;Z.div_mod_to_equations;lia|rewrite qword;lia|
       rewrite qword;lia|exact thread| |exact report|].
    - intros gap;rewrite qword. eapply (GzDpostSeqA.shok_sub psegsAS m (top-D) D);[exact (conj sh0 shw)| | | |];
        unfold HIGHMEM_LO,depth in *;lia.
    - intros a band;apply off;rewrite qword in band;unfold HIGHMEM_LO,depth in *;lia. }
  destruct (GzipGetcBufferedFrameA.block mx dx libx p h hand) as (k & member & address & extent).
  assert (listed:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb libx fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  assert (ok:GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA lb libx fk) (bv_unsigned child) top
    (X d lib p g n) [(p+16,p+24)]).
  { constructor;[|constructor]. right;split.
    - exists k;split;[exact listed|cbn [fst snd];lia].
    - intros a band;left;left;cbn [fst snd] in band;lia. }
  eapply (@GzDpostSeqA.gz_call_post_seq_wfA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)
    (C.gzc_aclientA AI) (C.gzc_aheap_wrA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_wr_lawA AI)
    (C.gzc_rauxv_wrA AI) (C.gzc_sched_wrA AI) (C.gzc_rt_wrA AI) (C.gzc_glob_wrA AI) (C.gzc_stksh_wrA AI)
    C.gzc_sys_pre_lawA (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI) (C.gzc_apres_shiftA AI)
    (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA
    D (D-frame) T L R m st d lb lib fk ra sp child tp fc fcx lo B m mx final (changed d lib p g) (X d lib p g n)
    sx dx libx Rx [] [(p+16,p+24)] before).
  - rewrite qword;fold top;lia.
  - rewrite qword;fold top;lia.
  - unfold depth in enough;lia.
  - rewrite qword;Z.div_mod_to_equations;lia.
  - apply munch_refl.
  - apply wmono_refl.
  - constructor.
  - exact full.
  - exact writes.
  - exact mono.
  - exact ok.
  - exact valid.
  - rewrite qword;apply (proj2 (stk_split psegsAS final lo (top-frame) top stack ltac:(unfold depth in enough;lia))).
  - intros a hit;left;left;eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 old))|exact hit].
  - intros a band;apply off;rewrite qword in band;fold top in band;unfold HIGHMEM_LO,depth in *;lia.
Qed.

Theorem restore resv D T L R m st d lb lib fk ra sp tp fc lo B p g n sx dx mx libx fcx Rx h final :
  let top:=bv_unsigned sp in let child:=wz (top + -272) in
  depth<=D-272 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post depth child tp L R lb lib fk (changed d lib p g) lo m sx dx mx libx fcx B Rx ->
  handle mx dx libx p h -> munch [(p+16,p+24)] mx final -> wmono psegsAS mx final ->
  mem_inv psegsAS final -> stk psegsAS final lo top ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m sx dx final libx fcx B Rx.
Proof.
  intros top child. replace child with (wz (top-272)) by (unfold child;f_equal;ring).
  apply (restore_at resv 272);[lia|reflexivity].
Qed.

Lemma compose D L R m st d lb lib fk sp tp fc lo B p g n sy err failed sx dx final libx fcx Rx :
  post D sp tp L R lb lib fk (X d lib p g n) lo m st (state d sy err) failed lib fc B R ->
  post D sp tp L R lb lib fk (X (state d sy err) lib p (flagged g err) n) lo failed sx dx final libx fcx B Rx ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m sx dx final libx fcx B Rx.
Proof.
  intros first second. eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
  - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|
      exact first|exact second].
  - intros a [prior|[handle_cell|output]];[exact prior|left|now right].
    apply (proj1 (flagged_window (lm d lib) p g err a));exact handle_cell.
Qed.
End Post.
