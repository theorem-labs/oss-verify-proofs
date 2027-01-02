(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzCallInstSA GzCallA GzWriteSA GzRepsCA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileFrameA GzipReadBufferPostA GzipGetcBufferedFrameA GlobalShadowA GzCloseRInstA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := TrampSysStmt.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tab := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (P.SYS_END AddrAS.d_fabsent).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).
Section Post.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
#[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Definition owned map lib p g iv :=
  (exists k,In k lib /\ LibBlkMapA.ab3_addr k<=fst iv /\ snd iv<=LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k) /\
  forall a,fst iv<=a<snd iv -> gzfpA map p g a.

Theorem restore_blocks D T L R m final st d lb lib fk ra sp tp fc lo B n p g k writes sy err :
  let top:=bv_unsigned sp in
  0<k<=D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m tp -> handle m d lib p g ->
  Forall (owned (bmapA (DState.d_blocks d) lib) lib p g) writes ->
  munch ((io,io+n)::(top-k,top)::(tab,fin)::P.errno_ivl tp::writes) m final ->
  wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo top ->
  C.gzc_sys_cellsA final sy -> rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st (GzipReadFileFrameA.state d sy err) final lib fc B R.
Proof.
  intros top depth width entry locale hand fields changed wm valid stack sys errno.
  pose proof entry as [(_ & _ & _ & _ & _ & sc & _ & _ & _ & mi & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (_ & _ & room);fold top in room.
  destruct (GzipReadBufferPostA.split_writes _ _ _ _ changed wm) as (copied & rest & mono & mono').
  set (mp:=GzipReadBufferPostA.copied n m final) in *.
  assert (valid':mem_inv psegsAS mp) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  destruct (GzipReadFileFrameA.buffer resv D T L R m mp st d lb lib fk ra sp tp fc lo B n ltac:(lia) ltac:(lia)
      entry locale copied mono valid') as [pre' _].
  assert (after:post D sp tp L R lb lib fk (X d lib p g n) lo mp st (GzipReadFileFrameA.state d sy err) final lib fc B R).
  { eapply (GzCloseRInstA.gzc_sys_postA AI ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv))
      with (ra:=ra)(T:=T)(s':=sy)(e':=err).
    all: first [exact pre'|exact rest|exact mono'|assumption|reflexivity|exact GlobalShadowA.gs_frame_AI_SA
      |solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]
      |solve [rewrite AInstanceFSA.AI_SA_aci;split;apply AciRowsSA.covb_ok;vm_compute;reflexivity]|idtac].
    constructor;[left;cbn [fst snd];fold top;lia|].
    constructor;[right;right;left;split;[apply Z.ltb_lt;reflexivity|auto]|].
    constructor;[right;right;right;split;reflexivity|].
    eapply Forall_impl;[|exact fields]. intros [a b] ((block & member & start & finish) & covered).
    right;left;split.
    - exists block. split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact (conj start finish)].
    - intros x hit;left;now apply covered. }
  destruct after as [(pk & mi' & stk' & aux & heap & map & same & tail) ext].
  split;[|exact ext]. do 6 (split;[assumption|]). split;[|exact tail].
  intros a range client outside. destruct (same a range client outside) as [unchanged _].
  assert (out:~(io<=a<io+n)) by (intros used;apply outside;left;right;exact used).
  split;[rewrite unchanged;apply stage_siteSA_io_proof.splitmA_out;rewrite wa_unsigned by lia;exact out|apply wm].
Qed.
Theorem restore D T L R m final st d lb lib fk ra sp tp fc lo B n p g k writes sy err :
  let top:=bv_unsigned sp in
  0<k<=D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  GzCallA.gz_locale_pinA psegsAS AciLocaleSA.LOCP_SA m tp -> handle m d lib p g ->
  Forall (fun iv:Z*Z => p<=fst iv /\ snd iv<=p+248) writes ->
  munch ((io,io+n)::(top-k,top)::(tab,fin)::P.errno_ivl tp::writes) m final ->
  wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo top ->
  C.gzc_sys_cellsA final sy -> rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz err)] ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st (GzipReadFileFrameA.state d sy err) final lib fc B R.
Proof.
  intros top depth width entry locale hand fields changed wm valid stack sys errno.
  eapply restore_blocks;first [exact entry|exact locale|exact hand|eassumption|idtac].
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (block & member & address & size).
  eapply Forall_impl;[|exact fields]. intros [a b] [start finish];unfold owned;cbn [fst snd] in *.
  split;[exists block;split;[exact member|lia]|intros x hit;left;lia].
Qed.
End Post.
