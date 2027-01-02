(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzRdOpsM GzErrorS StrError ZHooksS GzipBufferedUngetc GzipUngetcTail GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzCallInstSAU GzStateAU GzRdOpsKSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation heap := (C.gzc_AHEAPA AI).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Call.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (depth : Z).
  #[local] Abbreviation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi heap
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l => AMalloc_iface.aresv_ok l resv) depth).
  #[local] Abbreviation post := (@GzCallAU.gz_call_postA rc psegsAUS heap (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).
  Lemma call_post L R m m' st d lb lib fk ra sp tp fc lo B ticks X W :
    pre ticks L R m st d lb lib fk ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAUS m m' ->
    GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA lb lib fk) lo (bv_unsigned sp) W ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall x, fst iv <= x < snd iv -> X x)) W ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    post sp tp L R lb lib fk X lo m st d m' lib fc B R.
  Proof.
    intros [(allocated & lbl & ids & aux & ceiling & sys & errno & sched & floor & _ & rt & glob &
      shzero & shwrite & _ & _) (thread & _ & _ & csr & sp_max & _ & _ & _ & _ & _ & acount & _ & _ & _)]
      update write wr coverage inv stack.
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (sc & _ & room).
    assert (sp47 : bv_unsigned sp <= 2^47) by lia.
    assert (above : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in floor; lia).
    destruct (C.gzc_stksh_wrA AI L R _ _ m m' lo (bv_unsigned sp) W depth shzero shwrite allocated
       floor sp47 room update write wr) as (zero & writable).
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [|exact (conj csr (conj ids acount))].
    split; [apply AFpZone.fpk_refl|]. split; [exact inv|]. split; [exact stack|].
    split; [eapply C.gzc_rauxv_wrA; eassumption|]. split; [eapply C.gzc_aheap_wrA; eassumption|]. split; [exact lbl|].
    split.
    { eapply C.gzc_apres_wrA; [exact above| |exact update|exact write|].
      - intros b member. exact (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ b allocated member))).
      - eapply Forall_impl; [|exact coverage]. intros iv [stack_iv|inside]; [now left|right; intros x hx; left; exact (inside x hx)]. }
    split; [eapply C.gzc_sys_wrA; eassumption|].
    split; [eapply C.gzc_errno_wrA; first [eassumption|eapply C.gzc_errno_cell_lawA; exact errno]|].
    split; [eapply C.gzc_sched_wrA; eassumption|]. split; [intros k member; now left|].
    split; [eapply C.gzc_rt_wrA; eassumption|]. split; [eapply C.gzc_glob_wrA; eassumption|]. exact (conj zero writable).
  Qed.
End Call.
