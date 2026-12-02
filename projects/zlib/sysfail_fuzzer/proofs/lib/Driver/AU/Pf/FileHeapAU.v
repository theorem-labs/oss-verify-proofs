(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Arr Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA StdioFilesA RTlsA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpPresSAU ASpKitSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PlanMemoryAU SAU_A28_probe SAU_A54_cl SystemOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SyscallPostAU InterceptedWritesAU Plan28CallEnvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileEffectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation dep := TrampSysStmt2SAU.FSET_DEPTH_A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation buf := AddrAUS.d_sc_file.
Local Ltac num := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PlanRangesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section HeapSource.
 Context {rc:runConstT}.
 Lemma heap_window F FB R (s:PStateA) LA LBL m pb A sz P n :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa (arm_ctxA F FB) LA LBL) m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) A sz) (LBa (arm_ctxA F FB) LA LBL) ->
    A<=P -> P+n<=A+sz -> 0<=n<=65536 ->
    TrampSysStmt2SAU.buf_asanA m R P n /\ TrampSysStmt.buf_apart AddrAUS.d_fabsent dep P n (wz (ac_s1 F)) (wz RATP_A).
 Proof.
    intros OK ESP HP IN LOW HI NN. destruct (Z.eq_dec n 0) as [->|POS];[split;left;reflexivity|].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ m pb A sz HP IN) as (_ & (AB & S0 & ATP & AL) & RF & SF & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ AB) as (IMG & A0 & _ & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in IMG.
    pose proof OK as (_ & LO & DEP & SP & LIM & _). pose proof (@ATOP_lo rc) as AT.
    assert (SPU:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;unfold SAU_DS_FRAME,ARM_STACK_A in *;lia).
    split.
    - right. split;[eapply PlanRangesAU.shz_blkU;[exact HP|exact IN|exact LOW|exact HI|lia]|]. split.
      + eapply PlanRangesAU.asan_win_blkU;[exact HP|exact IN|exact LOW|exact HI|lia].
      + split;[eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.win_shad_rng_blk AI _ _ _ _ _ pb A sz P n HP IN);lia|].
        eapply rng_sub';[exact RF|lia].
    - right. rewrite SPU. assert (fin<=AddrAUS.img_hi /\ SysStep.errno_addr (wz RATP_A)+4<=AddrAUS.img_hi) by (split;num).
      change dep with 4128. unfold SAU_DS_FRAME,ARM_STACK_A in *. split;[right;lia|split;[left;lia|right;lia]].
 Qed.
 Lemma arena_size m hd (ar:list(ptr*Z)) LA p A t :
   arena_chain psegsAUS m hd ar LA -> In (p,A,t) LA -> 16<=t<=16+65536.
 Proof.
   revert hd LA. induction ar as [|[b t0] ar IH];intros hd [|[[b' B] sz] LA] CH I;cbn in CH,I;try tauto.
   destruct CH as (E1 & E2 & E3 & HA & HT & next & _ & CH). destruct I as [EQ|I].
   - injection EQ as <- <- <-. lia.
   - exact (IH next LA CH I).
 Qed.
 Lemma bytes_in_handle F FB R (d:DS) s m c (pv:Z) (i:N) e :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c ->
   dinv d -> (i<16)%N -> e=nthN i (d_h d) h_empty -> (h_kind e=K_RAW \/ h_kind e=K_ZBUF) ->
   pv=nthN i (pws c) 0 ->
   exists o bs, h_p e=Some o /\ (o=ZO_raw bs \/ o=ZO_zbuf bs) /\ h_n e=zlength bs /\
    Forall (fun b=>0<=b<256) bs /\ zlength bs<=SysState.FILE_MAX /\
    (forall m',munch [(ac_s1 F+112,ac_s1 F+112+8)] m m' -> wmono psegsAUS m m' ->
     bytes_at psegsAUS m' pv (to_bytes bs) /\ TrampSysStmt2SAU.buf_asanA m' R pv (zlength bs) /\
     TrampSysStmt.buf_apart AddrAUS.d_fabsent dep pv (zlength bs) (wz (ac_s1 F)) (wz RATP_A)).
 Proof.
   intros OK ESP MC DI SL EN KIND PV.
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & V & REL & WF & CH & SCR & HP & LR & _).
   assert (EIN:In e (d_h d)) by (rewrite EN,KitFacts.nthN_nth;apply nth_In;rewrite (vw_h_len _ WF);lia).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_kindsA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full _ _ _ _ _ e LR EIN) as (_ & _ & _ & _ & RAW & ZBUF & _).
   assert (H:exists o bs,h_p e=Some o /\ (o=ZO_raw bs \/ o=ZO_zbuf bs)).
   { destruct KIND as [K|K];[destruct (proj1 RAW K) as (b & E);exists (ZO_raw b),b|destruct (proj1 ZBUF K) as (b & E);exists (ZO_zbuf b),b];intuition. }
   destruct H as (o & bs & HE & OB).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_bytesA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full _ _ _ _ _ i o bs LR SL ltac:(rewrite <-EN;exact HE) OB)
    as (HN & BAT & p & A & sz & IB & EA & BSZ).
   assert (BY:Forall (fun b=>0<=b<256) bs).
   { pose proof (proj1 (Forall_forall _ _) (di_bytes _ DI) e EIN) as K. apply K. destruct OB as [<-|<-];[left|right];assumption. }
   assert (IS:In (p,A,sz) LA) by (apply In_lib_arenaA;exact IB).
   pose proof (arena_size m _ _ _ _ _ _ CH IS) as SIZE.
   assert (IN:In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A sz) (LBa (arm_ctxA F FB) LA LBL)).
   { apply In_LBa_l with (b:=(p,A,sz));apply in_or_app;right;apply in_or_app;left;exact IS. }
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ m p A sz HP IN) as (_ & (_ & _ & ATP & _) & _).
   pose proof OK as (_ & LO & DEP & SP & LIM & _). pose proof (@ATOP_lo rc) as AT.
   assert (NON:0<=zlength bs) by (unfold zlength;lia).
   exists o,bs. split;[exact HE|]. split;[exact OB|]. split;[rewrite EN;exact HN|]. split;[exact BY|].
   split;[unfold SysState.FILE_MAX,zlength,Prelim.zlength in *;lia|]. intros mx MU WM.
   assert (HP':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa (arm_ctxA F FB) LA LBL) mx).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame;[exact HP|exact MU|exact WM|]. constructor;[|constructor]. left;left.
     cbn [fst snd]. unfold ARM_STACK_A,SAU_DS_FRAME in *;lia. }
   rewrite <-PV in BAT. split.
   - eapply bytes_at_transport;[exact BAT|exact MU|]. unfold to_bytes. rewrite length_map.
     cbn [disjoint_from]. unfold zlength,Prelim.zlength,ARM_STACK_A,SAU_DS_FRAME in *. intuition lia.
   - eapply (heap_window F FB R s LA LBL mx p A sz pv (zlength bs));[exact OK|exact ESP|exact HP'|exact IN| | |];unfold zlength,Prelim.zlength in *;lia.
 Qed.
End HeapSource.
