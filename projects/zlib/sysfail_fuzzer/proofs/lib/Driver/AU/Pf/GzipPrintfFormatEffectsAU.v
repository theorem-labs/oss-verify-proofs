(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA DslZlibS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzOpenSAU GzCallAU GzCallInstSAU GzRepsCAU
  ArmStmtSAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadFrameAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadCallsAU GzipPrintfMiddleSetupAU GzipPrintfMiddleEnvironmentAU GzipPrintfMiddleNativeAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation stype := ModelA.PStateA.
Local Notation parg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.
Local Notation map d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation window d bs p g := (GzStateBlkA.gzfpA (map d bs) p g).
Local Notation wz := (Z_to_bv 64).
Local Notation writer := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Effects.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Local Notation pin m tp := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp).
Local Notation mem := (word->option byte).
Variables (resv:list (Z*Z)) (FOK:list Z->list parg->list Z->Z->Prop).
Variables (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2:word) (fc:bv 32) (m:mem)
  (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (R:footprint) (st:stype) (d:DS)
  (LB bs:list (AsanCtrl.aptr*Z*Z)) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (p:Z) (g:gzst)
  (lo B A VA:Z) (fmt:list Z) (slots:list word) (args:list parg) (ps:list (list Z)) (r:Z) (canary:word).
Variables (T:Z) (mx:mem) (sx:stype) (dx:DS) (bx:list (AsanCtrl.aptr*Z*Z)) (gx:gzst) (fx:bv 32) (Rx:footprint).
Local Notation saved rule := (E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
  fmt slots args r).
Hypothesis input:E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary.
Hypothesis state:saved (fun g=>gz_size g<>0) T mx sx dx bx gx fx Rx.


Local Notation n := (gz_size gx).
Local Notation top := (bv_unsigned sp).
Local Notation high := (top-128).
Local Notation low := (high-ICVSN_DEPTH).
Local Notation done mf fy := (GzipPrintfMiddleNativeAU.formatted sp p ps r mx dx bx gx mf fy).

Theorem restore mf fy gy :
  pin m tp -> 0<=T -> done mf fy ->
  writer mf dx bx p gy -> gz_size gy<>0 -> gz_self gy=gz_self gx -> gz_blks gy=gz_blks gx ->
  gz_pos gy+gz_skip gy+gz_have gy+r<=GzBoundS.GZ_OFF_MAX ->
  saved (fun g=>gz_size g<>0) T mf sx dx bx gy fy Rx.
Proof.
  intros pinned ticks format output sized self owned position.
  destruct format as (b & data & k & q & prefix & mp & buf & mapped & cap & normalized & live & q0 & av0 & upto & sz & len &
    prefix_len & setup & mono0 & inv0 & next & edits & mono1 & inv1 & rounded & local & rendered).
  cbv zeta in *.
  set (dst:=LibBlkMapA.ab3_addr k+q+gz_avail_in gx) in *.
  pose proof state as (_ & stk0 & wh & _ & _ & _ & _ & _ & _ & [(allocated & _ & _ & _ & btop & sys & _ & _ & floor & _) _] & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (lo<=top-E.depth) in room. change (ATOP+4096<=lo) in floor.
  assert (cost : 128+ICVSN_DEPTH+64<=E.depth) by (apply Z.leb_le;reflexivity).
  assert (stack_room : lo<=low<=high) by (unfold ICVSN_DEPTH in *;lia).
  assert (spval : bv_unsigned (wz high)=high) by (apply unsigned_lit;pose proof (@ATOP_lo rc);pose proof (bv_unsigned_in_range _ sp) as bound;change (0<=top<2^64) in bound;lia).
  destruct (GzipPrintfMiddleEnvironmentAU.handle_windows AI _ _ Rx L _ LB bx FK mx dx p gx b data k dst n low high wh allocated buf mapped
    ltac:(lia) ltac:(unfold dst;lia) ltac:(unfold dst;lia)) as (p0 & ptop & _ & dtop & writes_ok & _ & dest_fp).
  set (W := [(low,high);(p+136,p+144);(dst,dst+n)]).
  assert (writeable : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB bx FK) low high (window dx bx p gx) W).
  { unfold W. constructor; [left; cbn [fst snd];lia|].
    inversion writes_ok as [|field tail ok1 ok2]; subst. constructor; [exact ok1|].
    constructor; [right;split|constructor].
    - exists k. split; [exact (GzipPrintfMiddleEnvironmentAU.listed LB bx FK dx b k mapped)|]. cbn [fst snd]. unfold dst;lia.
    - exact dest_fp. }
  assert (changes : munch W mx mf).
  { eapply munch_trans; [eapply munch_weaken; [|exact setup]|eapply munch_weaken;[|exact edits]];
    intros a untouched; unfold W,GzipPrintfMiddleSetupAU.writes in *; cbn [outside fst snd] in *; intuition lia. }
  assert (writable := wmono_trans _ _ _ _ mono0 mono1).
  destruct (stk_split psegsAUS mx lo low high stk0 stack_room) as [earlier _].
  assert (stack1 : stk psegsAUS mf lo high).
  { eapply stk_merge;[|exact local|exact stack_room]. eapply stk_transport_disjoint;[exact earlier|exact changes|exact writable|].
    unfold W;cbn [disjoint_from];lia. }
  destruct (GzipPrintfHeadCallsAU.enter input state ICVSN_DEPTH 0 (wz 0) pinned ltac:(apply Z.ltb_lt;reflexivity)
    ltac:(lia) ticks eq_refl) as [_ cpre].
  assert (call := GzDpostSeqAU.gz_call_post_wrA psegsAUS AddrAUS.img_lo AddrAUS.img_hi heap (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv)
    (C.gzc_aheap_wrA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_wr_lawA AI) (C.gzc_rauxv_wrA AI)
    (C.gzc_sched_wrA AI) (C.gzc_rt_wrA AI) (C.gzc_glob_wrA AI) (C.gzc_stksh_wrA AI)
    C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI)
    ICVSN_DEPTH 0 L Rx mx mf sx dx LB bx FK (wz 0) (wz high) tp fx lo B low (window dx bx p gx) W cpre
    ltac:(rewrite spval;exact stack_room) changes writable ltac:(rewrite spval;exact writeable) inv1 ltac:(rewrite spval;exact stack1)).
  eapply (GzipPrintfHeadCallsAU.restored input state (fun g=>gz_size g<>0) ICVSN_DEPTH 0 T).
  all: first [exact output|exact sized|exact self|exact position|exact ticks|reflexivity|lia|unfold ICVSN_DEPTH;lia|idtac].
  - destruct call as [ed [_ ids]]. exact (conj ed (conj rounded ids)).
  - intros x e lookup; left;exact lookup.
  - intros x e entry old_look new_look key. eapply LibBlkMapA.bmapA_In;exact key.
  - intros x e _ h;exact h.
  - intros b' member. left. now rewrite <-owned.
Qed.
End Effects.
Arguments restore {rc resv FOK ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state {mf fy gy}.
