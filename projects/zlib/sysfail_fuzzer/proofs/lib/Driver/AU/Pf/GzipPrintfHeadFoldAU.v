(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts ZHooksS GzStateBlkA LibBlkMapA DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzOpenSAU GzCallAU GzCallInstSAU GzRepsCAU
  ArmStmtSAU GzEntryKitAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsGuardAU GzVprintfKitAU GzVprintfStepAU GzipPrintfHeadStepAU GzipPrintfHeadFrameAU GzipPrintfPinAU GzipRuntimePinAU
  GzipPrintfHeadHistoryAU GzipPrintfAdvanceAU GzipPrintfHeadCallsAU GzipPrintfHeadFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Module S := GzVprintfStepAU.
Module HR := GzRunFacts.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation stype := ModelA.PStateA.
Local Notation parg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.
Local Notation map d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation window d bs p g := (GzStateBlkA.gzfpA (map d bs) p g).
Local Notation wz := (Z_to_bv 64).
Local Notation writer := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Points.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L => AMalloc_iface.aresv_ok L resv).
Local Notation call_pre resv := (GzOpenSAU.cpreA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA
  C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (reserve resv)).
Local Notation call_post := (GzOpenSAU.cpostA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
  C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation pin m tp := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp).
Local Notation mem := (word->option byte).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Variables (resv:list (Z*Z)) (FOK:list Z->list parg->list Z->Z->Prop) (rule:gzst->Prop).
Variables (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2:word) (fc:bv 32) (m:mem)
  (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (R:footprint) (st:stype) (d:DS)
  (LB bs:list (AsanCtrl.aptr*Z*Z)) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (p:Z) (g:gzst)
  (lo B A VA:Z) (fmt:list Z) (slots:list word) (args:list parg) (ps:list (list Z)) (r:Z) (canary:word).
Variables (T:Z) (mx:mem) (sx:stype) (dx:DS) (bx:list (AsanCtrl.aptr*Z*Z)) (gx:gzst) (fx:bv 32) (Rx:footprint).
Local Notation saved rule := (E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
  fmt slots args r).
Hypothesis input:E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary.
Hypothesis state:saved rule T mx sx dx bx gx fx Rx.

Lemma restored (after:gzst->Prop) D cost T' mk my sy dy bys gy fy Ry :
  0<D -> 128+D<=E.depth -> D mod 8=0 -> 0<=T' -> cost+T'<=T ->
  call_post D (wz (bv_unsigned sp-128)) tp L Rx LB bx FK (window dx bx p gx) lo mx sy dy mk bys fy B Ry ->
  GzCallAU.gz_bkeepA dx dy bx (window dx bx p gx) -> GzCallAU.gz_lkeepA dx dy bx bys -> S.gzv_oldkeepA dx dy ->
  DState.d_sched32 dy=DState.d_sched32 dx -> DState.d_cfg dy=DState.d_cfg dx ->
  DState.d_alloc_n dx<=DState.d_alloc_n dy<=DState.d_alloc_n dx+cost ->
  munch [(p+136,p+144)] mk my -> wmono psegsAUS mk my -> mem_inv psegsAUS my ->
  writer my dy bys p gy -> after gy -> gz_self gy=gz_self gx ->
  (forall b, In b (gz_blks gy) -> In b (gz_blks gx) \/ DState.d_alloc_n dx<=Z.of_N b) ->
  gz_pos gy+gz_skip gy+gz_have gy+r<=GzBoundS.GZ_OFF_MAX -> saved after T' my sy dy bys gy fy Ry.
Proof.
  intros positive depth align T0 tick returned kept listed old sched cfg count edit mono inv wh valid self fresh pos.
  assert (effects : (forall a,window dy bys p gy a -> window d bs p g a \/ window dx bx p gx a \/
      ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA LB bs FK) (bv_unsigned sp) a) /\
      (forall a,GzipPrintfHeadStepAU.gzv_args_regA slots args a -> ~window dy bys p gy a))
    by (eapply GzipPrintfHeadHistoryAU.carry; eassumption).
  destruct effects as [owned args_out].
  pose proof (GzipPrintfHeadCallsAU.data input state) as (_ & top & _ & floor & _).
  assert (window_ok:GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB bys FK) (bv_unsigned sp-128) (bv_unsigned sp)
    (fun a=>window dx bx p gx a /\ window dy bys p gy a) [(p+136,p+144)]).
  { pose proof wh as (_ & rep & _). pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      (blk & mapped & addr & capacity) & _).
    constructor;[|constructor]. right;split.
    - exists blk. split;[apply GzipPrintfHeadHistoryAU.block_member;eapply LibBlkMapA.bmapA_In;exact mapped|].
      change (LibBlkMapA.ab3_addr blk <= p+136 /\ p+144 <= LibBlkMapA.ab3_addr blk+LibBlkMapA.ab3_size blk). lia.
    - intros z bound. cbn [fst snd] in bound. split;left;lia. }
  assert (outside_stack:forall z,lo<=z<2^47 -> outside [(p+136,p+144)] z) by (intros z bound;cbn [outside fst snd];split;[lia|exact I]).
  eapply (GzipPrintfAdvanceAU.advance resv FOK rule after ra sp (wz 0) tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx
    [] [(p+136,p+144)] mx mk my D cost T' (window dx bx p gx) sy dy bys fy Ry gy).
  all: first [eassumption|intros z Hz;exact Hz|apply munch_refl|apply wmono_refl|solve [constructor]|solve [intros;exact I]].
Qed.

Lemma spills D my sy dy bys fy Ry w0 w8 w16 :
  call_post D (wz (bv_unsigned sp-128)) tp L Rx LB bx FK (window dx bx p gx) lo mx sy dy my bys fy B Ry ->
  rw_cells psegsAUS mx (bv_unsigned sp-128) [C8 w0;C8 w8;C8 w16] ->
  rw_cells psegsAUS my (bv_unsigned sp-128) [C8 w0;C8 w8;C8 w16].
Proof.
  intros returned slots_. destruct (GzipPrintfHeadCallsAU.data input state) as (positive & top & high & floor & room & ceiling & _).
  pose proof state as (_ & _ & (_ & rep & _ & _ & owns) & _ & _ & _ & _ & _ & _ & [(allocated & _) (thread & _)] & _).
  assert (spvalue:bv_unsigned (wz (bv_unsigned sp-128))=bv_unsigned sp-128) by
    (apply wa_unsigned;pose proof (@ATOP_lo rc);unfold HIGHMEM_LO in *;lia).
  eapply (GzipPrintfHeadFactsAU.gzv_tl_keep_frameA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
    C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI)
    (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI) D (wz (bv_unsigned sp-128)) tp L Rx LB bx FK (window dx bx p gx)
    lo mx sy dy my bys fy B Ry (bv_unsigned sp-128) _ returned);[lia|cbn [cells_size csize];lia| |exact slots_].
  intros z range. change (bv_unsigned sp-128<=z<bv_unsigned sp-128+24) in range. split.
  - intros [base | (b & blk & member & _ & lookup & bound)];[lia|].
    pose proof (C.gzc_aheap_below_lawA AI L Rx _ _ mx (GzCallAU.to_ablockS blk) allocated
      (GzipPrintfHeadHistoryAU.block_member LB bx FK blk (LibBlkMapA.bmapA_In _ _ _ _ lookup))) as (_ & _ & cap).
    change (LibBlkMapA.ab3_addr blk+LibBlkMapA.ab3_size blk<=ATOP) in cap. lia.
  - intros effect. rewrite thread in effect;pose proof (C.gzc_xsys_belowA z effect);lia.
Qed.
End Points.
Arguments restored {rc resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state.
Arguments spills {rc resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state.
