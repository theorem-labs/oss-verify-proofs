(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzVprintfSAU ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzPrintfFkAU GzipPrintfFrameAU GzipPrintfPrologueAU GzipPrintfOuterDepthAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_keepWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a RtCellsA FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU AFake_iface ABase.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation RA := (wz (AddrAUS.f_gzprintf+0x70)).
Local Notation depth := GzipPrintfOuterDepthAU.depth.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin m := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU m thread).
Section Start.
Context {rc : runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z * Z).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth GzVprintfSAU.GZVPRINTF_TICKS_A).
Theorem enter L R m st d lb lib fk lo bound (Q : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fr : bvmap 5 word) (fc : bv 32) :
  let top := bv_unsigned sp in let q := top-128 in let blocks := GzCallAU.gz_blocksA lb lib fk in
  pre L R m st d lb lib fk ra sp tp fc lo bound -> top mod 32 = 0 ->
  O.sm_free L blocks 0 -> AFake_iface.afake_rng L R -> pin m ->
  (forall mb before ms, munch [(q,top)] m mb -> wmono image m mb -> heap L R (ModelA.psa_m st) blocks mb ->
     stk image mb lo q -> mem_inv image mb -> pin mb -> StackA.stk_shz0 image mb q FrameA.SM_STK ->
     rw_cells image mb q [C8 (wz 0); CB 24 before; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra;
       C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
     O.smocc_post heap 0 L R (ModelA.psa_m st) blocks mb RA (wz q) gp tp (wz (top-48)) (wz q)
       a1 (wz ShadowA.SHB) a0 s5 s6 s7 s8 s9 s10 s11 fr fc ms -> evtF image R Q ms) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6) fr (wz AddrAUS.f_gzprintf) fc None m (seg_rom image)).
Proof.
  intros top q blocks [(allocated & _ & _ & _ & spbound & sys & _ & _ & floor & mi & full_rt & _ & sz & sw & fp & _)
    (thread_ok & _ & _ & _ & upper & _ & _ & _ & _ & _ & _ & below & _)] align free fake pinned next.
  change (ATOP+4096<=lo) in floor.
  fold blocks in allocated. fold top in sz,sw,below,spbound.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room). fold top in stack,room.
  destruct fp as (rf & _ & ri & _).
  pose proof (@ATOP_lo rc) as positive.
  assert (deep : 128+FrameA.SM_STK <= depth) by (apply Z.leb_le;vm_compute;reflexivity).
  change (128+4096<=depth) in deep.
  assert (rf128 : rng R q 128).
  { eapply rng_sub; [exact rf|unfold q;lia|unfold q;lia]. }
  assert (realsp : sp = wz top) by (symmetry;apply Z_to_bv_bv_unsigned).
  rewrite realsp at 1. eapply GzipPrintfPrologueAU.save; [exact mi|exact stack|lia|lia|exact rf128|].
  intros ma before pending changed1 wm1 mi1 stack1 data1.
  assert (write0 : GzCallAU.gz_wr_okA blocks lo top [(q,top)]).
  { constructor; [left;cbn;unfold q;lia|constructor]. }
  assert (keep_rt : C.gzc_rt_cellsA ma).
  { eapply (C.gzc_rt_wrA AI L R _ blocks m ma lo top [(q,top)]); first [eassumption|lia]. }
  assert (kit : RtCellsA.rt_cellsA ma) by exact keep_rt.
  eapply GzipPrintfPrologueAU.to_allocator with (lo:=lo) (before:=before) (pending:=pending); try solve [eassumption|lia|exact (proj1 kit)|
     exact (proj1 (proj2 kit))|exact (proj1 (proj2 (proj2 kit)))].
  intros mb changed2 wm2 mi2 stack2 data2.
  pose proof (munch_trans _ _ _ _ changed1 changed2) as changed.
  pose proof (wmono_trans image _ _ _ wm1 wm2) as mapped.
  assert (heap2 : heap L R (ModelA.psa_m st) blocks mb).
  { eapply (C.gzc_aheap_wrA AI L R _ blocks m mb lo top [(q,top)]); first [eassumption|lia]. }
  assert (rt2 : C.gzc_rt_cellsA mb).
  { eapply (C.gzc_rt_wrA AI L R _ blocks m mb lo top [(q,top)]); first [eassumption|lia]. }
  assert (pin2 : pin mb).
  { eapply (GzipPrintfFrameAU.preserve_pin L R _ blocks m mb lo top); [exact allocated|exact floor| |exact changed|exact mapped|exact pinned].
    constructor; [left;cbn;unfold q;lia|constructor]. }
  destruct (C.gzc_stksh_wrA AI L R _ blocks m mb lo top [(q,top)] depth sz sw allocated floor
     ltac:(lia) room changed mapped write0) as (sz2 & sw2).
  assert (slice : StackA.stk_shz0 image mb q FrameA.SM_STK).
  { exact (proj1 (GzDpostSeqAU.shok_sub image mb (top-depth) depth (q-FrameA.SM_STK) FrameA.SM_STK
      (conj sz2 sw2) ltac:(lia) ltac:(unfold q,FrameA.SM_STK;lia) ltac:(compute;reflexivity) ltac:(unfold q,FrameA.SM_STK;lia))). }
  assert (live : MemRel.mapped mb (q-FrameA.SM_STK) FrameA.SM_STK).
  { destruct (stk_split image mb lo (q-FrameA.SM_STK) q stack2 ltac:(unfold q;unfold FrameA.SM_STK in *;lia))
        as [_ short].
    replace FrameA.SM_STK with (q-(q-FrameA.SM_STK)) at 2 by lia.
    apply A_keepWA.stk_mappedK; [exact short|].
    assert (AddrAUS.img_hi <= ATOP) by (pose proof (@ATOP_range rc); unfold ATOP_MIN in *;lia).
    unfold q,FrameA.SM_STK. lia. }
  assert (allocator : O.stack_malloc_occ6a heap 0).
  { rewrite AInstanceFSAU.AI_SA_E. exact SmOcc6a.stack_malloc_occ6a_0. }
  assert (qbounds : 0<=q<2^64) by (unfold q;lia).
  eapply evtF_cut.
  - eapply (allocator L R (ModelA.psa_m st) blocks mb RA (wz q) gp tp _ _ t2 _ _ (wz 64) _ _ _ _ _ _ _ _ _ _ s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 fr fc 64 lo); rewrite ?unsigned_lit by exact qbounds;
      first [eassumption|exact (proj1 (proj2 rt2))|exact (proj1 rt2)|reflexivity|now left|
        solve [change (0<64<=64);lia]|unfold q,FrameA.SM_STK,GzCallAU.GZA_PAGE in *;lia].
  - intros ms post. exact (next mb before ms changed mapped heap2 stack2 mi2 pin2 slice data2 post).
Qed.
End Start.
