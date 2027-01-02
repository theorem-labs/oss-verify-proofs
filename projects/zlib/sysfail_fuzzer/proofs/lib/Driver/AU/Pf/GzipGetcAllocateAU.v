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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcEntryAU.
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
Local Notation RA := (wz (AddrAUS.f_gzgetc+0x64)).

Local Notation thread := (wz C.gzc_RATPA).

Section Start.
Context {rc : runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z * Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).
Theorem enter L R m st d lb lib fk lo bound (Q : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fr : bvmap 5 word) (fc : bv 32) :
  let top := bv_unsigned sp in let q := 32 * ((top-96)/32) in let blocks := GzCallAU.gz_blocksA lb lib fk in
  112+FrameA.SM_STK<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  O.sm_free L blocks 0 -> AFake_iface.afake_rng L R ->
  (forall mb j ms, munch [(top-96,top)] m mb -> wmono image m mb -> heap L R (ModelA.psa_m st) blocks mb ->
     stk image mb lo q -> mem_inv image mb -> StackA.stk_shz0 image mb q FrameA.SM_STK ->
     rw_cells image mb (top-96) [C8 (wz 0); CB 8 j; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     O.smocc_post heap 0 L R (ModelA.psa_m st) blocks mb RA (wz q) gp tp (wz top) (wz q)
       s2 a0 s4 s5 (wz ShadowA.SHB) s7 s8 s9 s10 s11 fr fc ms -> evtF image R Q ms) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6) fr (wz AddrAUS.f_gzgetc) fc None m (seg_rom image)).
Proof.
  intros top q blocks deep [(allocated & _ & _ & _ & spbound & sys & _ & _ & floor & mi & full_rt & _ & sz & sw & fp & _)
    (thread_ok & aligned & _ & _ & upper & _ & _ & _ & _ & _ & _ & below & _)] free fake next.
  change (ATOP+4096<=lo) in floor. change (112+4096<=depth) in deep.
  fold blocks in allocated. fold top in sz,sw,below,spbound,aligned.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room). fold top in stack,room.
  destruct fp as (rf & _ & ri & _). pose proof (@ATOP_lo rc) as positive.
  assert (range:top-112<=q<=top-96) by (unfold q; Z.div_mod_to_equations;lia).
  assert (qa:q mod 32=0) by (unfold q; Z.div_mod_to_equations;lia).
  assert (qbounds : 0<=q<2^64) by lia.
  assert (rf96:rng R (top-96) 96) by (eapply rng_sub; [exact rf|lia|lia]).
  assert (realsp : sp = wz top) by (symmetry;apply Z_to_bv_bv_unsigned).
  rewrite realsp at 1. eapply GzipGetcEntryAU.save; [exact mi|exact stack|lia|lia|exact rf96|].
  intros mb j changed mono mi1 stack1 saved.
  assert (writes : GzCallAU.gz_wr_okA blocks lo top [(top-96,top)]) by (constructor; [left;cbn;lia|constructor]).
  assert (heap1 : heap L R (ModelA.psa_m st) blocks mb).
  { eapply (C.gzc_aheap_wrA AI L R _ blocks m mb lo top [(top-96,top)]); first [eassumption|lia]. }
  assert (rt1 : C.gzc_rt_cellsA mb).
  { eapply (C.gzc_rt_wrA AI L R _ blocks m mb lo top [(top-96,top)]); first [eassumption|lia]. }
  assert (kit : RtCellsA.rt_cellsA mb) by exact (rt1).
  eapply GzipGetcEntryAU.allocate with (lo:=lo);try solve [eassumption|lia|exact (proj1 kit)|
    exact (proj1 (proj2 kit))|exact (proj1 (proj2 (proj2 kit)))].
  destruct (C.gzc_stksh_wrA AI L R _ blocks m mb lo top [(top-96,top)] depth sz sw allocated floor
     ltac:(lia) room changed mono writes) as (sz1 & sw1).
  assert (slice : StackA.stk_shz0 image mb q FrameA.SM_STK).
  { exact (proj1 (GzDpostSeqAU.shok_sub image mb (top-depth) depth (q-FrameA.SM_STK) FrameA.SM_STK
      (conj sz1 sw1) ltac:(lia) ltac:(unfold FrameA.SM_STK;lia) ltac:(compute;reflexivity) ltac:(unfold FrameA.SM_STK;lia))). }
  assert (stackq:stk image mb lo q) by exact (proj1 (stk_split image mb lo q (top-96) stack1 ltac:(lia))).
  assert (live : MemRel.mapped mb (q-FrameA.SM_STK) FrameA.SM_STK).
  { destruct (stk_split image mb lo (q-FrameA.SM_STK) q stackq ltac:(unfold FrameA.SM_STK;lia)) as [_ short].
    replace FrameA.SM_STK with (q-(q-FrameA.SM_STK)) at 2 by lia.
    apply A_keepWA.stk_mappedK; [exact short|]. pose proof (@ATOP_range rc); unfold ATOP_MIN, FrameA.SM_STK in *;lia. }
  assert (allocator : O.stack_malloc_occ6a heap 0).
  { rewrite AInstanceFSAU.AI_SA_E. exact SmOcc6a.stack_malloc_occ6a_0. }
  eapply evtF_cut.
  - eapply (allocator L R (ModelA.psa_m st) blocks mb RA (wz q) gp tp t0 t1 t2 (wz top) (wz q) (wz 64) (wz ShadowA.A_SHVAR)
       (wz 1) a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz ShadowA.SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc 64 lo);
      rewrite ?unsigned_lit by exact qbounds; first [eassumption|exact (proj1 (proj2 kit))|exact (proj1 kit)|reflexivity|
        now left|solve [change (0<64<=64);lia]|unfold FrameA.SM_STK,GzCallAU.GZA_PAGE in *;lia].
  - intros ms post. exact (next mb j ms changed mono heap1 stackq mi1 slice saved post).
Qed.
End Start.
