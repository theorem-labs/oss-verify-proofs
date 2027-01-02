(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU AddrAUS GzDpostSeqAU GzDpostMonoAU
  LocPin0InstSAU GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSkipGlobalsAU GzipSkipCallStateAU GzipRuntimePinAU
  GzipReadNestedFrameAU CharNativeRepresentationAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module U := GzipSkipCallStateAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (bmapA (d_blocks d) lib) p g).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation weak := (U.post C.gzc_glob_shzA).
Local Notation private := (U.post GzipSkipGlobalsAU.globals).

Lemma enter D L R m first st d lb lib fk ra sp tp fc lo B p g :
  let top:=bv_unsigned sp in let q:=top-144 in
  144<D -> pre D 15 L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  munch [(q,top)] m first -> wmono image m first -> mem_inv image first -> stk image first lo q ->
  U.pre resv GzipSkipGlobalsAU.globals (D-144) 15 L R first st d lb lib fk ra (wz q) tp fc lo B /\
  pin first tp /\ handle first d lib p g.
Proof.
  intros top q depth orig pinned hand writes writable valid stack.
  pose proof orig as [(hp & _ & _ & _ & cap & sys & _ & _ & floor & _) (thread & _ & even & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor;fold top in cap,room. pose proof (@RunDraw.atop_range rc) as high.
  assert (entered:pre (D-144) 15 L R first st d lb lib fk ra (wz q) tp fc lo B).
  { eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D 15 (D-144) 15 L R m first st d lb lib fk ra ra sp tp fc q lo B orig);
      first [exact even|exact valid|exact stack|unfold q,top;lia|idtac].
    split;[exact writable|]. intros x out;apply writes;cbn [outside];unfold q;intuition lia. }
  assert (pin1:pin first tp).
  { rewrite thread in pinned |- *. eapply (GzipRuntimePinAU.across_stack C.gzc_RATPA loc
      ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m first q top pinned).
    - unfold q;lia.
    - split;[exact writable|]. intros x away;apply writes;exact (conj away Logic.I). }
  split.
  - destruct entered as [(a & b & c & h & e & f & j & i & k & l & rt & glob & rest) meta].
    rewrite thread in pin1. split;[|exact meta]. exact (conj a (conj b (conj c (conj h (conj e (conj f (conj j
      (conj i (conj k (conj l (conj rt (conj (conj glob pin1) rest)))))))))))).
  - split;[exact pin1|]. eapply (CharNativeRepresentationAU.handle_kept m first d lb lib fk p g hand writable).
    intros id a n member. destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp member) as (low & nonneg & upper).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ hp member) as (size & _).
    change (ABase.AIMG_HI<=a) in low;change (a+n<=ATOP) in upper. split;[lia|].
    intros x used. assert (band:0<=x<2^47) by (unfold ABase.AIMG_HI in low;lia).
    assert (shadow:SHB<=shadow_of x<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    split;apply writes;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);cbn [outside];unfold q,HIGHMEM_LO in *;intuition lia.
Qed.

Lemma leave D L R Rx m first mf st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g saved :
  let top:=bv_unsigned sp in let q:=top-144 in
  144<D -> Z.of_nat (cells_size saved)=144 -> pre D 15 L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> munch [(q,top)] m first -> wmono image m first -> rw_cells image first q saved ->
  private (D-144) (wz q) tp L R lb lib fk (fun a=>fp d lib p g a \/ False) lo first sx dx mf libx fcx B Rx ->
  weak D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.no_buf a) lo m sx dx mf libx fcx B Rx.
Proof.
  intros top q depth size entered hand edits wm cells [(a & b & v & k & e & f & j & i & m0 & l & cap & rt & [glob pin1] & rest) meta].
  assert (inner:weak (D-144) (wz q) tp L R lb lib fk (fun a=>fp d lib p g a \/ False) lo first sx dx mf libx fcx B Rx).
  { split;[|exact meta]. exact (conj a (conj b (conj v (conj k (conj e (conj f (conj j (conj i
      (conj m0 (conj l (conj cap (conj rt (conj glob rest))))))))))))). }
  destruct (GzipReadNestedFrameAU.pop resv 144 D 15 L R Rx m first mf st sx d dx lb lib libx fk ra sp tp fc fcx lo B
      saved p g 0 ltac:(lia) eq_refl ltac:(lia) size entered hand edits wm cells) as [_ outer].
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact inner|intros x [used|absurd];tauto].
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|].
    intros x [used|outside];[now left|unfold GzReadP.in_buf in outside;lia].
Qed.
End Frame.
