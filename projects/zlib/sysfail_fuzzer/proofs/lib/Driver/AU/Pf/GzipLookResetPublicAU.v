(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzipLookResetBlocks GzReadM GzReadRun ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzCallAU GzCallInstSAU GzReadSAU GzReadSAUW2 GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipLookResetKeepAU GzipLookResetEffectAU
  GzipLookCopyPostAU GzipGetsNativeFetchAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Seq:=GzDpostSeqAU.
Module W:=GzReadSAUW2. Module F:=GzipAvailFrameAU.
Module Model:=GzipLookResetModel.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI). Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64). Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).
Local Notation effects:=GzipLookResetKeepAU.effects. Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation area d lib p g:=(fun a=>gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Local Lemma native_rep m bm p g : rep m bm p g -> GzReadSAU.repA gd gi m bm p g.
Proof. exact (fun holds=>holds). Qed.
Lemma push {rc:runConstT} resv D T L R m st d lb lib fk ra link sp tp fc lo B :
  let q:=bv_unsigned sp-112 in
  112+A_irwStmt.IR_STACK_A<=D -> 1<=T -> bv_unsigned link mod 2=0 ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> mem_inv image m -> stk image m lo q ->
  F.pre resv (D-112) 1 L R m st d lb lib fk link (wz q) tp fc lo B.
Proof.
  intros q depth tick link0 entry inv stack. pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  assert (positive:0<A_irwStmt.IR_STACK_A) by (apply Z.ltb_lt;reflexivity).
  eapply (Seq.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
     C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
     C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)
     (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA D T (D-112) 1 L R m m st d lb lib fk ra link sp tp fc q lo B).
  all:first [exact entry|exact tick|exact link0|exact inv|exact stack|solve [unfold q;lia]|
    solve [unfold q;replace (bv_unsigned sp-(bv_unsigned sp-112)) with 112 by ring;reflexivity]|solve [split;[apply wmono_refl|intros;reflexivity]]].
Qed.

Theorem finish {rc:runConstT} {A:Type} resv (resource:(word->option byte)->A->Prop)
  (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:A)
  D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx Rx fcx mf fcf h z ist j q :
  let target:=Model.commit j h (Model.value ist z) in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  F.post D sp tp L R lb lib fk (area d lib p g) lo m sx dx mx libx fcx B Rx ->
  gz_in_heapA (table dx libx) h (lb++libx) -> rep mx (table dx libx) p h -> GzReadM.gz_rhinv h -> GzReadRun.gz_rdW h ->
  gz_strm h=GzInf z ist -> gz_self h=gz_self g -> W.blk_mkeepA g h (table d lib) (table dx libx) ->
  (forall id,In id (gz_inf_blks ist) -> In id (gz_blks g)) -> lo<=q<=bv_unsigned sp ->
  rep mf (table dx libx) p target -> munch (effects (table dx libx) p ist lo q) mx mf -> wmono image mx mf ->
  frm0 fcf -> mem_inv image mf -> stk image mf lo (bv_unsigned sp) -> resource mx ghost ->
  F.post D sp tp L R lb lib fk (area d lib p g) lo m sx dx mf libx fcf B Rx /\
  gz_in_heapA (table dx libx) target (lb++libx) /\ W.rd_hpostW2A gd gi snd p (0,target) mf (table dx libx) /\
  W.blk_mkeepA g target (table d lib) (table dx libx) /\ GzReadRun.gz_rdWB target /\ resource mf ghost.
Proof.
  intros target entry prior owned represented rh rd stream self0 map names room final writes mono fmt valid stack held.
  pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & page & _) _];change (ATOP+4096<=lo) in page.
  pose proof prior as [(_ & _ & _ & _ & hp & _) _].
  destruct represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  assert (keep:forall id,In id (gz_inf_blks ist) -> In id (gz_blks g) /\ table d lib id=table dx libx id).
  { intros id own;split;[apply names;exact own|symmetry;apply map;[apply names;exact own|right;apply GzStateP.in_owned_strm;rewrite stream;exact own]]. }
  destruct (GzipLookResetEffectAU.cover L Rx mx mf (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk (table d lib) p h g z ist lo q (bv_unsigned sp)
    hp self apart stream self0 keep ltac:(lia) (proj2 room) writes mono) as [regions buffer].
  assert (flagged:F.post D sp tp L R lb lib fk (area d lib p g) lo m sx dx mx libx fcf B Rx)
    by (exact (conj (proj1 prior) (conj fmt (proj2 (proj2 prior))))).
  split.
  - eapply GzipLookCopyPostAU.advance with (resv:=resv)(low:=lo);[exact entry|exact flagged|lia|exact writes|exact mono|exact valid|exact stack|].
    eapply Forall_impl;[|exact regions]. intros iv [on_stack|[owner within]];[now left|right;split;[exact owner|intros a span;left;exact (within a span)]].
  - pose proof (GzipLookResetBlocks.same h j z ist stream) as blocks;fold target in blocks.
    destruct (Model.invariants ZHooksD.G0 h j z ist (ZHooksS.gs0 dx) rh rd stream) as [rh' [wb [wq ui]]];fold target in rh',wb,wq,ui.
    split;[unfold gz_in_heapA;rewrite blocks;exact owned|]. split.
    + split;[exact (conj (native_rep _ _ _ _ final) rh')|]. split;[exact wq|]. split;[exact ui|].
      unfold target;destruct (Model.value ist z) as [[s' z'] code];discriminate.
    + split;[intros id old now;apply map;[exact old|now rewrite <-blocks]|exact (conj wb (local mx mf ghost buffer held))].
Qed.
