(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzipLookResetInput GzipLookResetModel GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailEntryAU GzipLookAvailReturnAU GzipLookAvailInvokeAU
  GzLookWalkPfAU GzipAvailFrameAU GzipLookReturnedAU GzipLookResetExitAU GzipLookResetPublicAU
  GzipLookResetServiceAU GzipLookResetRestartAU GzipLookResetReadAU GzipGetsNativeFetchAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module E:=GzipLookAvailEntryAU.
Module Return:=GzipLookAvailReturnAU. Module Exit:=GzipLookResetExitAU.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Definition frame_size:Z:=112.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitRefillAU GzipLookReturnBudgetAU.
Theorem restore {rc:runConstT} {A:Type} resv (resource:(word->option byte)->A->Prop)
  (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:A)
  D T L R m st d lb lib fk ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h z ist dx sx Rx last pad cur9 cur10 cur11 :
  let target:=GzipLookResetModel.commit (GzipLookResetInput.flag g h) h (GzipLookResetModel.value ist z) in
  frame_size+A_irwStmt.IR_STACK_A<=D -> 1<=T -> (frame_size=96 -> cur11=s11) -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> rep m (table d lib) p g -> 0<gz_size h -> GzipLookResetInput.suitable g h -> gz_strm h=GzInf z ist ->
  gz_self h=gz_self g -> gz_blks h=gz_blks g -> GzReadRun.gz_rdWB h ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n dx=DState.d_alloc_n d ->
  GzipLookInitRefillAU.resumed resource ghost D L R m d lb lib fk sp gp tp lo B p g
    (E.restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) cur9 cur10 cur11 (0,h) dx sx Rx last ->
  evtF image Rx (fun final=>Return.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 0 target dx sx Rx final /\ GzReadRun.gz_rdWB target) last.
Proof.
  intros target deep tick kept11 pre0 pin0 original size suited stream self names wb sched cfg alloc
    (v4 & v7 & v8 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fcx & mx & libx &
      -> & cache & register & saved & prior & kept & live & repr & map & resource1).
  set (top:=bv_unsigned sp) in *. set (q:=top-frame_size).
  set (pending:=gz_junk g=?0) in *. set (sniff:=negb pending).
  set (link:=wz (AddrAUS.f_gz_look+Exit.site sniff)).
  assert (reg:(if sniff then v8 else v7)=wz (shadow_of p+8)) by (unfold sniff;destruct pending;exact register).
  pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _) _];change (ATOP+4096<=lo) in page.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & bottom);fold top in bottom.
  assert (positive:0<A_irwStmt.IR_STACK_A) by (apply Z.ltb_lt;reflexivity).
  assert (width:frame_size<=D) by lia.
  assert (bound:0<D) by (unfold frame_size in width;lia).
  destruct (GzipLookReturnBudgetAU.return_frame_budget resv D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx Rx _ width pre0 prior saved) as [foot mid].
  pose proof (proj1 prior) as (_ & _ & _ & _ & heap1 & _). pose proof repr as [[physical rh] (wq & ui & _)].
  destruct (GzipLookReturnedAU.fields L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h heap1 physical rh) as (block & fp & cap & how & ain & again).
  assert (framed:GzLookWalkPfAU.glk_st_preAU p mx Rx top lo (Exit.saved pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { split;[exact block|]. split;[exact mid|]. split;[left;unfold frame_size in width;lia|exact fp]. }
  pose proof (GzipLookResetRestartAU.after resv D T L R Rx m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g
      bound pre0 pin0 original prior sched cfg alloc) as pre1.
  assert (aligned:bv_unsigned link mod 2=0) by (unfold link;destruct sniff;vm_compute;reflexivity).
  pose proof (GzipLookResetPublicAU.push resv D T L Rx mx sx dx lb libx fk ra link sp tp fcx lo B deep tick aligned pre1
    (proj1 (proj2 (proj2 mid))) (proj1 (proj2 mid))) as pre2.
  eapply evtF_cut.
  - eapply GzipLookResetReadAU.enter;[exact heap1|exact physical|exact rh|exact suited|exact (conj block (conj foot fp))|exact ain|exact again|exact cache|exact reg].
  - intros decided (n7 & n8 & n9 & a1 & a2 & a3 & a4 & a5 & -> & shadow);fold pending sniff link;fold pending sniff in shadow.
    eapply evtF_mono.
    + eapply (GzipLookResetServiceAU.call_frame resv (D-frame_size) 1 L Rx mx sx dx lb libx fk p h z ist sniff top lo B (wz (p+144)) n7 n8
       ra gp tp u0 u1 u2 s0 s1 a1 a2 a3 a4 a5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 fr' fcx pad n9 cur10 cur11).
      all:first [exact kept11|exact shadow|exact pre2|exact physical|exact live|exact rh|exact wq|exact size|exact stream|exact framed|lia].
    + intros final (v0 & v1 & v2 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v5 & v6 & v7' & frf & fcf & mf & -> & fmt & valid & stack & result & writes & writable).
      assert (members:forall id,In id (gz_inf_blks ist) -> In id (gz_blks g)).
      { intros id own;rewrite <-names;right;apply GzStateP.in_owned_strm;rewrite stream;exact own. }
      assert (flag:Exit.flag sniff (gz_junk h)=GzipLookResetInput.flag g h) by (unfold GzipLookResetInput.flag,GzipLookResetInput.sniff,sniff,pending,Exit.flag;destruct (gz_junk g=?0);reflexivity).
      rewrite flag in result. fold target in result.
      destruct (GzipLookResetPublicAU.finish resv resource local ghost D _ L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx Rx fcx mf fcf h z ist
        (GzipLookResetInput.flag g h) q pre0 prior live physical rh (conj wb (conj wq ui)) stream self map members
        ltac:(unfold q,frame_size in *;lia) result writes writable fmt valid stack resource1) as (done_ & live' & rep' & map' & wb' & held).
      split;[|exact wb']. unfold top;rewrite Z_to_bv_bv_unsigned;do 18 eexists;split;[reflexivity|].
      exact (conj done_ (conj kept (conj live' (conj rep' (conj map' held))))).
Qed.
