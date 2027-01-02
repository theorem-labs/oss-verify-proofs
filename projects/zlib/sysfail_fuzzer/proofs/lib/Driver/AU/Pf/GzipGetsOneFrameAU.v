(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA MinvcIoSA
  ArmFrameKitSA QueryStackAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require Import OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzipReadBufferEditAU.
Import ListNotations. Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Fr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module D := GzipReadBufferEditAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation io := AddrAUS.d_sc_io.
#[local] Abbreviation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

Lemma stack_return {rc:runConstT} F FB R d s m mx c lo md sv depth :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo md sv m -> dfkA FB m ->
  0<=depth -> ac_lo F+4096<=ac_s1 F-depth -> munch [(ac_s1 F-depth,ac_s1 F)] m mx ->
  wmono psegsAUS m mx -> mem_inv psegsAUS mx -> stk psegsAUS mx (ac_lo F) (ac_s1 F) ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c /\ dframeA F FB lo md sv mx /\ dfkA FB mx /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
Proof.
  intros ok upper block len fp state frame fake width room writes mono valid full.
  eapply QueryStackAU.arm_minv_stackSA with (k:=depth);first [operation_frame|operation_cell|eassumption|lia].
Qed.

Theorem keep {rc:runConstT} F FB R d s m mx c lo md sv :
  let top:=ac_s1 F in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo md sv m -> dfkA FB m ->
  rw_cells psegsAUS mx io [C1 (Z_to_bv 8 0)] -> munch [(top-144,top);(io,io+1)] m mx ->
  wmono psegsAUS m mx -> mem_inv psegsAUS mx -> stk psegsAUS mx (ac_lo F) top ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c /\ dframeA F FB lo md sv mx /\ dfkA FB mx /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
Proof.
  intros top ok eqtop fb len fp original frame fake zero writes writable valid full.
  pose proof (proj1 (Fr.arm_site_ofSA F FB ok fb)) as sf.
  pose proof (proj1 (M.MemInvAc_iff _ _ _ _ _ _ _ _ _) original) as (la & lib & er & opened).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & inv & stack & _).
  pose proof sf as (_ & low & _ & _ & _ & _ & _ & _ & _ & fakes & _).
  change (ATOP+4096<=ac_lo F) in low. change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
  pose proof ok as (_ & _ & room & _). unfold SAU_DS_FRAME,ARM_STACK_A in room,eqtop.
  pose proof (@ATOP_lo rc) as atop. pose proof (@ATOP_hi rc) as high.
  assert (ordered:munch ((io,io+1)::[(top-144,top)]) m mx).
  { intros x away;apply writes;cbn [outside] in *;tauto. }
  destruct (D.split_writes 1 _ _ _ ordered writable) as (copied & rest & wm & wm').
  set (mp:=D.copied 1 m mx) in *. assert (invp:mem_inv psegsAUS mp) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  pose proof (proj1 (stk_split _ _ (ac_lo F) top _ stack ltac:(lia))) as stacktop.
  assert (stackp:stk psegsAUS mp (ac_lo F) top).
  { eapply stk_transport_disjoint;[exact stacktop|exact copied|exact wm|]. cbn [disjoint_from];intuition lia. }
  assert (buf:sbufs_cellsA m) by (unfold M.MemInvAo in opened;tauto).
  destruct buf as ((old & data) & _).
  assert (one:rw_cells psegsAUS mx io [CB 1 [Z_to_bv 8 0]]).
  { destruct zero as ((_ & bytes) & wr). split;[split;[cbn;auto|exact bytes]|exact wr]. }
  destruct (D.whole 1 m mx [Z_to_bv 8 0] old ltac:(apply Nat.leb_le;reflexivity) data one) as (bytes & whole). change (rw_cells psegsAUS mp io [CB 32769 bytes]) in whole.
  assert (mcp:MemInvAc lr hp AI (arm_ctxA F FB) R d s mp c).
  { apply M.MemInvAc_iff. exists la,lib,er.
    eapply (MinvcIoSA.minvo_io_storeA lr hp AI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_frame_sA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      GlobalShadowAU.gs_frame_AI_SA ltac:(rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity)
      (arm_ctxA F FB) R d s m mp c la lib er top 0 bytes);try eassumption.
    - lia.
    - change (ac_lo F+4096<=top-0);lia.
    - change (top<=ac_sp F);lia.
    - intros x away;apply copied;cbn [outside] in *;intuition lia.
  }
  assert (framep:dframeA F FB lo md sv mp).
  { eapply Fr.dframeA_keepSA;[exact len|exact frame|exact copied|exact wm|]. fold top. cbn [disjoint_from];intuition lia. }
  assert (fk:0<=FB /\ io+1<=FB) by (unfold B.ablk,B.AIMG_HI,B.KLS in fb;lia).
  assert (fakep:dfkA FB mp).
  { eapply Fr.dfkA_keepSA;[exact fake|exact copied|exact wm|cbn [disjoint_from];intuition lia|].
    cbn [disjoint_from]. unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;intuition lia. }
  assert (pres:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mp).
  { intros a range client. assert (apart:~(io<=a<io+1)).
    { intro inside. destruct client as [(up & _)|[(b & live & within)|[(b & live & within & _)|
          [(_ & nobuf)|(b & within & _ & ->)]]]].
      - change (ac_sp F<=a<2^47) in up;lia.
      - assert (listed:In b (ac_lb (arm_ctxA F FB)++la++lib)) by (apply in_or_app;left;exact live).
        pose proof (M.blkA_range AI _ _ _ _ la lib m b heap listed) as (placed & _).
        unfold B.ablk,B.AIMG_HI,B.KLS in placed;lia.
      - pose proof (fakes b live) as placed. unfold B.ablk,B.AIMG_HI,B.KLS in placed;lia.
      - apply nobuf. unfold alib_w;left. change (A_DSLC_LO<=a<A_DSLC_HI). unfold A_DSLC_LO,A_DSLC_HI;lia.
      - assert (base:0<=b).
        { destruct within as [up|(k & live & span)];[change (ac_sp F<=b<2^47) in up;lia|].
          pose proof (fakes k live) as placed. unfold B.ablk,B.AIMG_HI,B.KLS in placed;lia. }
        unfold shadow_of,SHB in inside;rewrite Z.shiftr_div_pow2 in inside by lia;Z.div_mod_to_equations;lia. }
    split;[apply copied;rewrite wa_unsigned by exact range;cbn [outside];tauto|apply wm]. }
  assert (stack_close:MemInvAc lr hp AI (arm_ctxA F FB) R d s mx c /\ dframeA F FB lo md sv mx /\ dfkA FB mx /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) mp mx).
  { eapply stack_return with (depth:=144);first [eassumption|lia]. }
  destruct stack_close as (mc' & df' & fk' & last).
  split;[exact mc'|]. split;[exact df'|]. split;[exact fk'|]. eapply ASpPresSAU.presFA_trans;[exact pres|exact last].
Qed.
