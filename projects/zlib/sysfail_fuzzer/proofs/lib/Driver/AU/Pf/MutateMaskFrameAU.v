(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU CoreCallsAU RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA A_minvA QueryStackAU SpillFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU.
Import ListNotations.
Open Scope Z_scope.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.
Local Ltac law := first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell].
Section Mask.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (R:footprint) (d:DS) (s:PStateA) (m mx:mem) (c:vmc).
Let sp:=ac_s1 F.
Let G:=arm_ctxA F FB.
Definition changes := [(V_A F+16,V_A F+24);(sp-64,sp+96)].
Lemma advance size pc : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  MemInvAc LR HP AI G R d s m c -> Frame.frame F FB sv m size -> dfkA FB m -> d_pc d<=pc<=d_fe d ->
  VAT psegsAUS mx (V_A F) (set_pc c pc) -> munch changes m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
  MemInvAc LR HP AI G R (sd_pc d pc) s mx (set_pc c pc) /\ Frame.frame F FB sv mx size /\ dfkA FB mx /\ presFA AI G (winArmSAU F FB) m mx.
Proof.
  intros ok top block (la & lb & er & opened) named fk bound vat mu mono mi.
  pose proof opened as (_ & rel & wf & _).
  pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vm_low.
  pose proof ok as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  assert (wide:munch (LocalCursorA.operand_writes_to F 64 (sp+96)) m mx).
  { eapply munch_weaken;[|exact mu]. intros x out. cbn [LocalCursorA.operand_writes_to changes outside] in *.
    unfold sp,SAU_V_SIZE in *;intuition lia. }
  destruct (LocalCursorA.operand_open_to LR HP AI ltac:(law) ltac:(law) ltac:(law) ltac:(law) ltac:(law)
    F FB R d (sd_pc d pc) s m mx c (set_pc c pc) 64 (sp+96) la lb er ok top block opened fk ltac:(lia) ltac:(lia)
    vat) as (current & fake & kept);try reflexivity;try exact wide;try exact mono;try exact mi.
  - vm_rel_fromA rel.
  - destruct wf;constructor;dvcbnA;try assumption;lia.
  - split;[exists la,lb,er;exact current|]. split;[|exact (conj fake kept)].
  destruct (Frame.pack F FB sv m size named) as (lo & mid & frame).
  assert (stack:stk psegsAUS mx (ac_lo G) (ac_sp G)) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in current;tauto).
  change (stk psegsAUS mx (ac_lo F) (ac_sp F)) in stack.
  destruct (FreeFrameBand.stack_bytes psegsAUS mx _ _ sp 96 stack ltac:(unfold sp in *;lia) ltac:(lia)) as (lo' & free).
  assert (updated:dframeA F FB lo' mid sv mx).
  { eapply SpillFrameAU.dframeA_respillSA;[exact frame|exact mu| |exact free].
    cbn [changes disjoint_from fst snd]. unfold sp,SAU_V_SIZE in *;intuition lia. }
  destruct (Frame.open_frame F FB sv mx (ex_intro _ lo' (ex_intro _ mid updated))) as (w & p & q & pre & _ & tail).
  exists p,q. split;[exact pre|]. split;[|exact tail].
  destruct named as (p0 & q0 & _ & cell & _).
  eapply rw_cells_transport;[exact cell|exact mu|exact mono|]. cbn [changes disjoint_from cells_size csize fst snd];unfold sp,SAU_V_SIZE in *;intuition lia.
Qed.
End Mask.
