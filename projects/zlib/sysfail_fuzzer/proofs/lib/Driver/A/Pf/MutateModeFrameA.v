(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA RealOutFrameA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmReadKitSA ProgramInputA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
Import ListNotations. Open Scope Z_scope.
Module Frame := RealOutFrameA.
Local Ltac law := first [CoreCallsA.operation_frame|CoreCallsA.operation_cell].
Section Spill.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (R:footprint) (d:DS) (s:PStateA) (m mx:mem) (c:vmc).
Let sp:=ac_s1 F. Let vm:=V_A F. Let pc:=U_u8.u8_pc c.
Definition writes := [(vm+16,vm+24);(sp+72,sp+88);(sp+112,sp+120)].
Lemma restore lo mid :
  actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
  d_pc d<=pc<=d_fe d ->
  VAT psegsAS mx vm (set_pc c pc) -> mem_inv psegsAS mx ->
  rw_cells psegsAS mx (sp+112) [C8 (wz 0)] -> munch writes m mx -> wmono psegsAS m mx ->
  MemInvAc LR HP AI (arm_ctxA F FB) R (sd_pc d pc) s mx (set_pc c pc) /\ Frame.frame F FB sv mx (wz 0) /\
  dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx.
Proof.
  intros ok top block len (la & lib & err & opened) df fk bound vat mi zero changed mono.
  pose proof opened as (_ & rel & wf & _).
  assert (wide:munch (LocalCursorA.operand_writes_to F 0 (sp+120)) m mx).
  { eapply munch_weaken;[|exact changed]. intros a out. cbn [LocalCursorA.operand_writes_to writes outside] in *.
    unfold vm,sp,SA_V_SIZE in *;intuition lia. }
  pose proof top as top'. unfold sp,SA_DS_FRAME in top'.
  destruct (LocalCursorA.operand_open_to LR HP AI ltac:(law) ltac:(law) ltac:(law) ltac:(law) ltac:(law)
     F FB R d (sd_pc d pc) s m mx c (set_pc c pc) 0 (sp+120) la lib err ok top block opened fk
     ltac:(lia) ltac:(unfold sp;lia) vat) as [next [fake kept]];
     try reflexivity;try exact changed;try exact wide;try exact mono;try exact mi.
  - vm_rel_fromA rel.
  - destruct wf;constructor;dvcbnA;try assumption;lia.
  - split;[exists la,lib,err;exact next|]. split;[|exact (conj fake kept)].
    destruct (Frame.open_frame F FB sv m (ex_intro _ lo (ex_intro _ mid df))) as (old & lo0 & j & prefix & _ & tail).
    change (rw_cells psegsAS m sp ([CB 88 lo0]++[C8 (wz FB);C8 (wz FB);CB 8 j])) in prefix.
    apply rw_cells_app in prefix as [_ middle].
    pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok)) as below.
    pose proof ok as (_ & low & depth & _). unfold ARM_STACK_A in depth.
    assert (stack:stk psegsAS mx (ac_lo (arm_ctxA F FB)) (ac_sp (arm_ctxA F FB)))
      by (unfold A_minvA.MemInvAo in next;tauto).
    change (stk psegsAS mx (ac_lo F) (ac_sp F)) in stack.
    destruct (FreeFrameBand.stack_bytes psegsAS mx _ _ sp 88 stack ltac:(unfold sp;lia) ltac:(unfold sp;lia)) as [free bytes].
    exists free,j. split.
    + change (rw_cells psegsAS mx sp ([CB 88 free]++[C8 (wz FB);C8 (wz FB);CB 8 j])).
      apply rw_cells_app;split;[exact bytes|]. eapply rw_cells_transport;[exact middle|exact changed|exact mono|].
      cbn [disjoint_from writes cells_size csize fst snd Nat.add]. unfold sp,vm,SA_V_SIZE in *;intuition lia.
    + split;[exact zero|]. eapply rw_cells_transport;[exact tail|exact changed|exact mono|].
      rewrite Frame.O.cells_size_map_C8_28A,len. cbn [disjoint_from writes cells_size csize fst snd].
      unfold sp,vm,SA_V_SIZE in *;intuition lia.
Qed.
End Spill.
