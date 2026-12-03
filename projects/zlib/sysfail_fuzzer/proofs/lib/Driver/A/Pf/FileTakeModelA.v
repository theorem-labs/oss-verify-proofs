(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
 
 From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_bounded. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_take. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stageSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fill. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stageSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_stageSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hget. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_stageSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmKit25SA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmKitM1SA.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Implicit Types (d : DS).
Section Sim.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma take_sim_max : forall (cap : N) (d : DS) c, REL d c -> vm_wf d -> (Z.of_N cap <= 65536) ->
    to_bytes (fst (takeDA cap d)) = fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ REL (snd (takeDA cap d)) (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src c (to_bytes (d_prog d)) (Z.of_N cap))) /\ vm_wf (snd (takeDA cap d)) /\ dkeepA d (snd (takeDA cap d)).
  Proof.
    intros cap d c R WF HC. unfold takeDA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src, take_vmc, take_w.
    pose proof (bounded_sim hp PAY CFG cap d c R WF) as (A & R1 & W1 & K1). destruct (boundedDA cap d) as [want d1]. cbn [fst snd] in *.
    unfold bounded_val, cap_clamp, DSL_BUF_MAX in A. replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
    pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
    assert (EPC : d_pc d1 = u16_pc c (to_bytes (d_prog d))) by (decompose [and] ER; congruence).
    assert (EFE : d_fe d1 = mv_frame_end c) by (decompose [and] ER; congruence).
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    pose proof (vw_cur _ W1) as CUR1.
    pose proof (Z.mod_pos_bound (u16_val c (to_bytes (d_prog d))) (Z.of_N cap + 1) ltac:(lia)) as MB.
    set (pc1 := u16_pc c (to_bytes (d_prog d))) in *. set (fe := mv_frame_end c) in *.
    set (w := if fe - pc1 <? Z.of_N want then fe - pc1 else Z.of_N want).
    assert (W0 : 0 <= w <= fe - pc1) by (subst w; destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia).
    rewrite EPC, EFE, EPG. fold w. replace (if w <? 0 then 0 else w) with w by (destruct (Z.ltb_spec w 0); lia).
    assert (TW : (if pc1 <? fe then Z.min (u16_val c (to_bytes (d_prog d)) mod (Z.of_N cap + 1)) (fe - pc1) else 0) = w).
    { rewrite <- A. subst w. destruct (Z.ltb_spec pc1 fe); destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia. }
    rewrite TW.
    split. { unfold zslice, to_bytes. rewrite <- firstn_map, <- skipn_map. replace (pc1 + w - pc1) with w by lia. reflexivity. }
    split; [vm_rel_from R1|]. split; [| eapply dkeepA_trans; [exact K1| repeat split; reflexivity]].
    destruct W1; constructor; dvcbn; try assumption. lia.
  Qed.

End Sim.
