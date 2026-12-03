(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunD DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS SysState DriverGzipSlots
  DriverGzipEof DriverGzipSizeArms DriverLoopModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require EaKeepD SpinePureSA ZArmsModelSA GzRunsKeepD.
Local Open Scope Z_scope.

#[local] Existing Instance DriverGzipSizeArms.size_read_rule.

Definition slots hs := EaKeepD.eag hs /\ DriverGzipSizeArms.Rows.eag hs.
Lemma empty (d:dstate aptr zt zobj) : SpinePureSA.slots_empty d -> slots (d_h d).
Proof.
  unfold SpinePureSA.slots_empty. intros ->. rewrite repeatN_repeat.
  assert (same:forall k i,nthN i (repeat (@h_empty zobj) k) h_empty=h_empty).
  { induction k as [|k IH];intros i;cbn;[reflexivity|]. destruct (i=?0)%N;[reflexivity|apply IH]. }
  split; intros i g payload;rewrite same in payload;discriminate.
Qed.

Section Frame.
  Context {rc:runConstT} (resv:list (Z*Z)) (sc:Z).
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv sc).
  Local Notation target := (DslZlibDSA.zlib_targetSA resv step (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS).
  Local Notation keep := (GzEaOpsD.KH slots).

  Lemma arm k : (k<59)%N -> keep (DriverGzipSlots.arm resv sc k).
  Proof.
    intros K d s [eof size]. apply GzRunsKeepD.tall_andr.
    - exact (DriverGzipEof.arm resv sc k K d s eof).
    - exact (DriverGzipSizeArms.arm resv sc k K d s size).
  Qed.

  Lemma call k : (k<59)%N -> keep (dtD_step target k).
  Proof.
    intro K. destruct (N.eq_dec k 27) as [->|other];[exact (arm 27%N K)|].
    pose proof (arm k K) as run. unfold DriverGzipSlots.arm in run.
    apply N.eqb_neq in other. rewrite other in run.
    cbn [dtD_step DslZlibDSA.zlib_targetSA zlib_targetS zlib_targetS_e].
    unfold z_stepS. rewrite other. destruct (28<=?k)%N;[|exact run].
    apply KH_bind;[apply KH_of_KHS,KHS_tget|]. intros t.
    destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys t));[|exact run].
    apply KH_bind;[apply KH_of_KHS,KHS_note|intros _;apply KH_ret].
  Qed.

  Lemma frame : keep (frame_iterD psa_so set_so_psa target).
  Proof.
    unfold frame_iterD. apply KH_bind.
    - apply dT_pure. intros d H. destruct (hdrZ (d_prog d) (d_pc d)) as [[r pc] fe];exact H.
    - intros raw. apply KH_bind;[apply KH_modify;intros d H;exact H|]. intros [].
      apply KH_bind;[|intros [];apply KH_modify;intros d H;exact H].
      destruct (raw=?DSL_OP_VM).
      + intros d s H. eapply tall_mono.
        * exact (DriverLoopModel.dsl_vopD_vfT resv step (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv)
            (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS d d s eq_refl).
        * intros [[u dx] sx] facts. cbn [fst snd]. rewrite (SpinePureSA.vf_h _ _ _ _ _ facts). exact H.
      + apply KH_bind;[apply KH_modify;intros d H;exact H|]. intros [].
        apply KH_bind;[apply call;apply N.mod_lt;discriminate|]. intros r.
        apply KH_modify. intros d H. cbv beta zeta.
        destruct (norm_rc r=?DSL_OK), (norm_rc r=?DSL_LIBERR);exact H.
  Qed.
  Theorem at_head d : slots (d_h d) -> DriverLoopModel.dspecT (DriverLoopModel.atT d)
    (frame_iterD psa_so set_so_psa target) (DriverLoopModel.stT (fun dx=>slots (d_h dx))).
  Proof. intros table dx s ->. exact (frame d s table). Qed.
End Frame.
