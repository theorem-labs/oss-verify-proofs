(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AcquireWalkA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
Import ListNotations.
Local Open Scope Z_scope.
Section Frame.
Variables (F:actxA) (FB:Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 nw:word) (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation save m_ := (AcquireWalkA.wd_frameW ra s0 s1 s2 s3 s4 s5 s6 s7 s8 sp m_ nw).
Definition complete j := A_wdsegA.wd_frameA j nw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ++
  (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid :: map C8 sv).
Lemma cells m j : rw_cells psegsAS m (sp + -96) (complete j) <->
  rw_cells psegsAS m (sp + -96) (A_wdsegA.wd_frameA j nw ra s0 s1 s2 s3 s4 s5 s6 s7 s8) /\ dframeA F FB lo mid sv m.
Proof.
  unfold complete. rewrite ABytes.rw_cells_app. change (Z.of_nat (cells_size (A_wdsegA.wd_frameA j nw ra s0 s1 s2 s3 s4 s5 s6 s7 s8))) with 96.
  replace (sp + -96 + 96) with sp by lia. reflexivity.
Qed.
Lemma open_frame m j : rw_cells psegsAS m (sp + -96) (complete j) -> save m /\ dframeA F FB lo mid sv m.
Proof. rewrite cells. intros (local & driver);split;[now exists j|exact driver]. Qed.
Lemma build m : save m -> dframeA F FB lo mid sv m -> exists j, rw_cells psegsAS m (sp + -96) (complete j).
Proof. intros (j & local) driver. exists j;apply cells;auto. Qed.
Lemma full_size j : length sv=13%nat -> ac_sp F=sp+SA_DS_FRAME -> sp + -96 + Z.of_nat (cells_size (complete j))=ac_sp F.
Proof.
  intros len top. unfold complete. replace (cells_size _) with 320%nat.
  2: { revert len. generalize sv. intros xs count.
       do 13 (destruct xs as [|? xs];[discriminate count|]);destruct xs;[reflexivity|discriminate count]. }
  change (sp + -96+320=ac_sp F). unfold SA_DS_FRAME in top;lia.
Qed.
End Frame.
