(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wantinfWA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
Import ListNotations.
Local Open Scope Z_scope.
Section Frame.
Variables (F:actxA) (FB:Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 nw:word) (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation save m_ := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp m_ nw).
Definition complete := [C8 nw; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ++ (CB 88 lo :: C8 (Z_to_bv 64 FB) :: C8 (Z_to_bv 64 FB) :: CB 16 mid :: map C8 sv).
Lemma cells m : rw_cells psegsAS m (sp + -64) complete <-> save m /\ dframeA F FB lo mid sv m.
Proof.
  unfold complete, A_wantinfWA.wi_frameA. rewrite ABytes.rw_cells_app.
  change (Z.of_nat (cells_size [C8 nw; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 64.
  replace (sp + -64 + 64) with sp by lia. reflexivity.
Qed.
Lemma full_size : length sv=13%nat -> ac_sp F=sp+SA_DS_FRAME -> sp + -64 + Z.of_nat (cells_size complete)=ac_sp F.
Proof.
  intros len top. unfold complete. replace (cells_size _) with 288%nat.
  2: { revert len. generalize sv. intros xs count.
       do 13 (destruct xs as [|? xs];[discriminate count|]);destruct xs;[reflexivity|discriminate count]. }
  change (sp + -64+288=ac_sp F). unfold SA_DS_FRAME in top;lia.
Qed.
End Frame.
