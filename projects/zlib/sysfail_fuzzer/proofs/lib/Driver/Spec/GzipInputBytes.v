(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InflMem.
Local Open Scope Z_scope.

Section Input.
  Context {fx : FPState}.
  Variable segs : list Segment.

  Definition bytes (m : word -> option byte) (base length : Z) (f : Z -> Z) :=
    forall i, 4 <= i < length -> cell segs m (base + 1 * i) 1 (f i).

  Lemma preserve F m m' base length f :
    agree_out F m m' -> disj_franges F base length -> 0 <= base -> base + length <= 2^64 ->
    bytes m base length f -> bytes m' base length f.
  Proof.
    intros outside separate low high data i ix.
    eapply cell_agree_out; [exact outside| |lia|lia|exact (data i ix)].
    intros x inside. apply separate. cbn in inside. lia.
  Qed.

  Lemma read m base length f start count :
    bytes m base length f -> 4 <= start -> start + Z.of_nat count <= length ->
    0 <= base -> base + length < 2^64 ->
    rdn segs m (zw (base + start)) count = Some (InflMem.cbytes f start count).
  Proof.
    intros data past fits low high.
    assert (physical : cells segs m (base + 4) 1 1 (length - 4) (fun i => f (i + 4))).
    { intros i ix. replace (base + 4 + 1 * i) with (base + 1 * (i + 4)) by lia.
      apply data. lia. }
    pose proof (InflMem.cells_rdn_bytes segs m (base + 4) (length - 4) _ (start - 4) count
      physical ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as observed.
    replace (base + 4 + (start - 4)) with (base + start) in observed by lia.
    rewrite observed. f_equal. clear observed physical data past fits low high.
    revert start. induction count as [|count IH]; intro start; [reflexivity|].
    cbn [InflMem.cbytes]. replace (start - 4 + 4) with start by lia.
    replace (start - 4 + 1) with (start + 1 - 4) by lia. now rewrite IH.
  Qed.
End Input.
