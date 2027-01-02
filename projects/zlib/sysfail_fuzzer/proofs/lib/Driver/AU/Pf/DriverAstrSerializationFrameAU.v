(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU A_minvA.

Section Serializer.
Context {rc : runConstT}.
Local Definition representation : Type := ltac:(let T := type of LibRepFullA.librepFullA in exact T).
Definition with_string (library : representation) m d ps LA LBL : Prop :=
  library m d ps LA LBL /\ KeepDefsSAU.astr_okSAU m.

Lemma opened library hp AI F R d st m c LA LBL err :
  A_minvA.MemInvAo (with_string library) hp AI F R d st m c LA LBL err <->
  A_minvA.MemInvAo library hp AI F R d st m c LA LBL err /\ KeepDefsSAU.astr_okSAU m.
Proof.
  split.
  - intros (v & rel & wf & chain & scr & heap & [lib valid] & rest).
    split; [|exact valid]. do 6 (split; [eassumption|]). exact (conj lib rest).
  - intros [(v & rel & wf & chain & scr & heap & lib & rest) valid].
    do 6 (split; [eassumption|]). exact (conj (conj lib valid) rest).
Qed.

Lemma cells library hp AI F R d st m c :
  MemInvAc library hp AI F R d st m c -> KeepDefsSAU.astr_okSAU m ->
  MemInvAc (with_string library) hp AI F R d st m c.
Proof.
  intros (LA & LBL & err & inv) valid. exists LA,LBL,err.
  exact (proj2 (opened library hp AI F R d st m c LA LBL err) (conj inv valid)).
Qed.
End Serializer.
