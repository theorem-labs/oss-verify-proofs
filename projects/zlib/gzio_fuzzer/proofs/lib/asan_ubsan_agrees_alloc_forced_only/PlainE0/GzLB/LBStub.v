(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBPrim LBInst LBHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition ISs (ptr : Type) : Type := ptr.
Definition i_init2_s (St ptr : Type) (mal : Z -> Monad.M St (option ptr)) (fre : option ptr -> Monad.M St unit)
    (fresh : ptr -> Z -> Monad.M St (list Z)) : Monad.M St (ISs ptr + Z) :=
  IInstance.gi_init2_of mal.
Definition i_inflate_s (St ptr : Type) (i : ISs ptr) (inb : list Z) (ao : Z)
    : Monad.M St (ISs ptr * Z * list Z * Z * option (list Z)) :=
  Monad.mret (i, 0, [], Z_DATA_ERROR, None).
Definition i_reset_s (ptr : Type) (i : ISs ptr) : ISs ptr := i.
Definition i_end_s (St ptr : Type) (fre : option ptr -> Monad.M St unit) (i : ISs ptr) : Monad.M St Z :=
  IInstance.gi_end_of fre i.
Definition ibl_s (i : ISs gptr) : list (gptr * Z) := IInstance.iblocks i.

Lemma I_BND_s : forall i, (length (ibl_s i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl_s i)
  /\ szsumG (map gpz (ibl_s i)) <= 131072.
Proof.
  intros i. unfold ibl_s, IInstance.iblocks, IInstance.GI_STATE_SIZE. split; [cbn; lia|].
  split; [repeat constructor; cbn; lia| unfold szsumG, gpz; cbn; lia].
Qed.

Lemma I_RESET_s : forall i, ibl_s (i_reset_s gptr i) = ibl_s i.
Proof. reflexivity. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma I_INFL_s : forall Q i inb ao,
  mspecLS LBUDGET Q (i_inflate_s GSt gptr i inb ao)
    (fun r s mo => Q s mo /\ ibl_s (fst (fst (fst (fst r)))) = ibl_s i
                   /\ (forall m, snd r = Some m -> zlen m <= 4096)).
Proof.
  intros Q i inb ao. unfold i_inflate_s. apply mspecLS_ret. intros s mo H.
  split; [exact H|]. split; [reflexivity|]. intros m E. discriminate E.
Qed.

Lemma I_INIT_s : forall X, iroom X -> mspecLS LBUDGET (QIp X) (i_init2_s GSt gptr g_malloc g_free g_fresh)
  (fun r => QIp (match r with inl i => ibl_s i | inr _ => [] end ++ X)).
Proof.
  intros X (XL & XN & XS). eapply mspecLS_pre; [apply (gm_i_init2_LS X)|]. intros s mo H. split; [exact H|].
  apply mal_okP_of; [lia| exact XN| lia| unfold IInstance.GI_STATE_SIZE, MAX_INPUT; lia].
Qed.

Lemma I_END_s : forall X i, mspecLS LBUDGET (QIp (ibl_s i ++ X)) (i_end_s GSt gptr g_free i) (fun _ => QIp X).
Proof. intros X i. exact (gm_i_end_LS X i). Qed.

End WithCeiling.
