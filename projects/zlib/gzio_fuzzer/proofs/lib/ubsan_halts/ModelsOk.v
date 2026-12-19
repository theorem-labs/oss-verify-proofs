(* SPDX-License-Identifier: MIT *)
(** * ModelsOk — gzio_fuzzer's zlib models of the UBSan instance make no exit node

    The zlib calls of the UBSan instance ([GzUD.UModels]: deflateInit2, deflateEnd from [GzW.DInstance];
    inflateInit2, inflateEnd from [GzI.IInstance]; inflate a constant) over the instance's allocator
    ([GzSt.g_malloc], [g_free], [g_fresh]).  Each is built from the allocator's calls and the specification
    monad's operations alone, so, with the allocator's exit fact ([ProgExits]), each has the exit fact
    [ExitsIn.mok] (any value). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts Require Import ExitsIn ProgExits.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Create HintDb mokdb_gzm.

Section ZOk.
Context {St ptr : Type}.
Variable P : Z -> Prop.
Variable mal : Z -> M St (option ptr).
Variable fre : option ptr -> M St unit.
Variable fresh : ptr -> Z -> M St (list Z).
Hypothesis Hmal : forall n, mok P (fun _ => True) (mal n).
Hypothesis Hfre : forall p, mok P (fun _ => True) (fre p).
Hypothesis Hfresh : forall p n, mok P (fun _ => True) (fresh p n).

#[local] Hint Resolve Hmal Hfre Hfresh : mokdb_gzm.

Local Ltac mok_hint := apply mok_mono_t; [ solve [ eauto 2 with mokdb_gzm ] | mok_true ].
Local Ltac mok_auto := repeat first [ mok_step | mok_hint ].

Lemma ofree_ok : forall r, mok P (fun _ => True) (DInstance.ofree fre r).
Proof. intros r. unfold DInstance.ofree. mok_auto. Qed.
#[local] Hint Resolve ofree_ok : mokdb_gzm.

Lemma ofresh_ok : forall r n, mok P (fun _ => True) (DInstance.ofresh fresh r n).
Proof. intros r n. unfold DInstance.ofresh. mok_auto. Qed.
#[local] Hint Resolve ofresh_ok : mokdb_gzm.

Lemma gd_init2_of_ok : forall l s, mok P (fun _ => True) (DInstance.gd_init2_of mal fre fresh l s).
Proof. intros l s. unfold DInstance.gd_init2_of. mok_auto. Qed.

Lemma gd_end_of_ok : forall d, mok P (fun _ => True) (DInstance.gd_end_of fre d).
Proof. intros d. unfold DInstance.gd_end_of. mok_auto. Qed.

Lemma gi_init2_of_ok : mok P (fun _ => True) (IInstance.gi_init2_of mal).
Proof. unfold IInstance.gi_init2_of. mok_auto. Qed.

Lemma gi_end_of_ok : forall i, mok P (fun _ => True) (IInstance.gi_end_of fre i).
Proof. intros i. unfold IInstance.gi_end_of. mok_auto. Qed.

End ZOk.

(** At the UBSan instance's models, every ceiling. *)
Section Inst.
Context {CE__ : Ceiling}.

(* each allocator premise picked by its head, so no lemma is tried against another call *)
Local Ltac alloc_prem :=
  intros;
  lazymatch goal with
  | |- mok _ _ (g_malloc _) => apply g_malloc_ok
  | |- mok _ _ (g_free _) => apply g_free_ok
  | |- mok _ _ (g_fresh _ _) => apply g_fresh_ok
  end.

Lemma um_d_init2_okr : forall l s, mok okr_code (fun _ => True) (um_d_init2 l s).
Proof. intros l s. unfold um_d_init2. apply gd_init2_of_ok; alloc_prem. Qed.

Lemma um_d_end_okr : forall d, mok okr_code (fun _ => True) (um_d_end d).
Proof. intros d. unfold um_d_end. apply gd_end_of_ok; alloc_prem. Qed.

Lemma um_i_init2_okr : mok okr_code (fun _ => True) um_i_init2.
Proof. unfold um_i_init2. apply gi_init2_of_ok; alloc_prem. Qed.

Lemma um_i_end_okr : forall i, mok okr_code (fun _ => True) (um_i_end i).
Proof. intros i. unfold um_i_end. apply gi_end_of_ok; alloc_prem. Qed.

End Inst.

Lemma um_i_inflate_okr : forall i inb ao, mok okr_code (fun _ => True) (um_i_inflate i inb ao).
Proof. intros i inb ao. unfold um_i_inflate. apply mok_ret. exact I. Qed.
