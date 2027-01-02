(* SPDX-License-Identifier: MIT *)
(** * ModelsOk — gzio_fuzzer's zlib models make no exit node

    The zlib calls of gzio's instance ([GzInst.GzModels]: deflateInit2, deflateEnd, inflateInit2, inflate,
    inflateEnd) are [GzW.DInstance] / [GzI.IRealS] over the instance's allocator ([GzSt.g_malloc], [g_free],
    [g_fresh]).  Each is built from the allocator's calls and the specification monad's operations alone, so,
    with the allocator's exit fact ([ProgExits]), each has the exit fact [ExitsIn.mok] (any value). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require GzModelsRS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts Require Import ExitsIn ProgExits.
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

Lemma gi_init2_of_ok : mok P (fun _ => True) (IRealS.gi_init2_of mal fresh).
Proof. unfold IRealS.gi_init2_of. mok_auto. Qed.

Lemma gi_inflate_of_ok : forall i inb ao, mok P (fun _ => True) (IRealS.gi_inflate_of mal fresh i inb ao).
Proof. intros i inb ao. unfold IRealS.gi_inflate_of. mok_auto. Qed.

Lemma gi_end_of_ok : forall i, mok P (fun _ => True) (IRealS.gi_end_of fre i).
Proof. intros i. unfold IRealS.gi_end_of. mok_auto. Qed.

End ZOk.

(** At gzio's models, every ceiling. *)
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

Lemma gm_d_init2_okr : forall l s, mok okr_code (fun _ => True) (gm_d_init2 l s).
Proof. intros l s. unfold gm_d_init2, GzModelsRS.gr_d_init2. apply gd_init2_of_ok; alloc_prem. Qed.

Lemma gm_d_end_okr : forall d, mok okr_code (fun _ => True) (gm_d_end d).
Proof. intros d. unfold gm_d_end, GzModelsRS.gr_d_end. apply gd_end_of_ok; alloc_prem. Qed.

Lemma gm_i_init2_okr : mok okr_code (fun _ => True) gm_i_init2.
Proof. unfold gm_i_init2, GzModelsRS.gr_i_init2. apply gi_init2_of_ok; alloc_prem. Qed.

Lemma gm_i_inflate_okr : forall i inb ao, mok okr_code (fun _ => True) (gm_i_inflate i inb ao).
Proof. intros i inb ao. unfold gm_i_inflate, GzModelsRS.gr_i_inflate. apply gi_inflate_of_ok; alloc_prem. Qed.

Lemma gm_i_end_okr : forall i, mok okr_code (fun _ => True) (gm_i_end i).
Proof. intros i. unfold gm_i_end, GzModelsRS.gr_i_end. apply gi_end_of_ok; alloc_prem. Qed.

End Inst.
