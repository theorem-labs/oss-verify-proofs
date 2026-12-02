(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Inflate.
Local Open Scope Z_scope.

Module ZMI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel.Inflate.

(** MRead's [I_RESET_BLK] on the instance: inflateReset keeps the inflate state's blocks, since it never touches
    the window ([IRealS.iblocks] reads the state block and the window's length). *)
Lemma i_reset_blk_inst : forall i, gm_iblocks (gm_i_reset i) = gm_iblocks i.
Proof.
  intros i. unfold gm_iblocks, gm_i_reset, GzModelsRS.gr_iblocks, GzModelsRS.gr_i_reset, IRealS.iblocks,
    IRealS.gi_reset_of.
  destruct i as [x z s w].
  cbv beta iota zeta delta [ZMI.inflateReset ZMI.inflateResetKeep ZMI.auxp].
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

(** The instance's inflate state invariant: the state passes inflateStateCheck. *)
#[global] Instance gm_isinv : ISInv GIS := { isinv i := ZMI.inflateStateCheck (IRealS.ii_x i) = false }.

Lemma init31_check : forall j, ZMI.inflateStateCheck (fst (IRealS.init31 j)) = false.
Proof.
  intros j. unfold IRealS.init31. unfold ZMI.inflateReset. rewrite (IRealS.init31_pre_check j).
  unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact (IRealS.init31_pre_check j)) end.
  reflexivity.
Qed.

(** MRead's [I_RESET_INV] on the instance. *)
Lemma i_reset_inv_inst : forall i : GIS, isinv i -> isinv (gm_i_reset i).
Proof.
  intros [x z s w] H. change (ZMI.inflateStateCheck x = false) in H.
  change (ZMI.inflateStateCheck (IRealS.ii_x (IRealS.gi_reset_of (IRealS.mkIState x z s w))) = false).
  unfold IRealS.gi_reset_of. cbn [IRealS.ii_x IRealS.ii_z].
  unfold ZMI.inflateReset. rewrite H. unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact H) end.
  reflexivity.
Qed.

Section InstK.
Context {CE__ : Ceiling}.

(** MRead's [I_INIT_K] on the instance: inflateInit2 allocates the state block only, and its state passes the
    check. *)
Theorem i_init2_k_rs : forall X F FS, mspec (own_k X F FS) gm_i_init2
  (fun r => match r with
            | inl i => fun s mo => own_k (iblk gm_iblocks i ++ X) F FS s mo /\ isinv i
            | inr _ => own_k X F FS
            end).
Proof.
  intros X F FS. unfold gm_i_init2, GzModelsRS.gr_i_init2, IRealS.gi_init2_of.
  eapply mspec_bind with
    (Q1 := fun r => match r with inl p => own_k (oblk (Some p) ++ X) F FS | inr _ => own_k X F FS end).
  { eapply mspec_bind; [apply g_malloc_spec_k; apply Z.leb_le; reflexivity|].
    intros [p|]; apply mspec_ret; intros s mo H; exact H. }
  intros [p|e].
  - eapply mspec_bind; [apply g_fresh_spec|]. intros j.
    destruct (IRealS.init31 j) as [st zs] eqn:Ej. apply mspec_ret. intros s mo (H & _ & _).
    split; [exact H|].
    change (ZMI.inflateStateCheck st = false).
    pose proof (init31_check j) as C. rewrite Ej in C. exact C.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

(** MRead's [I_END_K] on the instance: on a state that passes the check, inflateEnd frees the window (if inflate
    allocated one) and the state block. *)
Theorem i_end_k_rs : forall X F FS i, isinv i ->
  mspec (own_k (iblk gm_iblocks i ++ X) F FS) (gm_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X F FS [x z p w] H. change (ZMI.inflateStateCheck x = false) in H.
  unfold gm_i_end, GzModelsRS.gr_i_end, IRealS.gi_end_of. cbn [IRealS.ii_x IRealS.ii_s IRealS.ii_w]. rewrite H.
  cbv beta iota.
  destruct w as [pw|].
  - eapply mspec_seq.
    { eapply mspec_pre; [apply (g_free_spec_k (fst p :: X) pw F FS)|].
      intros s mo Hk. eapply own_k_perm; [| exact Hk].
      unfold iblk, gm_iblocks, GzModelsRS.gr_iblocks, IRealS.iblocks, ablk. cbn [map fst app]. apply perm_swap. }
    intros _. eapply mspec_seq; [apply (g_free_spec_k X p F FS)|]. intros _. apply mspec_ret. intros s mo Hk.
    exact Hk.
  - eapply mspec_seq; [apply mspec_ret; intros s mo Hk; exact Hk|]. intros _.
    eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k X p F FS)| intros s mo Hk; exact Hk]|].
    intros _. apply mspec_ret. intros s mo Hk. exact Hk.
Qed.

End InstK.
