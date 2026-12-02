(* SPDX-License-Identifier: MIT *)
(** * GzM.MStream — the stream functions' model facts on the instance

    [MHandle]'s stream facts for the instance's two streams, over the gz layer's allocator ([GzSt.g_malloc],
    [g_free], [g_fresh]):
    - the deflate stream ([GzW.DInstance]): deflateInit2 owns its five blocks on success and frees what it got
      on failure ([d_init2_ok_inst]); deflateEnd frees the five ([d_end_ok_inst]); deflate, deflateReset and any
      deflateParams that only replaces the state keep them ([d_pure_ok_inst]);
    - the light inflate stream ([GzI.IInstance]): inflateInit2 owns the state block, inflateEnd frees it
      ([i_init2_ok_inst], [i_end_ok_inst]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ms_perm5 : forall {A} (a b c d e : A) X, Permutation (e :: d :: c :: b :: a :: X) (a :: b :: c :: d :: e :: X).
Proof.
  intros A a b c d e X.
  change (e :: d :: c :: b :: a :: X) with ([e; d; c; b; a] ++ X).
  change (a :: b :: c :: d :: e :: X) with ([a; b; c; d; e] ++ X).
  apply Permutation_app_tail. exact (Permutation_sym (Permutation_rev [a; b; c; d; e])).
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** The allocator, with the block (if any) as [oblk] counts it. *)
Lemma g_malloc_spec_o : forall X n, 0 <= n -> mspec (own_g X) (g_malloc n) (fun r => own_g (oblk r ++ X)).
Proof.
  intros X n Hn. eapply mspec_post; [exact (g_malloc_spec X n Hn)|].
  intros [p|] s mo H; [exact (proj1 H)| exact H].
Qed.

Lemma ms_ofree_spec : forall X r, mspec (own_g (oblk r ++ X)) (DInstance.ofree g_free r) (fun _ => own_g X).
Proof.
  intros X [p|]; unfold DInstance.ofree.
  - exact (g_free_spec X p).
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Lemma ms_ofresh_spec : forall (P : @assn GSt) r n, mspec P (DInstance.ofresh g_fresh r n) (fun _ => P).
Proof.
  intros P [p|] n; unfold DInstance.ofresh.
  - eapply mspec_post; [apply g_fresh_spec|]. intros a s mo H. exact (proj1 H).
  - apply mspec_ret. auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* The deflate stream                                                        *)
(* ------------------------------------------------------------------------- *)

Theorem d_init2_ok_inst : d_init2_ok (@DInstance.dblocks gptr) (DInstance.gd_init2_of g_malloc g_free g_fresh).
Proof.
  intros X lv st. unfold DInstance.gd_init2_of. cbv zeta.
  apply mspec_if; intros _; [apply mspec_ret; intros s mo H; exact H|].
  eapply mspec_bind; [apply g_malloc_spec_o; lia|]. intros [p0|]; cbn beta iota;
    [| apply mspec_ret; intros s mo H; exact H].
  eapply mspec_seq with (R := own_g (oblk (Some p0) ++ X)).
  { eapply mspec_post; [apply g_fresh_spec|]. intros a s mo H. exact (proj1 H). }
  intros j0.
  eapply mspec_bind; [apply g_malloc_spec_o; lia|]. intros rw.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jw.
  eapply mspec_bind; [apply g_malloc_spec_o; lia|]. intros rp.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jp.
  eapply mspec_bind; [apply g_malloc_spec_o; lia|]. intros rh.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jh.
  eapply mspec_bind; [apply g_malloc_spec_o; lia|]. intros rb.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jb.
  destruct rw as [pw|], rp as [pp|], rh as [ph|], rb as [pb|]; cbn beta iota.
  1: { apply mspec_ret. intros s mo H. cbn beta iota. eapply own_g_perm; [| exact H].
       unfold dblk, ablk, DInstance.dblocks, oblk. cbn [map app fst DInstance.dd_s DInstance.dd_w DInstance.dd_p
       DInstance.dd_h DInstance.dd_b]. apply ms_perm5. }
  all: eapply mspec_seq; [apply ms_ofree_spec|]; intros _;
       eapply mspec_seq; [apply ms_ofree_spec|]; intros _;
       eapply mspec_seq; [apply ms_ofree_spec|]; intros _;
       eapply mspec_seq; [apply ms_ofree_spec|]; intros _;
       eapply mspec_seq; [apply (g_free_spec X p0)|]; intros _;
       apply mspec_ret; intros s mo H; exact H.
Qed.

Theorem d_end_ok_inst : d_end_ok (@DInstance.dblocks gptr) (DInstance.gd_end_of g_free).
Proof.
  intros X d. unfold DInstance.gd_end_of.
  apply (mspec_pre _ (own_g (fst (DInstance.dd_b d) :: fst (DInstance.dd_h d) :: fst (DInstance.dd_p d)
                             :: fst (DInstance.dd_w d) :: fst (DInstance.dd_s d) :: X))).
  2: { intros s mo H. eapply own_g_perm; [| exact H]. unfold dblk, ablk, DInstance.dblocks. cbn [map app fst].
       apply Permutation_sym, ms_perm5. }
  eapply mspec_seq; [apply (g_free_spec _ (DInstance.dd_b d))|]; intros _.
  eapply mspec_seq; [apply (g_free_spec _ (DInstance.dd_h d))|]; intros _.
  eapply mspec_seq; [apply (g_free_spec _ (DInstance.dd_p d))|]; intros _.
  eapply mspec_seq; [apply (g_free_spec _ (DInstance.dd_w d))|]; intros _.
  eapply mspec_seq; [apply (g_free_spec _ (DInstance.dd_s d))|]; intros _.
  apply mspec_ret. intros s mo H. exact H.
Qed.

(** A new deflate state in the same blocks. *)
Lemma dblk_set_dx : forall (d : DInstance.dstate gptr) x,
  dblk (@DInstance.dblocks gptr) (DInstance.set_dx d x) = dblk (@DInstance.dblocks gptr) d.
Proof. reflexivity. Qed.

Theorem d_pure_ok_inst : forall params,
  (forall d ao lv st, exists x, fst (fst (params d ao lv st)) = DInstance.set_dx d x) ->
  d_pure_ok (@DInstance.dblocks gptr) DInstance.gd_deflate_of DInstance.gd_reset_of params.
Proof.
  intros params HP. split; [| split].
  - intros d inb ao fl. unfold DInstance.gd_deflate_of. cbv zeta.
    match goal with |- context [Deflate.deflate_core ?a ?b] => destruct (Deflate.deflate_core a b) as [x1 rc] end.
    reflexivity.
  - intros d. reflexivity.
  - intros d ao lv st. destruct (HP d ao lv st) as [x E]. rewrite E. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The light inflate stream                                                  *)
(* ------------------------------------------------------------------------- *)

Theorem i_init2_ok_inst : i_init2_ok (@IInstance.iblocks gptr) (IInstance.gi_init2_of g_malloc).
Proof.
  intros X. unfold IInstance.gi_init2_of.
  eapply mspec_bind; [apply g_malloc_spec_o; unfold IInstance.GI_STATE_SIZE; lia|].
  intros [p|]; apply mspec_ret; intros s mo H; exact H.
Qed.

Theorem i_end_ok_inst : i_end_ok (@IInstance.iblocks gptr) (IInstance.gi_end_of g_free).
Proof.
  intros X i. unfold IInstance.gi_end_of.
  eapply mspec_seq; [apply (g_free_spec X i)|]. intros _. apply mspec_ret. intros s mo H. exact H.
Qed.

End WithCeiling.
