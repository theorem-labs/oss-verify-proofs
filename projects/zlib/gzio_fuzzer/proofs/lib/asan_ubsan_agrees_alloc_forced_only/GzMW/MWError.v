(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWError — gz_error on the instance (gzio model side, D, for both halves)

    [GzOps.gz_error g err msg] frees the handle's old message (none is ever kept with Z_MEM_ERROR: [msg_ok]),
    sets [err] (clearing x.have unless Z_OK / Z_BUF_ERROR), and for a message other than Z_MEM_ERROR's allocates
    "path: msg", turning the error into Z_MEM_ERROR if that allocation fails.  [mw_gz_error]: over
    [GzM.MOwn.own_g] of the handle's blocks ([GzM.MHandle.hblk]), the result is [gz_error_res g err msg q] for the
    allocation's outcome [q], and [own_g] holds of its blocks: the old message's block is gone, the new one's
    owned.  Nothing reaches [unr]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** A block in the middle of a handle's list, moved to the front. *)
Lemma mw_perm_mid : forall {A} (a s pth : A) (B Zs Y : list A),
  Permutation ((s :: B ++ pth :: a :: Zs) ++ Y) (a :: (s :: B ++ pth :: Zs) ++ Y).
Proof.
  intros A a s pth B Zs Y. cbn [app]. apply Permutation_sym.
  eapply perm_trans; [apply perm_swap|]. apply perm_skip. rewrite <- !app_assoc. cbn [app].
  change (pth :: a :: Zs ++ Y) with ([pth] ++ a :: Zs ++ Y). rewrite app_assoc.
  change (pth :: Zs ++ Y) with ([pth] ++ Zs ++ Y). rewrite app_assoc. apply Permutation_middle.
Qed.

Section Error.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).

(** gz_error's result, given what the message's allocation returned. *)
Definition gz_error_res (g : G) (err : Z) (msg : option (list Z)) (q : option gptr) : G :=
  let g1 := match g_msg g with Some _ => set_msg None g | None => g end in
  (* 1.4 (O5): a fatal error no longer clears x.have *)
  let g3 := set_err err g1 in
  match msg with
  | None => g3
  | Some m =>
      if err =? Z_MEM_ERROR then g3
      else match q with
           | None => set_err Z_MEM_ERROR g3
           | Some p => set_msg (Some (p, snd (g_path g3) ++ [58; 32] ++ m)) g3
           end
  end.

Lemma hblk_set_err : forall (g : G) e, hblk (Some (set_err e g)) = hblk (Some g).
Proof. intros g e. apply hblk_same. repeat split. Qed.

Lemma hblk_set_have : forall (g : G) v, hblk (Some (set_have v g)) = hblk (Some g).
Proof. intros g v. apply hblk_same. repeat split. Qed.

(** The message's block, moved to the front of the handle's. *)
Lemma hblk_msg_perm : forall (g : G) (p : gptr) (bs : list Z) (Y : list bptr),
  g_msg g = Some (p, bs) ->
  Permutation (hblk (Some g) ++ Y) (fst p :: hblk (Some (set_msg None g)) ++ Y).
Proof.
  intros g p bs Y E. rewrite !hblk_eq. cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm].
  rewrite E. cbn [option_map oblk app]. apply mw_perm_mid.
Qed.

Lemma mw_gz_error : forall (Y : list bptr) (g : G) (err : Z) (msg : option (list Z)) (R : GSt -> Prop),
  ghost_only R -> msg_ok g ->
  mspec (fun s mo => own_g (hblk (Some g) ++ Y) s mo /\ R s) (gz_error gops g err msg)
        (fun g' s mo => ((exists q, g' = gz_error_res g err msg q) /\ own_g (hblk (Some g') ++ Y) s mo) /\ R s).
Proof.
  intros Y g err msg R HR Hmsg. unfold gz_error. cbn [gbind gret gzops gfree gmalloc].
  set (g1 := match g_msg g with Some _ => set_msg None g | None => g end).
  eapply mspec_bind with (Q1 := fun g1' s mo => g1' = g1 /\ own_g (hblk (Some g1) ++ Y) s mo /\ R s).
  { unfold g1. destruct (g_msg g) as [[p bs]|] eqn:Em.
    - assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; rewrite (Hmsg E) in Em; discriminate).
      replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hne).
      eapply mspec_bind.
      { eapply mspec_pre; [apply (g_free_spec_R (hblk (Some (set_msg None g)) ++ Y) p R HR)|].
        intros s mo [Ho Hr]. split; [eapply own_g_perm; [apply (hblk_msg_perm g p bs Y Em) | exact Ho] | exact Hr]. }
      intros u. apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]].
    - apply mspec_ret. intros s mo [Ho Hr]. split; [reflexivity | split; [exact Ho | exact Hr]]. }
  intros g1' . apply mspec_pointwise. intros s1 mo1 [-> [Ho1 Hr1]]. fold g1.
  set (g3 := set_err err g1).
  assert (Hb3 : hblk (Some g3) = hblk (Some g1)).
  { unfold g3. rewrite hblk_set_err. reflexivity. }
  destruct msg as [m|].
  2:{ apply mspec_ret. intros s mo [-> ->]. split; [|exact Hr1]. split; [exists None; reflexivity|]. rewrite Hb3.
      exact Ho1. }
  destruct (Z.eqb_spec err Z_MEM_ERROR) as [Em|Nm].
  { apply mspec_ret. intros s mo [-> ->]. split; [|exact Hr1].
    split; [exists None; unfold gz_error_res; rewrite (proj2 (Z.eqb_eq _ _) Em); reflexivity|]. rewrite Hb3.
    exact Ho1. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_malloc_spec_R (hblk (Some g3) ++ Y)
                                (zlen (snd (g_path g3)) + zlen m + 3) R HR); unfold zlen; lia|].
    intros s mo [-> ->]. rewrite Hb3. split; [exact Ho1 | exact Hr1]. }
  intros [q|]; apply mspec_ret.
  - intros s mo [[Ho _] Hr]. split; [|exact Hr]. split.
    + exists (Some q). unfold gz_error_res. replace (err =? Z_MEM_ERROR) with false
        by (symmetry; apply Z.eqb_neq; exact Nm). reflexivity.
    + eapply own_g_perm; [| exact Ho].
      assert (Eg3 : g_msg g3 = None).
      { unfold g3, g1. destruct (g_msg g) eqn:E; cbn; first [reflexivity | exact E]. }
      rewrite !hblk_eq. cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm]. rewrite Eg3.
      cbn [option_map oblk app fst]. apply Permutation_sym, mw_perm_mid.
  - intros s mo [Ho Hr]. split; [|exact Hr]. split.
    + exists None. unfold gz_error_res. replace (err =? Z_MEM_ERROR) with false
        by (symmetry; apply Z.eqb_neq; exact Nm). reflexivity.
    + rewrite hblk_set_err. exact Ho.
Qed.

(** What gz_error keeps: every field but [err], [msg] and x.have (cleared or kept). *)
Definition ger_keep (g g' : G) : Prop :=
  g_self g' = g_self g /\ x_next (g_x g') = x_next (g_x g) /\ x_pos (g_x g') = x_pos (g_x g)
  /\ (x_have (g_x g') = x_have (g_x g) \/ x_have (g_x g') = 0)
  /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_size g' = g_size g
  /\ g_want g' = g_want g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_direct g' = g_direct g /\ g_how g' = g_how g /\ g_start g' = g_start g /\ g_eof g' = g_eof g
  /\ g_past g' = g_past g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g /\ g_reset g' = g_reset g
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g /\ g_strm g' = g_strm g.

Lemma ger_keep_res : forall (g : G) err msg q, ger_keep g (gz_error_res g err msg q).
Proof.
  intros g err msg q. unfold gz_error_res.
  destruct (g_msg g) as [[p bs]|]; destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR));
    destruct msg as [m|]; try destruct (err =? Z_MEM_ERROR); try destruct q as [q|];
    unfold ger_keep; cbn; repeat split; auto.
Qed.

(** Its error: the one asked for, or Z_MEM_ERROR; and it keeps no message with Z_MEM_ERROR. *)
Lemma ger_err : forall (g : G) err msg q,
  (g_err (gz_error_res g err msg q) = err \/ g_err (gz_error_res g err msg q) = Z_MEM_ERROR)
  /\ msg_ok (gz_error_res g err msg q).
Proof.
  intros g err msg q. unfold gz_error_res, msg_ok. cbv zeta.
  assert (M1 : g_msg (match g_msg g with Some _ => set_msg None g | None => g end) = None)
    by (destruct (g_msg g) eqn:E; [reflexivity | exact E]).
  remember (match g_msg g with Some _ => set_msg None g | None => g end) as g1 eqn:Eg1. clear Eg1.
  (* 1.4 (O5): no x.have step between the message-free handle and the error *)
  pose proof M1 as M2.
  destruct msg as [m|].
  - destruct (Z.eqb_spec err Z_MEM_ERROR) as [Em|Em].
    + cbn. split; [left; reflexivity | intros _; exact M2].
    + destruct q as [p|]; cbn.
      * split; [left; reflexivity | intros E; exfalso; exact (Em E)].
      * split; [right; reflexivity | intros _; exact M2].
  - cbn. split; [left; reflexivity | intros _; exact M2].
Qed.

End Error.
