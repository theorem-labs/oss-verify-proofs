(*         (P2-C, 2026-10-30): the image-free check-update lemmas of J6U/InflGzChk.v (      , E12): UCB_adler, UCB_crc,
   icrc32_upd_range32. Split out of InflGzChkp (which Require Exports this file) so that the header arms' crc32 users
   (InflGzCrcBp, InflGzCom3p, InflGzName3p, InflGzExt3p, InflGzExl4p) do not wait on the CHECK arm's walks and their
   InflA_Check1p / InflA_Check2p / InflGzLenp imports. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun AdlerModel ZChecksum ZChkAdl.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Transparent UPDATE_CHECK_bytes iadler32_upd ZSWAP32 icrc32_upd crc32_model.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma UCB_adler : forall s x bs, is_flags s = 0 -> UPDATE_CHECK_bytes s x bs = iadler32_upd x bs.
Proof. intros s x bs Hf. unfold UPDATE_CHECK_bytes. rewrite Hf. reflexivity. Qed.
Lemma UCB_crc : forall s x bs, is_flags s <> 0 -> UPDATE_CHECK_bytes s x bs = icrc32_upd x bs.
Proof. intros s x bs Hf. unfold UPDATE_CHECK_bytes. rewrite (proj2 (Z.eqb_neq _ _) Hf). reflexivity. Qed.
(** crc32's result is a 32-bit value (InflateInvRun.icrc32_upd_range states 2 ^ 64) *)
Lemma icrc32_upd_range32 : forall c bs, Forall (fun b => 0 <= b < 256) bs -> 0 <= icrc32_upd c bs < 2 ^ 32.
Proof.
  intros c bs Hbs. unfold icrc32_upd, crc32_model.
  assert (H : 0 <= Z.lxor (crc_fold (Z.lxor (wrap32 c) MASK32) bs) MASK32 < 4294967296).
  { apply lxor_mask32_range. apply crc_fold_range.
    - apply lxor_mask32_range. pose proof (wrap32_range c). lia.
    - intros b Hb. rewrite Forall_forall in Hbs. apply Hbs. exact Hb. }
  change (2 ^ 32) with 4294967296. exact H.
Qed.
