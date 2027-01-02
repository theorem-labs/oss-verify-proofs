(** * Mg3.MgWHok — after every gzwrite the handle holds nothing of the caller's pending (       , minigzip S3,
      2026-11-03)

    [whok g] is        's [MgHarness.wr_handle_ok (Some g)] (MgHarness 01319a26), word for word: pending input is
    in the handle's own buffer ([s_ain = 0] or [SrcIn]) and fits in it.  [whok_shape]: W1's write invariant
    ([MgWWrite.ishape], [MgWWrite.wsrc]) gives it, so every live handle gzwrite returns has it; [whok_ain0]: so does
    a handle with nothing pending (a fresh or failed one). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWWrite.
Import ListNotations.
Open Scope Z_scope.

Definition whok {ptr DS IS} (g : gzst ptr DS IS) : bool :=
  ((s_ain (g_strm g) =? 0) || match s_src (g_strm g) with SrcIn _ => true | _ => false end)
  && ((g_size g =? 0) || (s_ain (g_strm g) =? 0) || (in_off g + s_ain (g_strm g) <=? g_size g)).

Lemma whok_ain0 : forall {ptr DS IS} (g : gzst ptr DS IS), s_ain (g_strm g) = 0 -> whok g = true.
Proof. intros ptr DS IS g E. unfold whok. rewrite E. cbn [Z.eqb orb andb]. destruct (g_size g =? 0); reflexivity. Qed.

Lemma whok_shape : forall (g : gzst gptr GDS GISR), ishape g -> wsrc g -> whok g = true.
Proof.
  intros g (_ & _ & Hsh) Hw. destruct (s_ain (g_strm g) =? 0) eqn:Ea.
  - apply Z.eqb_eq in Ea. exact (whok_ain0 g Ea).
  - apply Z.eqb_neq in Ea. destruct (Hw Ea) as (off & Es). pose proof (Hsh off Es) as Hle.
    unfold whok, in_off. rewrite Es. replace (s_ain (g_strm g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ea).
    replace (off + s_ain (g_strm g) <=? g_size g) with true by (symmetry; apply Z.leb_le; exact Hle).
    cbn [orb andb]. destruct (g_size g =? 0); reflexivity.
Qed.
