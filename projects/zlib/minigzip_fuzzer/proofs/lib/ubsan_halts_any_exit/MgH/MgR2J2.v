(** * MgH.MgR2J2 — R2L's J2 half, R2J2 (Mg3/MgS3J), from             's J2Top/S5SessC [j2_top_s5f_c] (       ,
      2026-11-03; TL 23:24Z item 1)

    [infc_split]: S5EndC's [zr_infc] at any window bits is inflateInit2's pair, then [zr_inf_call].  Stated at a
    variable window so that nothing evaluates inflateInit2 (a copy at the concrete 31 ran past 900 s).
    [r2j2_ok : R2J2]: OUTB (       's MgTG/TdOutB [outb_ok]) gives j2_top_s5f_c's output bound; MG_MAXSIZE (1 MiB) is
    below ZR_MAX_INPUT.  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgWClose MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdOutB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk Inflate Codec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5Top S5EndC S5SessC.
Import ListNotations.
Open Scope Z_scope.

Lemma infc_split : forall fl wb cap enc r,
  S5EndC.zr_infc fl wb cap enc = Some r ->
  exists z s, RI.inflateInit2 RCo.z_fresh RCo.state_fresh wb = Some (z, s) /\ ZRepro.zr_inf_call fl s z enc cap = Some r.
Proof.
  intros fl wb cap enc r H. unfold S5EndC.zr_infc in H.
  destruct (RI.inflateInit2 RCo.z_fresh RCo.state_fresh wb) as [[z s]|]; [| discriminate H].
  exists z, s. split; [reflexivity | exact H].
Qed.

Theorem r2j2_ok : R2J2.
Proof.
  intros Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hmax.
  destruct (outb_ok Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hmax) as [Hout _].
  assert (Hcap : RC.zlen (s5_fed ops) < ZRepro.ZR_MAX_INPUT).
  { unfold MG_MAXSIZE, zlen in Hmax. unfold RC.zlen. unfold ZRepro.ZR_MAX_INPUT. lia. }
  destruct (S5SessC.j2_top_s5f_c Gj lv st ops xe u codes outs Hlv Hst Hok (fin_tail_j2 ops Hft) Hrun Hlast Hcap Hout)
    as ((s' & z' & E) & F4).
  destruct (infc_split _ _ _ _ _ E) as (z & s & EI & EC).
  exists z, s, s', z'. split; [exact EI|]. split; [exact EC | exact F4].
Qed.
