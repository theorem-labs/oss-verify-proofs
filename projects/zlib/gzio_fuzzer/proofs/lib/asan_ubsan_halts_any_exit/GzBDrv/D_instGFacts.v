(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
(* GzModels' inflate is GzI/IRealS's (GzModelsRS), so GIEND is IRealS's inflateEnd *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require GzDEndB GzDRstB GzDeflB GzDInitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzWA Require WA_DInit2m.
Local Open Scope Z_scope.

(** The instance's projections of E0's deflate record. *)
Local Notation gdx := (@DInstance.dd_x gptr).
Local Notation gds := (@DInstance.dd_s gptr).
Local Notation gdw := (@DInstance.dd_w gptr).
Local Notation gdp := (@DInstance.dd_p gptr).
Local Notation gdh := (@DInstance.dd_h gptr).
Local Notation gdb := (@DInstance.dd_b gptr).
Local Notation gsdx := (@DInstance.set_dx gptr).
Local Notation gmk := (@DInstance.mkDState gptr).

(** The stream record: [set_dx] replaces the model state and keeps the five pointers. *)
Lemma gm_dx_sdx : forall (d : GDS) x, gdx (gsdx d x) = x.
Proof. intros d x. reflexivity. Qed.

Lemma gm_ptr_sdx : forall (d : GDS) x, gds (gsdx d x) = gds d /\ gdw (gsdx d x) = gdw d /\ gdp (gsdx d x) = gdp d
  /\ gdh (gsdx d x) = gdh d /\ gdb (gsdx d x) = gdb d.
Proof. intros d x. repeat split. Qed.

(** The constructor. *)
Lemma gm_mk : forall x a b c e f, gdx (gmk x a b c e f) = x /\ gds (gmk x a b c e f) = a /\ gdw (gmk x a b c e f) = b
  /\ gdp (gmk x a b c e f) = c /\ gdh (gmk x a b c e f) = e /\ gdb (gmk x a b c e f) = f.
Proof. intros. repeat split. Qed.

(** The totals. *)
Lemma gm_dtin : gm_d_tin = GzDeflB.d_tinA (DS := GDS) gdx.
Proof. reflexivity. Qed.

Lemma gm_dtout : gm_d_tout = GzDeflB.d_toutA (DS := GDS) gdx.
Proof. reflexivity. Qed.

(** deflateInit2's state carries no deflate credit. *)
Lemma gm_phi_init : forall G lv st a b c e f,
  (3 * GzDeflB.WcA (gdx (gmk (WA_DInit2m.dinitG2_of G lv st) a b c e f)) + 16382) / 16383 <= 0.
Proof. intros. apply Z.leb_le. reflexivity. Qed.

Section Facts.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(** D_instG's record. *)
Local Notation gops := (gzops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                               gm_i_inflate gm_i_reset gm_i_end).

(** GZCLOSE's deflateEnd: DInstance's [gd_end_of] frees the same five blocks in the same order. *)
Lemma gm_gend : forall d, gd_end gops d = GzDEndB.gd_end_ofA gdx gds gdw gdp gdh gdb gops d.
Proof. intros d. reflexivity. Qed.

(** GZCLOSE's inflateEnd (zlib 1.4: IRealS's, the window if any, then the state). *)
Lemma gm_giend : forall i, gi_end gops i = IRealS.gi_end_of (gfree gops) i.
Proof. intros i. reflexivity. Qed.

(** inflateInit2 (zlib 1.4: IRealS's, the state's malloc then GzSt's fresh pick; GzIB/IA_Bridge14S's GINIT). *)
Lemma gm_giinit : gi_init2 gops = IRealS.gi_init2_of (gmalloc gops) g_fresh.
Proof. reflexivity. Qed.

(** deflateReset and deflate. *)
Lemma gm_greset : forall d, gd_reset gops d = GzDRstB.gd_reset_ofA gdx gsdx d.
Proof. intros d. reflexivity. Qed.

Lemma gm_gdefl : forall d inb ao flush, gd_deflate gops d inb ao flush = GzDeflB.gd_deflate_ofA gdx gsdx d inb ao flush.
Proof. intros d inb ao flush. reflexivity. Qed.

(** GzDP/DP_Bridge's [gd_params_of], the same text. *)
Lemma gm_gparams : forall d ao level strategy,
  gd_params gops d ao level strategy = GzDeflB.gd_params_ofA gdx gsdx d ao level strategy.
Proof. intros d ao level strategy. reflexivity. Qed.

(** deflateInit2. *)
Lemma gm_ginit : forall level strategy, gd_init2 gops level strategy = GzDInitB.gd_init2_ofA gmk level strategy.
Proof. intros level strategy. reflexivity. Qed.

End Facts.
