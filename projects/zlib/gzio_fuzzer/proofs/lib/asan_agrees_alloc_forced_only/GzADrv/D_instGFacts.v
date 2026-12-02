(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
(* GzModels' inflate is GzI/IRealS's (GzModelsRS), so GIEND is IRealS's inflateEnd *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzDEndA GzDRstA GzDeflA GzDInitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require WA_DInit2m.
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
Lemma gm_dtin : gm_d_tin = GzDeflA.d_tinA (DS := GDS) gdx.
Proof. reflexivity. Qed.

Lemma gm_dtout : gm_d_tout = GzDeflA.d_toutA (DS := GDS) gdx.
Proof. reflexivity. Qed.

(** deflateInit2's state carries no deflate credit. *)
Lemma gm_phi_init : forall G lv st a b c e f,
  (3 * GzDeflA.WcA (gdx (gmk (WA_DInit2m.dinitG2_of G lv st) a b c e f)) + 16382) / 16383 <= 0.
Proof. intros. apply Z.leb_le. reflexivity. Qed.

(** The equivalence form: these six lemmas, as in the 1.3.1 ASan equivalence proof. The halting form adds a Section Facts (gm_gend .. gm_ginit over D_instG's record), which no file of the equivalence proof uses, and whose gm_ginit does not hold by reflexivity against the 1.4
    GzModels deflateInit2. *)

