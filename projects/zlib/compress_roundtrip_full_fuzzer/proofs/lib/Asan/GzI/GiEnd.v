(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzI.GiEnd — inflateEnd on gzio_fuzzer's image, for a stream inflateInit2(strm, 31) set up and inflate
    never ran on

    On the read paths plain halts reaches (the temp file is always empty), gz_look's magic check never sees two
    bytes, so inflate never runs: the stream gzclose_r hands to inflateEnd is exactly as inflateInit2 left it
    ([GzI.GiInit2.gi2_block_post]).  [gi_state] / [gi_priv] say that (the "light" inflate representation of
    step c4; submission 5's full [P.Z_irep.IST] is needed only once inflate runs).  inflateEnd is byte-identical
    in gzio's link and compress_fuzzer's; these are submission 5's [P.Z_iend.iend_to_free] (its window = NULL
    arm) and [P.Z_iend.iend_tail], restated over the light cells. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiKit Asan.GzI.GiReset2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** The z_stream's private 64 bytes after inflateInit2(strm, 31): msg NULL, state, zalloc / zfree (zcalloc /
    zcfree, plain gzio's addresses), opaque NULL, data_type (and padding) untouched, adler = wrap & 1 = 0,
    reserved untouched. *)
Definition gi_priv (As : Z) (jdt jrs : list byte) : list cell :=
  [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs].

(** [gi_priv] for an image whose zcalloc / zcfree are at [zc] / [zf]: the ASan image's are A.Z_dimgA's
    [ZA_ZCALLOC] / [ZA_ZCFREE], not plain's [Z_ZCALLOC] / [Z_ZCFREE]. *)
Definition gi_privG (zc zf As : Z) (jdt jrs : list byte) : list cell :=
  [C8 (wz 0); C8 (wz As); C8 (wz zc); C8 (wz zf); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs].

(** The inflate state at [As] as inflateInit2(strm, 31) leaves it (the parts inflateReset2 writes), over any segment
    list: the ASan tier states the same cells over asegs ([gi_stateG asegs]); [gi_state] is the plain instance. *)
Definition gi_stateG (segs : list Segment) (m : mem) (S As : Z) : Prop :=
  exists (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (padT : list byte),
    rw_cells segs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)
    /\ rw_cells segs m (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT].

(** The light inflate representation: the stream at [S] holds the state at [As], with the image's zcalloc / zcfree
    in zalloc / zfree.  The ASan tier's is [gi_repG asegs ZA_ZCALLOC ZA_ZCFREE]. *)
Definition gi_repG (segs : list Segment) (zc zf : Z) (m : mem) (S As : Z) : Prop :=
  gi_stateG segs m S As /\ exists jdt jrs, rw_cells segs m (S + 48) (gi_privG zc zf As jdt jrs).


(** [ireset_post31] with its 8-byte mode/last cell cut in two (inflateEnd reads mode alone). *)
Definition ireset_post31s (S As : Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 6); C4 (wz 6); C8 (wz 18446744069414584320); C4 (wz 32768); C4 (wz 0);
   C8 v32; C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 v92; C4 v96; C4 v100; C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 (wz (As + 1384))].



