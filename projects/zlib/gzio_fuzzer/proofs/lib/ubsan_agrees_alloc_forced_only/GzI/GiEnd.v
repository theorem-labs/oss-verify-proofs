(* SPDX-License-Identifier: MIT *)
(** * GzI.GiEnd — inflateEnd on gzio_fuzzer's image, for a stream inflateInit2(strm, 31) set up and inflate
    never ran on

    On the read paths plain halts reaches (the temp file is always empty), gz_look's magic check never sees two
    bytes, so inflate never runs: the stream gzclose_r hands to inflateEnd is exactly as inflateInit2 left it
    ([GzI.GiInit2.gi2_block_post]).  [gi_state] / [gi_priv] say that (the "light" inflate representation of
    this file; compress_fuzzer's full [IST] (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_irep.v) is needed only once inflate runs).  inflateEnd is byte-identical
    in gzio's link and compress_fuzzer's; these are compress_fuzzer's [iend_to_free] (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_iend.v) (its window = NULL
    arm) and [iend_tail] (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_iend.v), restated over the light cells. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit GiReset2.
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

(** [gi_priv] for an image whose zcalloc / zcfree are at [zc] / [zf]: the ASan image's are, in projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/A/Z_dimgA.v,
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

Definition gi_state (m : mem) (S As : Z) : Prop := gi_stateG psegs m S As.
Definition gi_rep (m : mem) (S As : Z) : Prop := gi_repG psegs Z_ZCALLOC Z_ZCFREE m S As.

(** [ireset_post31] with its 8-byte mode/last cell cut in two (inflateEnd reads mode alone). *)
Definition ireset_post31s (S As : Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 (wz 0); C4 (wz 6); C4 (wz 6); C8 (wz 18446744069414584320); C4 (wz 32768); C4 (wz 0);
   C8 v32; C8 (wz 0); C8 (wz 0); C4 (wz 15); C4 (wz 15); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 v92; C4 v96; C4 v100; C8 (wz (As + 1384)); C8 (wz (As + 1384));
   C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 (wz (As + 1384))].

Lemma ireset_post31_split : forall m S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells psegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells psegs m As (ireset_post31s S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros m S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 H. eapply gi_cells_recast; [exact H| |].
  - unfold ireset_post31s. cbn [cells_wf cell_wf]. repeat split.
  - unfold ireset_post31s, ireset_post31. cbn [cells_bytes cbytes]. rewrite gi_le8_mode_last. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma gi_end_to_free : forall (S As : Z) (jdt jrs : list byte) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m (S + 48) (gi_priv As jdt jrs) ->
  rw_cells psegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  mem_inv psegs m ->
  evt psegs (gie_at_free S lo PC_GIE_RET2 As ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA SPS S63 LO63 As0 As1 SA MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gi_priv, Z_ZCALLOC, Z_ZCFREE in ZQ. apply ireset_post31_split in GA. unfold ireset_post31s in GA.
  unfold GI_INFLATEEND. carve_frame 16%nat STK.
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 4 zs. try (rewrite (swrap32_sub _ 16180) by (try reflexivity; lia)). do 2 zs. br_false.
  do 4 zs.
  zs. br_true. do 3 zs.
  apply evt_done. unfold gie_at_free. do 15 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gi_end_tail : forall (S As : Z) (jdt jrs : list byte) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x60000 <= lo ->
  rw_cells psegs m (S + 48) (gi_priv As jdt jrs) ->
  0 < S -> S + 112 <= lo -> lo < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp); (S + 48, S + 112)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
               /\ exists j, rw_cells psegs m' (S + 48) [CB 64 j])
    (MS (mkR (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GIE_RET2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SPS S63 LO63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S + 48, S + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gi_priv, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_GIE_RET2. do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  destruct (rw_cells_forget psegs _ _ _ ZQ) as (j & Hj). exists j. exact Hj.
Qed.
