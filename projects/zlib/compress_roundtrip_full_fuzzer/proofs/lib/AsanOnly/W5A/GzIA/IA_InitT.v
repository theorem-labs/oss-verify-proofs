(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzIA/IA_InitT.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta f8a40c538c21b550a6e64d5a4923c68e *)
(* ASan 1.4 (B) edition (            ,           ;           s8a,        s4,        s1): not ported: ii_post31,
   ii_tail31, ii_w3, inflateInit2_proofL (gzio's inflateInit2_ post / return / theorem at the 1.3.1 layout; no citer
   at 1.4; the 1.3.1 text keeps them).  The round trip's 1.4 return is GzIA/IA_InitR(F)'s ii_w3R.  Kept: the helpers
   ii_cells_recast, ii_zeros16, ii_split24, ii_fresh_nclient, the ii_le8_* byte facts, and the statement
   inflateInit2_cpsL (Section StmtI, unproved at 1.4: no citer). *)
(** * GzIA.IA_InitT: inflateInit2_(strm, 31, "1.3.1", 112) on gzio_fuzzer's ASan image, the theorem (gzio P2a)

    [inflateInit2_proofL : inflateInit2_cpsL RT]: gz_look's call of inflateInit2_ (       ), the stream inside a live
    chunk [(Sg, ng)] (gzio's gz_state), returns Z_OK with one fresh live chunk A (the 7160-byte inflate state,
    [mcost 7160] credits) and the light inflate representation [gi_repG asegs ZA_ZCALLOC ZA_ZCFREE] of the stream at
    A; of the client's memory only the stream's 112 bytes change.  The pieces: IA_Init's [ii_w1] (to malloc),
    malloc's contract, [ii_w2] (to inflateReset), IA_Reset's [ir_w1] (to __asan_memset), memset's contract, [ir_w2]
    (inflateReset's return) and [ii_w3] here (inflateInit2_'s return). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiReset2.
(*         c13i1 (      ): the base GzI.GiEnd, not the mover's W5A copy (see IA_End) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzWA.WA_DInit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Reset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

(** [GiKit.gi_cells_recast] over any segment list (IA_End's [ia_cells_recast]; IA_End is not imported: its
    [ia_saved] is inflateEnd's frame) *)
Lemma ii_cells_recast : forall segs (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** the memset's 16 zero bytes as two zero words (A.Z_dresetA2's [zeros16_cells]) *)
Lemma ii_zeros16 : forall (m : mem) A, bytes_at asegs m A (repeat (Z_to_bv 8 0) (Z.to_nat 16)) -> wr_at asegs m A 16 ->
  rw_cells asegs m A [C8 (wz 0); C8 (wz 0)].
Proof.
  intros m A B W. apply (ii_cells_recast asegs m A [CB 16 (repeat (Z_to_bv 8 0) 16)]).
  - split; [split; [cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact B]| cbn [cells_size csize]; exact W].
  - cbn. repeat split; reflexivity.
  - vm_compute. reflexivity.
Qed.

(** the stream's last 24 bytes cut at adler *)
Lemma ii_split24 : forall (m : mem) S pre jrest, rw_cells asegs m S (pre ++ [CB 24 jrest]) ->
  exists jdt jad jrs, rw_cells asegs m S (pre ++ [CB 8 jdt; CB 8 jad; CB 8 jrs]).
Proof.
  intros m S pre jrest H. apply (rw_cells_split_CB asegs m S pre 24 jrest [] [8; 8; 8]%nat) in H; [| reflexivity].
  cbn [mk_CB_cells app] in H. do 3 eexists. exact H.
Qed.

(** the ASan code's int cells merged into GzI.GiReset2's [ireset_post31] (mode / last, flags / dmax, whave / wnext,
    and every zero word) and its tail (sane / back) *)
(* the bytes agree by value; their well-formedness proofs follow the computation that made them *)
Local Ltac ii_bytes_eq := vm_compute; repeat (first [ reflexivity | apply (f_equal2 (@cons _)) ]); apply bv_eq; reflexivity.
Lemma ii_le8_mode : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0). Proof. ii_bytes_eq. Qed.
Lemma ii_le8_flags : le8 (wz 140741783322623) = le4 (wz (-1)) ++ le4 (wz 32768). Proof. ii_bytes_eq. Qed.
Lemma ii_le8_zero : le8 (wz 0) = le4 (wz 0) ++ le4 (wz 0). Proof. ii_bytes_eq. Qed.
Lemma ii_le8_sane : le8 (wz 18446744069414584321) = le4 (wz 1) ++ le4 (wz (-1)). Proof. ii_bytes_eq. Qed.

(** from inflateReset's return (Z_OK): inflateInit2_ returns it *)
Section StmtI.
Variable RT : rt_sig.

(** inflateInit2_(strm, 31, "1.3.1", 112) on a stream inside the live chunk [(Sg, ng)], zalloc / zfree / opaque NULL:
    Z_OK, the state chunk A at the head of the runtime's live list, the light representation at A *)
Definition inflateInit2_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S Sg ng : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz 31 -> a2 = wz IA_ZVERSION -> a3 = wz 112 -> tp = wz TP_A ->
  rw_cells asegs m S (ia_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  ro_cells asegs m IA_ZVERSION [C1 (Z_to_bv 8 49)] -> acc asegs m IA_ZVERSION 1 ->
  In (Sg, ng) (rt_live RT Σ) -> Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost 7160 <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 160 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IA_INFLATE_INIT2 m)))
    (fun c => exists (Σ' : rts RT) (A : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ gi_repG asegs ZA_ZCALLOC ZA_ZCFREE m' S A) c
       /\ rt_live RT Σ' = (A, 7160) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ - mcost 7160 /\ 0 < A /\ A mod 16 = 0 /\ A + 7160 < USTACK_TOP).
End StmtI.

Section IINITT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MAL : malloc_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac unf := unfold STACK_WIN, USTACK_TOP, RT_STACK in *.

(** WA_DInit2c's [fresh_chunk_nclient] *)
Lemma ii_fresh_nclient : forall Σ1 (m : mem) A n live sp a,
  ART RT Σ1 m -> rt_live RT Σ1 = (A, n) :: live -> A + n <= sp ->
  aclient live (rt_frames RT Σ1) sp a -> ~ (A <= a < A + n).
Proof using AF.
  intros Σ1 m A n live sp a HA LV LE H. assert (INA : In (A, n) (rt_live RT Σ1)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ1 m A n HA INA) as (R0 & R1 & R2).
  destruct H as [H|[H|[H|[H|H]]]].
  - lia.
  - pose proof (client_static_range a H). lia.
  - destruct H as (p & k & Hin & Hx). pose proof (af_live_disj RT AF Σ1 m A n p k [] live HA LV Hin). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ1 m f k HA Hin) as (_ & _ & _ & FL). pose proof (FL A n INA). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (proj1 (af_fshadow_apart RT AF Σ1 m f k HA Hin) A n INA). lia.
Qed.

End IINITT.
