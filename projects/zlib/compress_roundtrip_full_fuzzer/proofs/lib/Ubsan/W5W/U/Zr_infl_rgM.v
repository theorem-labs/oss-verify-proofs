(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                     md5                                  by                    (module paths to W5W / W5V / W5U, RtImageU, heap floor        , allocator words         /        ), then by hand where marked [U]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                     md5                                 ; copied, then N4's window size by hand; module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* unit-d            (W6 restate,          ): copy of                     md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (1 refs); flush bound 0..4 -> 0..6 (2). *)
(* unit-d            (the next_in = NULL case,          ): the input's premise also admits next_in = 0 with no
   input (P = 0 /\ zlength inp = 0); Zr_inflate_top_rgM walks that case through Zg_infl_pro0. *)
(* unit-d            (          s1, the inflate totals lift): Zr_infl_rg.inflate_stmtGR_P WITHOUT the two total
   bounds (total_in + |inp| < 2^64, total_out + aout < 2^63): the stream totals are only 64-bit values, which W5's
   model and the C keep mod 2^64. Same posts (Zr_infl_rg.inflate_postGR_P). NEW file. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness
  ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_fl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section Api.
Variable R : zreps.

(** inflate(strm, fl) on a stream, 0 <= fl <= 6, in region form, at ANY stream totals (64-bit values) *)
Definition inflate_stmtGR_PM : Prop :=
  forall (fl : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S P Q : Z) (inp old : list Z) (is : istream) (aout : Z)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  0 <= fl <= 6 ->
  lx_env m s (iblk_list w Aw (i_wsz is) sp_ As) LB sp tp B lo errv canary ->   (* [RG] N4 *)
  rw_cells psegs m S (zs_pub P (zlength inp) (i_total_in the_zapi is) Q aout (i_total_out the_zapi is) p1 p2) ->
  zr_i R m S (iblk_list w Aw (i_wsz is) sp_ As) is ->
  (P = 0 /\ zlength inp = 0 \/ exists b, In b LB /\ blk_addr b <= P /\ P + zlength inp <= blk_addr b + blk_size b) ->
  u8ro psegs m P (av8 (arr_of_list inp) (arr_len (arr_of_list inp))) -> Forall (fun c => 0 <= c < 256) inp ->
  (exists b, In b LB /\ blk_addr b <= Q /\ Q + aout <= blk_addr b + blk_size b) ->
  u8arr psegs m Q (to_bytes old) -> zlength old = aout ->
  0 <= i_total_in the_zapi is -> i_total_in the_zapi is < 2^64 -> zlength inp < 2^31 -> 0 <= aout < 2^31 ->
  0 <= i_total_out the_zapi is -> i_total_out the_zapi is < 2^64 ->
  (Q + aout <= P \/ P + zlength inp <= Q) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz fl ->
  Monad.implM psegs (if i_wantsP fl inp is aout w then infl_allocN (i_wszP fl inp is aout) else Monad.mret None) s   (* [RG] N4 *)
        (inflate_postGR_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S P Q inp old is aout w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom psegs)).
End Api.
End WithCeiling0.
