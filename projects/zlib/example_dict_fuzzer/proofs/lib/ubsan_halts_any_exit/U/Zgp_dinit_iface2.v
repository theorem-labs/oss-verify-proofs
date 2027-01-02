(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface Zh_kit Z_dview Zp_drep Zp_zrd Zgp_dinit_model2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation MP := (OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M PState).

Definition Z_DEFLATEINIT2_ : Z := 0x16460.

Definition eff_level (lva : Z) : Z := if lva =? -1 then 6 else lva.
Definition eff_wbits (wba : Z) : Z := if wba =? 8 then 9 else wba.

Definition dinit2_L (S As Aw Ap Ah Ab wb ml : Z) : dlay :=
  mkDL S As Aw Ap Ah Ab 0 0 (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition must_mallocP (n : Z) : MP bptr :=
  bind lops (lib_malloc lops n) (fun r => match r with Some p => ret lops p | None => unreachable lops end).

Definition dinit_prog2 (nW nP nH nB : Z) : MP (bptr * bptr * bptr * bptr * bptr) :=
  bind lops (must_mallocP 5968) (fun sp =>
  bind lops (must_mallocP nW) (fun wp =>
  bind lops (must_mallocP nP) (fun pp =>
  bind lops (must_mallocP nH) (fun hp =>
  bind lops (must_mallocP nB) (fun bp =>
  ret lops (sp, wp, pp, hp, bp)))))).

Definition deflateInit2_postG2 (lva wba ml st : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : bptr * bptr * bptr * bptr * bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ exists (As Aw Ap Ah Ab : Z) (G : N -> Z -> Z),
         let L := dinit2_L S As Aw Ap Ah Ab (eff_wbits wba) ml in
         lx_post_env m m' s s' (zd_blocks r L) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
         /\ a0 = wint Z_OK
         /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ DREPq m' L (dinit2G_of G (eff_wbits wba) ml (eff_level lva) st) zsG
         /\ dlay_ceil L.

Definition deflateInit2_stmtG2 (lva wba ml st : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lva -> a2 = wint 8 -> a3 = wint wba -> a4 = wint ml -> a5 = wint st -> a6 = wz A_ZVERSION -> a7 = wz ZS_SIZEOF ->
  implM usegs (dinit_prog2 (2 * Z.shiftl 1 (eff_wbits wba)) (2 * Z.shiftl 1 (eff_wbits wba)) (2 * Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6) * 4)) s
        (deflateInit2_postG2 lva wba ml st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT2_) fc None m (seg_rom usegs)).

End WithCeiling0.
