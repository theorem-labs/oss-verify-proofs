(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 8d57065d008f20bf71bae0219aec8e33 *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.MallocP.RMallocRep
  Asan.MallocP.RMallocTree Asan.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Layout Asan.P.Exit
  Asan.P.Printf_wfile.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition lops : target_ops (M PState) bptr := Target.ops raw_malloc raw_free ps_so set_so_ps.
Notation za := the_zapi.

Definition LX_FUZZ : Z := 0x1686c.
Definition ZH_TEST_DEFLATE : Z := 0x167d0.
Definition ZH_TEST_INFLATE : Z := 0x15ec4.

Definition Z_COMPRESSBOUND : Z := 0x1616c.
Definition Z_DEFLATEINIT_ : Z := 0x1618c.
Definition Z_DEFLATE : Z := 0x19690.
Definition Z_DEFLATEEND : Z := 0x18d64.
Definition Z_INFLATEINIT_ : Z := 0x1d2f8.
Definition Z_INFLATE : Z := 0x20e90.
Definition Z_INFLATEEND : Z := 0x22da8.

Definition R_CALLOC : Z := 0x20ed4.
Definition R_BCMP : Z := 0x281dc.
Definition R_FPRINTF : Z := 0x265f0.
Definition R_FWRITE : Z := 0x2678c.

Definition A_ZVERSION : Z := 0x102ef.
Definition A_FMT_ERR : Z := 0x1030d.
Definition A_N_DEFLATEINIT : Z := 0x102c9.
Definition A_N_DEFLATE1 : Z := 0x10484.
Definition A_N_DEFLATE2 : Z := 0x105fa.
Definition A_N_DEFLATEEND : Z := 0x10326.
Definition A_N_INFLATEINIT : Z := 0x102bd.
Definition A_N_INFLATE : Z := 0x1056f.
Definition A_N_INFLATEEND : Z := 0x10361.
Definition A_BAD_INFLATE : Z := 0x102a6.

Definition LX_GOT_STDERR : Z := 0x2d6f0.
Definition LX_STDERR_PTR : Z := 0x2d6a0.
Definition LX_STDERR_FILE : Z := 0x2e778.
Definition LX_EMPTY : Z := 0x3e9c0.
Definition ZH_STATICS : Z := 0x3e9e0.
Definition ZL_MREPL : Z := 0x3f1d0.

Definition ZL_RELRO_LO : Z := 0x2d550.
Definition ZL_RELRO_HI : Z := 0x2d6b0.

Definition ZL_GOT_LO : Z := 0x2d6b0.
Definition ZL_GOT_HI : Z := 0x2d738.

Definition ZS_SIZEOF : Z := 112.
Definition ZS_PUB : Z := 48.

Definition LX_PRINTF_STACK : Z := 8192.
Definition Z_DEFLATE_STACK : Z := 4096.
Definition Z_DEFLATEINIT_STACK : Z := 256 + RMALLOC_STACK.
Definition Z_DEFLATEEND_STACK : Z := 64 + RFREE_STACK.
Definition Z_INFLATEINIT_STACK : Z := 128 + RMALLOC_STACK.
Definition Z_INFLATE_STACK : Z := 1024 + RMALLOC_STACK.
Definition Z_INFLATEEND_STACK : Z := 64 + RFREE_STACK.
Definition ZH_TEST_STACK : Z := 160 + LX_PRINTF_STACK + 4096.
Definition LX_FUZZ_STACK : Z := 48 + ZH_TEST_STACK.



Definition LXW_ZH : Z * Z := (ZH_STATICS, ZH_STATICS + 16).
Definition LXW_STDERR : Z * Z := (LX_STDERR_FILE, LX_STDERR_FILE + 232).

Fixpoint rin_ivs (X : list (Z * Z)) (a : Z) : Prop :=
  match X with [] => False | iv :: X' => (fst iv <= a < snd iv) \/ rin_ivs X' a end.

Definition lx_client (LB : list block) (SP : Z) (X : list (Z * Z)) (a : Z) : Prop :=
  ~ rin_ivs X a /\ (SP <= a \/ in_block LB a \/ (0x2d000 <= a < 0x40000 /\ ~ ralloc_static a)).








Definition zs_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

Definition wint (rc : Z) : word := wz (rc mod 2^64).

Definition blk5_blocks (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) : list block :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, Ab, z_dpend za); (hp, Ah, z_dhead za); (pp, Ap, z_dprev za); (wp, Aw, z_dwin za); (sp, As, z_dstate za)].

Definition iblocks (w : option bptr) (Aw : Z) (sp : bptr) (As : Z) : list block :=
  match w with Some wp => [(wp, Aw, z_wsize za)] | None => [] end ++ [(sp, As, z_isize za)].


Section Api.

Definition strm_in_frame (sp : word) (S B : Z) : Prop :=
  bv_unsigned sp <= S /\ S + ZS_SIZEOF <= B /\ S mod 8 = 0.











Definition i_wants (comprc : list Z) (is : IS za) (w : option bptr) : bool :=
  i_wants_window za comprc is && (match w with None => true | Some _ => false end).
Definition i_ok (comprc : list Z) (is : IS za) (w r : option bptr) : bool :=
  if i_wants comprc is w then (match r with Some _ => true | None => false end) else true.
Definition i_window (comprc : list Z) (is : IS za) (w r : option bptr) : option bptr :=
  if i_wants comprc is w then r else w.






End Api.


End WithCeiling0.
