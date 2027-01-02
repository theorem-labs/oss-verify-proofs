(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Dictionary.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface Zg_zlib_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZInflDict.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Definition ZD_ISETDICT : Z := 0x21f90.
Definition ZD_ISD_RA_ADL0 : Z := 0x2205c.
Definition ZD_ISD_RA_ADL1 : Z := 0x22068.
Definition ZD_ISD_RA_UPDW : Z := 0x2209c.

Definition Z_ISETDICT_STACK : Z := 128 + RMALLOC_STACK.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.

Definition isd_wants (is : IS za) (dict : list Z) (w : option bptr) : bool :=
  zi_setdict_asks is dict && (match w with None => true | Some _ => false end).
Definition isd_ok (is : IS za) (dict : list Z) (w r : option bptr) : bool :=
  if isd_wants is dict w then (match r with Some _ => true | None => false end) else true.
Definition isd_window (is : IS za) (dict : list Z) (w r : option bptr) : option bptr :=
  if isd_wants is dict w then r else w.

Section Api.
Variable R : zreps.

Definition inflateSetDictionary_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (dict : list Z) (is : IS za)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte)
    (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' Aw',
    let '(is', rc) := zi_setdict is dict (isd_ok is dict w r) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' (iblocks (isd_window is dict w r) Aw' sp_ As) LB sp tp B lo canary [] fc'
    /\ (w <> None -> Aw' = Aw)
    /\ a0 = wint rc
    /\ Dictionary.install (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1 p2))
             (Private.direct in_block (zr_i R) usegs (zr_i_frame R) S (iblocks (isd_window is dict w r) Aw' sp_ As) is') m' ni ai ti no ao to.

Definition isd_chk (is : IS za) : Prop := is_mode (iz_s is) = DICT -> 0 <= is_check (iz_s is) < 2 ^ 32.

Definition inflateSetDictionary_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S D : Z) (dict : list Z) (is : IS za)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is -> isd_chk is ->
  bytes_at usegs m D (to_bytes dict) -> Forall (fun c => 0 <= c < 256) dict -> zlength dict < 2^31 -> 0 < D ->
  (exists b, In b LB /\ blk_addr b <= D /\ D + zlength dict <= blk_addr b + blk_size b) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_ISETDICT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz D -> a2 = wz (zlength dict) ->
  implM usegs (if isd_wants is dict w then lib_malloc lops (z_wsize za) else ret lops None) s
        (inflateSetDictionary_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S dict is w Aw sp_ As ni ai ti no ao to p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZD_ISETDICT) fc None m (seg_rom usegs)).
End Api.
End WithCeiling0.
