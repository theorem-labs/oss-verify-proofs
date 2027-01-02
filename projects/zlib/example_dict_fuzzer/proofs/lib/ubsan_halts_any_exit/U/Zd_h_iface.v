(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; some files that nothing here uses are no longer loaded; what one of
   these exported is loaded by its own name; a comment that says nothing about the proof is taken out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Buffers Segment Dictionary.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.FP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_stdio_iface Zlib_iface Zg_zlib_iface Zg_zlib_ifaceN Zd_iface_infl.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import ubsan_halts_any_exit.U.Stdio_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi the_zapiD.

Definition ZDH_TEST_DEFLATE : Z := 0x16020.
Definition ZDH_TEST_INFLATE : Z := 0x16244.
Definition ZDH_FUZZ : Z := 0x163ec.
Definition ZD_DEFLATEINIT2 : Z := 0x16460.
Definition ZD_DSETDICT : Z := 0x16a60.
Definition ZD_DBOUND : Z := 0x187a0.
Definition ZDH_STATICS : Z := 0x3dac0.
Definition ZDH_MAX : Z := 102400.
Definition ZDH_TEST_STACK : Z := ZH_TEST_STACK.
Definition ZDH_FUZZ_STACK : Z := 32 + ZDH_TEST_STACK.

Definition LXW_ZD : Z * Z := (ZDH_STATICS, ZDH_STATICS + 32).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation zd := the_zapiD.

Definition zd_statics (m : mem) (D : Z) (d : list Z) (dictId : Z) : Prop :=
  rw_cells usegs m ZDH_STATICS [C8 (wz D); C4 (wz (zlength (dictD (norm8 d)))); C4 (wz 0); C8 (wz (zlength d)); C8 (wz dictId)].

Definition zdh_cells (m : mem) : Prop :=
  exists vD vL vN vI : word, rw_cells usegs m ZDH_STATICS [C8 vD; C8 vL; C8 vN; C8 vI].

Definition blk5D (p : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) : list block :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, Ab, zd_dpend p); (hp, Ah, zd_dhead p); (pp, Ap, zd_dprev p); (wp, Aw, zd_dwin p); (sp, As, zd_dstate)].

Definition dsd_tin (ds : DSD zd) : Z := zs_total_in (dz_z ds).
Definition dsd_tout (ds : DSD zd) : Z := zs_total_out (dz_z ds).
Definition dsd_adler (ds : DSD zd) : Z := zs_adler (dz_z ds).

Section Api.
Variable R : zreps.

Definition deflateInit2_postD (p : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : bptr * bptr * bptr * bptr * bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ exists As Aw Ap Ah Ab,
         lx_post_env m m' s s' (blk5D p r As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
         /\ a0 = wint Z_OK
         /\ Dictionary.initialize (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1 p2))
             (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S (blk5D p r As Aw Ap Ah Ab) (dd_init zd p)) m'
             ni ai no ao (dsd_tin (dd_init zd p)) (dsd_tout (dd_init zd p)).

Definition deflateInit2_stmtD (p : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  0 <= p < 256 ->
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint (dlevel_arg p) -> a2 = wint 8 -> a3 = wint (dwbits_arg p) -> a4 = wint (dmem p) -> a5 = wint (dstrat p) ->
  a6 = wz A_ZVERSION -> a7 = wz ZS_SIZEOF ->
  implM usegs (deflate_init2D lops p) s
        (deflateInit2_postD p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZD_DEFLATEINIT2) fc None m (seg_rom usegs)).

Definition deflateSetDictionary_postD (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S ni ai no ao : Z) (LBz : list block) (dict : list Z) (ds : DSD zd) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds1, rc1) := dd_setdict zd ds dict in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF)] ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc1
    /\ Dictionary.install (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1' p2'))
             (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S LBz ds1) m'
             ni ai (dsd_tin ds1) no ao (dsd_tout ds1).

Definition deflateSetDictionary_stmtD : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S DD ni ai no ao : Z) (LBz : list block) (dict : list Z) (ds : DSD zd) (p1 p2 : list byte) (lo B : Z),
  rw_cells usegs m S (zs_pub ni ai (dsd_tin ds) no ao (dsd_tout ds) p1 p2) ->
  zr_d R m S LBz ds ->
  ds_wrap (dz_s ds) = 1 ->
  bytes_at usegs m DD (to_bytes dict) -> Forall (fun c => 0 <= c < 256) dict -> 0 < DD -> DD + zlength dict < 2^63 ->
  zlength dict < 256 ->
  0 <= dsd_tin ds -> dsd_tin ds + zlength dict < 2^63 ->

  DD + zlength dict <= lo ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= DD \/ DD + zlength dict <= blk_addr b) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz DD -> a2 = wz (zlength dict) ->
  evt usegs (deflateSetDictionary_postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S ni ai no ao LBz dict ds lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZD_DSETDICT) fc None m (seg_rom usegs)).

Definition deflateBound_postD (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (ds : DSD zd) (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom usegs)
    /\ a0 = wz (dd_bound zd ds n).

Definition deflateBound_stmtD : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S : Z) (LBz : list block) (ds : DSD zd) (n : Z),
  zr_d R m S LBz ds ->
  0 < S -> S + ZS_SIZEOF < 2^63 ->
  0 <= n < 2^32 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz n ->
  evt usegs (deflateBound_postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc ds n m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZD_DBOUND) fc None m (seg_rom usegs)).

Definition deflate_postD (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSD zd) (ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', consumed, bs, rc) := dd_deflate zd inp ds ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (NO, NO + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ Segment.push
          (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S LBz ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsd_tin ds') (dsd_tout ds')
          (fun xs => u8arr usegs m' NO (to_bytes xs)) zstore oldc bs.

Definition deflate_stmtD : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSD zd) (ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells usegs m S (zs_pub NI (zlength inp) (dsd_tin ds) NO ao (dsd_tout ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at usegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> NI + zlength inp < 2^63 ->
  u8arr usegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> NO + ao < 2^63 ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsd_tin ds -> dsd_tin ds + zlength inp < 2^63 -> 0 <= dsd_tout ds -> dsd_tout ds + ao < 2^63 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->

  (let '(_, consumed, bs, _) := dd_deflate zd inp ds ao flush in 0 <= consumed <= zlength inp /\ zlength bs <= ao) ->

  NO + ao <= lo -> NI + zlength inp <= lo -> (NO + ao <= 0x10000 \/ 0x5f000 <= NO) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NO \/ NO + ao <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NI \/ NI + zlength inp <= blk_addr b) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt usegs (deflate_postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S NI NO LBz inp oldc ds ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom usegs)).

Definition deflateEnd_postD (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ds : DSD zd) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint (dd_end zd ds)
    /\ Buffers.released (rw_cells usegs m' S) CB.

Definition deflateEnd_stmtD : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S p : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DSD zd)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5D p b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5D p b As Aw Ap Ah Ab) ds ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (deflate_endD lops b) s
        (deflateEnd_postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ds lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom usegs)).

Definition zr_d_priv_stmt : Prop :=
  forall m S LBz ds, zr_d R m S LBz ds ->
    (exists (c0 c1 c2 c3 c4 dt : word) (p3 : list byte) (resv : word),
       rw_cells usegs m (S + 48) [C8 c0; C8 c1; C8 c2; C8 c3; C8 c4; C4 dt; CB 4 p3; C8 (wz (dsd_adler ds)); C8 resv])
    /\ 0 <= dsd_adler ds < 2^64.

Definition zlib_okD : Prop :=
  (forall p, 0 <= p < 256 -> deflateInit2_stmtD p) /\ deflateSetDictionary_stmtD /\ deflateBound_stmtD /\ deflate_stmtD /\ deflateEnd_stmtD
  /\ zr_d_priv_stmt
  /\ inflateInit_stmt R /\ inflate_stmtGN R /\ inflateSetDictionary_stmt R /\ inflateEnd_stmt R.

Definition rtest_dict_deflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (PC D : Z) (d : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : @tdd_out bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' C LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' (LK ++ [(tdd_cp r, C, tdd_cl r)]) LB sp tp B lo canary [(PC, PC + 16); LXW_ZD; LXW_STDERR] fc'
    /\ (length LK <= 5)%nat
    /\ rw_cells usegs m' PC [C8 (wz C); C8 (wz (tdd_cl r))]
    /\ u8arr usegs m' C (to_bytes (tdd_comprc r)) /\ zlength (tdd_comprc r) = tdd_cl r /\ 100 <= tdd_cl r <= 100 + 2 * ZDB_MAX
    /\ zd_statics m' D d (tdd_dictId r) /\ 0 <= tdd_dictId r < 2^64.

Definition rtest_dict_deflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (PC D jd : Z) (d : list Z) (jc jl : word) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  zd_statics m D d jd -> payload_ok m LB D d -> 1 <= zlength d <= ZDH_MAX ->
  rw_cells usegs m PC [C8 jc; C8 jl] -> bv_unsigned sp <= PC -> PC + 16 <= B -> PC mod 8 = 0 ->
  lo <= bv_unsigned sp - ZDH_TEST_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz PC -> a1 = wz (PC + 8) ->
  implM usegs (test_dict_deflateD lops zd (norm8 d)) s
        (rtest_dict_deflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB PC D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZDH_TEST_DEFLATE) fc None m (seg_rom usegs)).

Definition rtest_dict_inflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [LXW_STDERR] fc'
    /\ (length LK <= 3)%nat.

Definition rtest_dict_inflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D C cl : Z) (d comprc : list Z) (cp : bptr) (dictId : Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  zd_statics m D d dictId -> payload_ok m LB D d -> 1 <= zlength d <= ZDH_MAX -> 0 <= dictId < 2^64 ->
  In (cp, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> cl < 2 ^ 31 ->
  (D + zlength d <= C \/ C + cl <= D) ->
  lo <= bv_unsigned sp - ZDH_TEST_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz cl ->
  implM usegs (test_dict_inflateD lops zd (norm8 d) (mkTDD cp cl comprc dictId)) s
        (rtest_dict_inflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZDH_TEST_INFLATE) fc None m (seg_rom usegs)).
End Api.

Definition rfuzz_oneD_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [LXW_ZD; LXW_STDERR] fc'
    /\ (length LK <= 8)%nat
    /\ r = 0 /\ a0 = wz 0
    /\ payload_ok m' LB D d.

Definition rfuzz_oneD_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - ZDH_FUZZ_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM usegs (fuzz_oneD lops zd d) s
        (rfuzz_oneD_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZDH_FUZZ) fc None m (seg_rom usegs)).
End WithCeiling0.
