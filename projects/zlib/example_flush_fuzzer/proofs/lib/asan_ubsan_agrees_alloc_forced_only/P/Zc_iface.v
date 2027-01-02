(* SPDX-License-Identifier: MIT *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Progress.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require Spatial.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApiF ZHarnessF ZInstF ZTargetF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZIface ZApiInst InflateState ZSyncInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Layout F_atexit Exit Exit_cb Printf_wfile Zg_zlib_iface Driver_iface Drv_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Export Zlib_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
#[local] Transparent the_zapi the_zapiC.

(* flush's plain 1.4 image (nm of wt-14-sym/build/riscv64/zlib-example_flush_fuzzer-repro) *)
Definition ZF_TEST_FLUSH : Z := 0x15e48.
Definition ZF_TEST_SYNC : Z := 0x15fb8.
Definition ZF_INFLATESYNC : Z := 0x1eefc.

Definition RC_MALLOC : Z := 0x20a98.
Definition RC_FREE : Z := 0x20958.
Definition RC_CALLOC : Z := 0x20820.
Definition RC_MEMCPY : Z := 0x27800.
Definition RC_EXIT : Z := 0x20600.

(* flush lays out its two statics dataLen THEN data (compress: data, dataLen) *)
Definition ZHC_DATALEN : Z := ZH_STATICS.
Definition ZHC_DATA : Z := ZH_STATICS + 8.

Definition ZF_SYNC_STACK : Z := ZH_TEST_STACK.
Definition ZF_FLUSH_STACK : Z := ZH_TEST_STACK.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.
Notation zf := the_zapiF.

Definition zhc_statics (m : mem) (D n : Z) : Prop := rw_cells psegs m ZH_STATICS [C8 (wz n); C8 (wz D)].

Definition REXIT_LOCK : Z := 0x5a9c0.   (* exit.exit_lock *)
Definition xcb_cells (m : mem) : Prop :=
  exists (td0 td1 td2 td3 : word) (t : Z),
    rw_cells psegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] /\ 0 < t < 4194304
    /\ rw_cells psegs m REXIT_LOCK [C4 (Z_to_bv 64 0)].
Definition xcb_addr (a : Z) : Prop := (RTD <= a < RTD + 36) \/ (REXIT_LOCK <= a < REXIT_LOCK + 4).

Definition got_stdout_cells (m : mem) : Prop :=
  rw_cells psegs m RGOT_STDOUTP [C8 (Z_to_bv 64 RSTDOUTP)] /\ rw_cells psegs m RSTDOUTP [C8 (Z_to_bv 64 RSTDOUT)].

Definition dsf_tin (ds : DSC zc) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition dsf_tout (ds : DSC zc) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).

Section Api.
Variable R : zreps.

(* deflateInit (strm, Z_DEFAULT_COMPRESSION): compress's deflateInit_stmtC at lv = -1 over flush's program *)
Definition deflateInit_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ match r with
       | Some b => exists As Aw Ap Ah Ab,
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Progress.start
             (fun i a _ o n _ => rw_cells psegs m' S (zs_pub i a 0 o n 0 p1 p2))
             (Private.direct in_block (zr_d R) psegs (zr_d_frame R) S (blk5_blocks b As Aw Ap Ah Ab) (df_init zf)) m'
             ni ai (dsf_tin (df_init zf)) no ao (dsf_tout (df_init zf)) true
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells psegs m' S) CB
       end.

Definition deflateInit_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint (-1) -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM psegs (deflate_initF lops zf) s
        (deflateInit_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom psegs)).

(* deflate (strm, flush): compress's deflate_stmtC with Z_FULL_FLUSH admitted *)
Definition deflate_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', consumed, bs, rc) := dc_deflate zc inp ds ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (NO, NO + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
    /\ 0 <= dsf_tin ds' <= dsf_tin ds + zlength inp /\ 0 <= dsf_tout ds' <= dsf_tout ds + ao
    /\ dsf_tin ds' = dsf_tin ds + consumed /\ dsf_tout ds' = dsf_tout ds + zlength bs
    /\ Segment.push
          (fun i a t o b z => rw_cells psegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.direct in_block (zr_d R) psegs (zr_d_frame R) S LBz ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsf_tin ds') (dsf_tout ds')
          (fun xs => u8arr psegs m' NO (to_bytes xs)) zstore oldc bs.

Definition deflate_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells psegs m S (zs_pub NI (zlength inp) (dsf_tin ds) NO ao (dsf_tout ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at psegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> NI + zlength inp < 2^63 ->
  u8arr psegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> NO + ao < 2^63 ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsf_tin ds -> dsf_tin ds + zlength inp < 2^63 -> 0 <= dsf_tout ds -> dsf_tout ds + ao < 2^63 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_FULL_FLUSH) ->
  NO + ao <= lo -> NI + zlength inp <= lo -> (NO + ao <= 0x10000 \/ 0x5c000 <= NO) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NO \/ NO + ao <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NI \/ NI + zlength inp <= blk_addr b) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv psegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt psegs (deflate_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S NI NO LBz inp oldc ds ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom psegs)).

(* deflateEnd: compress's deflateEnd_stmtC over flush's program, with total_out (S + 40) kept *)
Definition deflateEnd_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ds : DSC zc) (to : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint (dc_end zc ds)
    /\ Segment.close_output (rw_cells psegs m' S) CB C8 to.

Definition deflateEnd_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DSC zc)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5_blocks b As Aw Ap Ah Ab) ds ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM psegs (deflate_endF lops b) s
        (deflateEnd_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ds to lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom psegs)).

(* inflateInit (strm): P/Zlib_iface's inflateInit_stmt over flush's program fragment and model *)
Definition inflateInit_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ match r with
       | Some p => exists As,
           lx_post_env m m' s s' (iblocks None 0 p As) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Buffers.start (fun i a t o b z => rw_cells psegs m' S (zs_pub i a t o b z p1 p2))
             (Private.direct in_block (zr_i R) psegs (zr_i_frame R) S (iblocks None 0 p As) (if_init zf)) m' ni ai no ao
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells psegs m' S) CB
       end.

Definition inflateInit_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF ->
  implM psegs (lib_malloc lops (zf_isize zf)) s
        (inflateInit_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEINIT_) fc None m (seg_rom psegs)).

(* inflate (strm, flush), flush in {Z_NO_FLUSH, Z_FINISH}: P/Zg_zlib_iface's inflate_stmtG with the flush
   argument, over the_zapiF.  [wants] is the program's window test (test_syncM's wants1 / wants2). *)
Definition inflate_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S C U : Z) (comprc uc : list Z) (is : ISF zf) (ain no aout flush : Z) (wants : bool)
    (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' Aw' ni',
    let ok := if wants then negb (opt_none r) else true in
    let w' := if wants then r else w in
    let '(is', ai', ao', bs, rc) := if_inflate zf comprc is ain aout ok flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' (iblocks w' Aw' sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (U + no, U + no + aout)] fc'
    /\ (w <> None -> Aw' = Aw)
    /\ a0 = wint rc
    /\ Segment.pull
          (fun i a t o b z => rw_cells psegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.direct in_block (zr_i R) psegs (zr_i_frame R) S (iblocks w' Aw' sp_ As) is') m'
          C ni' ai' U no (zlength bs) ao' (if_total_in zf is') (if_total_out zf is') rc Z_OK
          (fun xs => u8arr psegs m' U (to_bytes xs)) zstore uc bs.

Definition inflate_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : ISF zf) (ain no aout flush : Z) (wants : bool)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub (C + if_total_in zf is) ain (if_total_in zf is) (U + no) aout (if_total_out zf is) p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  (exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl) -> u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl ->
  Forall (fun c => 0 <= c < 256) comprc ->
  (exists b, In b LB /\ blk_addr b = U /\ blk_size b = size) -> u8arr psegs m U (to_bytes uc) -> zlength uc = size ->
  0 <= if_total_in zf is -> 0 <= ain -> if_total_in zf is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= if_total_out zf is -> if_total_out zf is + aout < 2^63 ->
  (U + size <= C \/ C + cl <= U) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  wants = if_wants_window zf comprc is ain aout flush && opt_none w ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz flush ->
  implM psegs (if wants then lib_malloc lops (zf_wsize zf) else ret lops None) s
        (inflate_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout flush wants w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom psegs)).

(* inflateSync (strm): no allocation, no free, so an event-free walk (like deflate) to the model's if_sync *)
Definition inflateSync_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S C : Z) (LBz : list block) (comprc : list Z) (is : ISF zf) (ain no ao : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(is', ai', rc) := if_sync zf comprc is ain in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF)] ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ rw_cells psegs m' S (zs_pub (C + if_total_in zf is') ai' (if_total_in zf is') no ao (if_total_out zf is') p1' p2')
    /\ (rc = Z_OK ->
          Spatial.holds (Private.direct in_block (zr_i R) psegs (zr_i_frame R) S LBz is') m').

Definition inflateSync_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S C cl no ao : Z) (LBz : list block) (comprc : list Z) (is : ISF zf) (ain : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells psegs m S (zs_pub (C + if_total_in zf is) ain (if_total_in zf is) no ao (if_total_out zf is) p1 p2) ->
  zr_i R m S LBz is ->
  u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc -> 0 < C ->
  0 <= if_total_in zf is -> 0 <= ain -> if_total_in zf is + ain <= cl -> ain < 2^31 ->
  InflateState.is_flags (ZApiInst.iz_s is) = 0 -> InflateState.is_mode (ZApiInst.iz_s is) <> InflateState.DICT ->
  InflateState.is_mode (ZApiInst.iz_s is) <> InflateState.MEM -> InflateState.is_bits (ZApiInst.iz_s is) < 40 ->
  ZSyncInst.sync_nofree is -> InflateState.is_reqwrap (ZApiInst.iz_s is) = 5 ->
  C + cl <= lo -> (forall b, In b LBz -> blk_addr b + blk_size b <= lo) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv psegs m ->
  a0 = wz S ->
  evt psegs (inflateSync_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S C LBz comprc is ain no ao lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZF_INFLATESYNC) fc None m (seg_rom psegs)).

(* inflateEnd: compress's inflateEnd_stmtX, returning the model's rc *)
Definition inflateEnd_postF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (is : ISF zf) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint (if_end zf is)
    /\ Segment.close_input (rw_cells psegs m' S) CB (zs_pub ni ai ti no ao to p1 p2).

Definition inflateEnd_stmtF : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : ISF zf) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM psegs (bind lops (lib_free lops w) (fun _ => lib_free lops (Some sp_))) s
        (inflateEnd_postF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S is ni ai ti no ao to p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom psegs)).

(* the seven calls flush's harness makes *)
Definition zlib_okC : Prop :=
  deflateInit_stmtF /\ deflate_stmtF /\ deflateEnd_stmtF
  /\ inflateInit_stmtF /\ inflate_stmtF /\ inflateSync_stmtF /\ inflateEnd_stmtF.
End Api.

(* int test_flush (unsigned char *compr, z_size_t *comprLen), comprLen at PL (the fuzz entry's stack cell sp + 8),
   compr C of cl calloc'd bytes, the data d (n bytes) at D through the statics.  Leaks at most 5 blocks (the deflate
   state, on a CHECK_ERR return before deflateEnd). *)
Definition rtest_flush_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl PL : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [(C, C + cl); (PL, PL + 8); LXW_STDERR] fc'
    /\ (length LK <= 5)%nat
    /\ a0 = wz 0
    /\ u8arr psegs m' C (to_bytes (snd r))
    /\ rw_cells psegs m' PL [C8 (wz (fst r))].

Definition rtest_flush_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp : bptr) (C cl PL D n : Z) (d : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr psegs m C (to_bytes (zrepeat 0 cl)) ->
  PL = bv_unsigned sp + 8 -> rw_cells psegs m PL [C8 (wz cl)] -> PL + 8 <= B ->
  zhc_statics m D n -> bytes_at psegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d -> zlength d = n ->
  (exists b, In b LB /\ blk_addr b <= D /\ D + n <= blk_addr b + blk_size b) ->
  (D + n <= C \/ C + cl <= D) ->
  ZF_MIN <= n <= ZF_MAX -> cl = CLENF zf n ->
  lo <= bv_unsigned sp - ZF_FLUSH_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz PL ->
  implM psegs (test_flushM lops zf d cl) s
        (rtest_flush_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZF_TEST_FLUSH) fc None m (seg_rom psegs)).

(* int test_sync (unsigned char *compr, size_t comprLen, unsigned char *uncompr, size_t uncomprLen).  Leaks at most
   2 blocks (the inflate state and window, on a CHECK_ERR or "should report" return). *)
Definition rtest_sync_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U n : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [(U, U + n); LXW_STDERR] fc'
    /\ (length LK <= 2)%nat
    /\ a0 = wz 0.

Definition rtest_sync_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp up : bptr) (C cl clen U n : Z) (comp uc : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr psegs m C (to_bytes comp) -> zlength comp = cl -> Forall (fun c => 0 <= c < 256) comp ->
  In (up, U, n) LB -> u8arr psegs m U (to_bytes uc) -> zlength uc = n -> up <> cp ->
  ZF_MIN <= n <= ZF_MAX -> cl = CLENF zf n -> 2 <= clen <= cl ->
  lo <= bv_unsigned sp - ZF_SYNC_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz clen -> a2 = wz U -> a3 = wz n ->
  implM psegs (test_syncM lops zf comp clen n) s
        (rtest_sync_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U n lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZF_TEST_SYNC) fc None m (seg_rom psegs)).

(* LLVMFuzzerTestOneInput over flush's program *)
Definition rfuzz_oneC_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  stdout_file m (ps_so s) -> adp_cells_cb m -> xcb_cells m ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM psegs (fuzz_oneF lops zf d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ) fc None m (seg_rom psegs)).

Lemma xcb_cells_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, xcb_addr a -> P a) -> xcb_cells m -> xcb_cells m'.
Proof.
  intros P m m' AG HP (td0 & td1 & td2 & td3 & t & X1 & Ht & X2). exists td0, td1, td2, td3, t.
  split; [eapply rw_cells_agree; [exact AG| exact X1| intros a Ha; cbn in Ha; apply HP; unfold xcb_addr; lia]|]. split; [exact Ht|].
  eapply rw_cells_agree; [exact AG| exact X2| intros a Ha; cbn in Ha; apply HP; unfold xcb_addr; lia].
Qed.

Definition rtarget_run_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at psegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so s) -> xcb_cells m ->
  rdrv_statics m -> rw_cells psegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM psegs (run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom psegs)).

End WithCeiling0.
