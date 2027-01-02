                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Progress.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Codec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require ZIface ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout F_atexit Exit Exit_cb Printf_wfile Zg_zlib_iface Driver_iface Drv_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Export Zlib_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zc_iface () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec6Malloc4aptrC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec5Monad1MC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec6Target<lib_free_optC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Malloc<MallocBlocks5blockC46Stdlib5Lists4List2hdC47Corelib5Lists7ListDef3mapI99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec7ZTarget:target_ops00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8ZTargetC=deflate_initCC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec6Malloc4optrC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec4Prog4bptrC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec5Monad5implMc99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_ifaceBrcheck_failed_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8ZTargetC;check_failMC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec6Target7cb_exitK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U7Drv_kit8agree_onc99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_iface8xcb_addrc99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_iface9xcb_cellsK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02K99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell01C45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell02K47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00C46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffI47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U7Drv_kit>rw_cells_agreeK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01K47Corelib4Init9Datatypes4list02C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit3Lib4Step8rw_cellsK47Corelib4Init9Datatypes3nat02C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula08I99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit3Lib5Cells4cell00K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit3Lib5Image5usegsc99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_iface:REXIT_LOCKI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01C46Stdlib9micromega8ZifyInst7Inj_Z_ZI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01".
(* kr_t_Zc_iface: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Definition ZC_CHECK_FAILED : Z := 0x162b0.
Definition ZC_COMPRESS2 : Z := 0x16428.
Definition ZC_UNCOMPRESS2 : Z := 0x1ecf8.
Definition ZC_UNCOMPRESS : Z := 0x1ee94.

Definition RC_MALLOC : Z := 0x23b24.
Definition RC_FREE : Z := 0x239e4.
Definition RC_MEMCPY : Z := 0x2a994.
Definition RC_EXIT : Z := 0x236a8.

Definition ZC_CK1_RA : Z := 0x162a0.
Definition ZC_CK2_RA : Z := 0x162b0.

Definition A_CK_FMT : Z := 0x103d2.
Definition A_CK_EXPR1 : Z := 0x1042d.
Definition A_CK_EXPR2 : Z := 0x1047b.
Definition A_CK_FILE : Z := 0x1057a.
Definition A_CK_FUNC : Z := 0x102a2.
Definition A_MAGIC5 : Z := 0x10688.

Definition ck_expr_addr (k : ckfail) : Z := match k with CK1 => A_CK_EXPR1 | CK2 => A_CK_EXPR2 end.
Definition ck_line (k : ckfail) : Z := match k with CK1 => CK_LINE1 | CK2 => CK_LINE2 end.

Definition ZHC_DATA : Z := ZH_STATICS.
Definition ZHC_DATALEN : Z := ZH_STATICS + 8.

Definition ZC_WRAP_STACK : Z := 176 + Z_INFLATE_STACK.
Definition ZC_UNC_STACK : Z := 32 + ZC_WRAP_STACK.  (* 1.4: uncompress's frame is 32 bytes (1.3.1: 16); as in the plain 1.4 port *)
Definition ZC_CKFAIL_STACK : Z := 16 + LX_PRINTF_STACK.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.

Definition zhc_statics (m : mem) (D n : Z) : Prop := rw_cells usegs m ZH_STATICS [C8 (wz D); C8 (wz n)].

Definition REXIT_LOCK : Z := 0x5db58.
Definition xcb_cells (m : mem) : Prop :=
  exists (td0 td1 td2 td3 : word) (t : Z),
    rw_cells usegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] /\ 0 < t < 4194304
    /\ rw_cells usegs m REXIT_LOCK [C4 (Z_to_bv 64 0)].
Definition xcb_addr (a : Z) : Prop := (RTD <= a < RTD + 36) \/ (REXIT_LOCK <= a < REXIT_LOCK + 4).

Definition got_stdout_cells (m : mem) : Prop :=
  rw_cells usegs m RGOT_STDOUTP [C8 (Z_to_bv 64 RSTDOUTP)] /\ rw_cells usegs m RSTDOUTP [C8 (Z_to_bv 64 RSTDOUT)].

Definition dsc_tin (ds : DSC zc) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition dsc_tout (ds : DSC zc) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).

Section Api.
Variable R : zreps.

Definition deflateInit_postC (lv : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ match r with
       | Some b => exists As Aw Ap Ah Ab,
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Progress.start
             (fun i a _ o n _ => rw_cells usegs m' S (zs_pub i a 0 o n 0 p1 p2))
             (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S (blk5_blocks b As Aw Ap Ah Ab) (dc_init zc lv)) m'
             ni ai (dsc_tin (dc_init zc lv)) no ao (dsc_tout (dc_init zc lv)) true
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells usegs m' S) CB
       end.

Definition deflateInit_stmtC (lv : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lv -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM usegs (deflate_initC lops zc) s
        (deflateInit_postC lv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom usegs)).

Definition deflate_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', consumed, bs, rc) := dc_deflate zc inp ds ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (NO, NO + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
    /\ 0 <= dsc_tin ds' <= dsc_tin ds + zlength inp /\ 0 <= dsc_tout ds' <= dsc_tout ds + ao
    /\ Segment.push
          (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S LBz ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsc_tin ds') (dsc_tout ds')
          (fun xs => u8arr usegs m' NO (to_bytes xs)) zstore oldc bs.

Definition deflate_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells usegs m S (zs_pub NI (zlength inp) (dsc_tin ds) NO ao (dsc_tout ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at usegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> NI + zlength inp < 2^63 ->
  u8arr usegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> NO + ao < 2^63 ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsc_tin ds -> dsc_tin ds + zlength inp < 2^63 -> 0 <= dsc_tout ds -> dsc_tout ds + ao < 2^63 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->

  NO + ao <= lo -> NI + zlength inp <= lo -> (NO + ao <= 0x10000 \/ 0x5f000 <= NO) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NO \/ NO + ao <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NI \/ NI + zlength inp <= blk_addr b) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt usegs (deflate_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S NI NO LBz inp oldc ds ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom usegs)).

Definition deflateEnd_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ds : DSC zc) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint (dc_end zc ds)
    /\ Buffers.released (rw_cells usegs m' S) CB.

Definition deflateEnd_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DSC zc)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5_blocks b As Aw Ap Ah Ab) ds ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (deflate_endC lops b) s
        (deflateEnd_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ds lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom usegs)).

Definition inflateEnd_postX (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ Segment.close_input (rw_cells usegs m' S) CB (zs_pub ni ai ti no ao to p1 p2).

Definition inflateEnd_stmtX : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (bind lops (lib_free lops w) (fun _ => lib_free lops (Some sp_))) s
        (inflateEnd_postX ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai ti no ao to p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom usegs)).

Definition zlib_okC : Prop :=
  (forall lv, 0 <= lv <= 9 -> deflateInit_stmtC lv) /\ deflate_stmtC /\ deflateEnd_stmtC
  /\ inflateInit_stmt R /\ inflate_stmtG R /\ inflateEnd_stmtX.
End Api.

Definition rcompress2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl PL : Z) (oldc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(C, C + cl); (PL, PL + 8)] fc'
    /\ a0 = wint rc /\ rc = snd r /\ - 2^31 <= rc < 2^31
    /\ Codec.packed Codec.Writable (seg_rom usegs) usegs zstore m' C oldc (fst (fst r)) (snd (fst r)) cl
       (rw_cells usegs m' PL [C8 (wz (snd (fst r)))]).

Definition rcompress2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp : bptr) (C cl PL NI n lv : Z) (oldc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr usegs m C (to_bytes oldc) -> zlength oldc = cl ->
  rw_cells usegs m PL [C8 (wz cl)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  bytes_at usegs m NI (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = n ->
  (exists b, In b LB /\ blk_addr b <= NI /\ NI + n <= blk_addr b + blk_size b) ->
  (NI + n <= C \/ C + cl <= NI) ->
  ZC_MIN - 3 <= n <= ZC_MAX - 3 -> cl = zc_bound zc n -> 0 <= lv <= 9 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv ->
  implM usegs (compress2M lops zc cl src lv) s
        (rcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL oldc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_COMPRESS2) fc None m (seg_rom usegs)).

Definition runcompress2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL PS : Z) (uc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc slen' : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] fc'
    /\ a0 = wint rc /\ rc = snd r /\ - 2^31 <= rc < 2^31
    /\ Codec.expanded Codec.Writable (seg_rom usegs) usegs zstore m' U uc (fst (fst r)) (snd (fst r)) dlen
       (rw_cells usegs m' PL [C8 (wz (snd (fst r)))]
    /\ rw_cells usegs m' PS [C8 (wz slen')]).

Definition runcompress2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U dlen PL C cl slen PS : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, dlen) LB -> u8arr usegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells usegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  rw_cells usegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  up <> cpS ->
  0 < dlen <= zc_bound zc (ZC_MAX - 3) -> cl <= zc_bound zc (ZC_MAX - 3) ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM usegs (uncompress2M lops zc dlen src) s
        (runcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2) fc None m (seg_rom usegs)).

Definition runcompress_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL : Z) (uc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8)] fc'
    /\ a0 = wint rc /\ rc = snd r /\ - 2^31 <= rc < 2^31
    /\ Codec.expanded Codec.Writable (seg_rom usegs) usegs zstore m' U uc (fst (fst r)) (snd (fst r)) dlen
       (rw_cells usegs m' PL [C8 (wz (snd (fst r)))]).

Definition runcompress_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U dlen PL C cl slen : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, dlen) LB -> u8arr usegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells usegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  up <> cpS ->
  0 < dlen <= zc_bound zc (ZC_MAX - 3) -> cl <= zc_bound zc (ZC_MAX - 3) ->
  lo <= bv_unsigned sp - ZC_UNC_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz slen ->
  implM usegs (uncompress2M lops zc dlen src) s
        (runcompress_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL uc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS) fc None m (seg_rom usegs)).

Definition rcheck_failed_stmt : Prop :=
  forall (A : Type) (Q : A -> PState -> machine_state -> Prop) (k : ckfail)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (lo : Z) (canary : word)
         (cdt thr sec : byte) (tm1 : word),
  lx_statics m -> got_stdout_cells m -> stderr_wfile0 m -> stdout_file m (ps_so s) ->
  adp_cells_cb m -> xcb_cells m ->
  rw_cells usegs m RLIBC_HEAD [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  ssp_cells m canary ->
  stk usegs m lo (bv_unsigned sp) -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - ZC_CKFAIL_STACK -> bv_unsigned sp < 2^63 ->
  bv_unsigned sp mod 16 = 0 ->
  mem_inv usegs m -> frm0 fc -> tp = wz RATP ->
  a0 = wz (ck_expr_addr k) -> a1 = wz (ck_line k) ->
  implM usegs (@check_failM _ _ lops (@Target.err_pieces PState) (Target.cb_exit ps_so set_so_ps) A k) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_CHECK_FAILED) fc None m (seg_rom usegs)).

Definition rfuzz_oneC_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  stdout_file m (ps_so s) -> adp_cells_cb m -> xcb_cells m ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM usegs (fuzz_oneC lops (@Target.err_pieces PState) (Target.cb_exit ps_so set_so_ps) zc d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ) fc None m (seg_rom usegs)).

Lemma xcb_cells_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, xcb_addr a -> P a) -> xcb_cells m -> xcb_cells m'.
Proof using.
ltac2:(KReplay.run1 (kr_t_Zc_iface ()) ["WithCeiling0"] "p'0h01th13td3h23td2h31Hh43td1h54__p1h64__x1h71ah83td0h91xi001xh:2Hah;3Ha0h<7__arithh=4__ffh>8__varmaph?5__with@4__x2hA1mhB2AGhC2HPhD2HthE1PhF2X1hG2X2hH2m'hI1nhJ1yp&0p;1p;3p;2p;4p;6p;8p;<p;Bp;7p10000p4p70R0p1001BR1p4p710R2p8P0p1002Pp4p710R0p8p1003jp4p70R3p1005Ep4p710R4p8P3p1005\p4p710p8P1p4p7211R3p10068R5p4p7201p8P3p1007SR3p4p7201p8p10090p4p70R6P2p8P6P0p8p100:Bp4p70R0P4p8P0P5p4p7210p8P0P3p4p7210p8P0p100;Rp4p73110R0p8p100<dp61521001R4P0p8P4p100>CR4p4p76111110p8P1p4p7210R1P5p4p7200R5p8P5P1p8P1P3p4p7200R3p8P3P1p8p100?^p4p741110R1P4p4p76111100R4p8P4P1p8g00A3j15Tg00AXj1fTg00B6j1RTg00BYk101Tg00C;j3xTg00DOj1XTg00Edj1<Tg00G:j1=Tg00G_j1KTg00H=j11Tg00IOj2DTg00J5j1BTg00KGj1`Tg00KgR1j20Tg00LAR4j2>Tg00L\j2;Tg00M8j1STg00NNR3j1GTg00NnR5j29Tg00OKR0j2?Tg00Ogj2JTg00PAj3QTg00P[j3jTg00QAj1PTg00Q_j4iTg00RBj6cTg00Rkj4bTg00SRj1~Tg00T2j2_Tg00TPj1}Tg00Tnj1|Tg00UYj2NTg00V<j2]Tg00V_j4LTg00WJj3[Tg00Wmj1wTg00XOj2vTg00Y1j2uTg00Y]j3tTg00Z<j4sTg00Znj2WTg00[Hj8VTg00\bj1qTg00]@j4pTg00]^j4UTg00^9j4HTg00^Sj3FTg00_3j4@Tg00`Fj1ITg00`el<oTg00aJlBdTg00b0l<nTg00bUj7mTg00c9j7lTg00c]j6yTg00dAj7zTg00dej8{Tf0R6#5#5p=O%56#5#5#5p=Eg00eIR2f1R7;F6p=6%17=F26p=8g00f[R8/?6p=Cf2R91?76'>p=2g00g9R:f5R;f4R<f3R=C@P:P7g00hJR>P6C@,>9'>p=4g00iaR?/06p=7AF2769F29p=3P:P=P9AF276C@p=TP:P7P>P6C@,>9p=\P:P7P>P6C@p=^P:P9P7P6C@p=k%I6#I#I#Ip=:1J?6p=Ag00j?R:P?P?P?P3P3P;P<P=P9P7P6M<op=hP?P?P?P?P?P?P5P6P7P9P5P=P<P;f6R3f7R@f8RAf9RBMBdp>00P?P?P0P@P0P3P;P<P=P9P7P6M<np=gP7g00j^R0g00k=RCPCg00k]RDP6g00l=Fmp=MP9P0PCPCPDP7P6Flp=aP7P0PCPCPDP6Eyp=ZP9P0PCPCPDP7P6Fzp=eP=P0PCPCPDP9P7P6G{p=YP?P?P?P?P?P?P5P@P3P;P5P<P>P>P=P9P7P6MBdp=rp-0R5\?g00l]R0#5RE#5RF#5RG#5#ORH#fRI#RRJ%fG#R$01[RGAx976%X6P;P7O1[^7?%<=P1PJPB%=0#=#=#5#=#=#5#E#=#5#=#5#O#KRK%1<RL%1=RM%19RN1DI6#B%`2R2'6RO,87RP'6RQ'6RR'6RS%C6%EH#E#E#E#KRH726RTPB1DI8#B/62RUE4X0?#7X1J,0JX2J,0JX4J,0JX8J%<<P6f;RVPKPSPTPVPUE4X0?#7X1J,0JX2J,0JX4J,0JP1PJf<RWPK%1;RX/6RPTPWPUE4X0?#7X1J,0JX2J,0JX4J%<AP6f>RYPK%1@RZ/6RPTPYPUE4X0?#7X1J,0JX2J,0JP1PJf?R[PK%1ARA?3LQPTP[PUE4X0?#7X1J,0JX2J%<WP6fAR\PKf:R]#1R^%13R3;3QPTP\PUE4X0?#7X1J,0JP1PJfBR_PK%1VRV16MP73ZPTP_PUE4X0?#7X1Jf@RM#<P6fDR`PKf=Ra#1Rb%1BRc16XP33PTP`PUE4X0?#7P1P?fER1PK%1YRYA33NO73^PTP1PUE4X0?%<`P6fGR`PKA3ALO,8W,8MPTP`PUE4P4fHRMPK%1\RW1DI7#B=3X293bcCT%C7?27H?\MU%<MP6fJRcPKfC#1RX1DI=#B/6293VZ,8[CT%C<?2<HfKR[;\UP4%C;?2;HfLR4/^U%<4P6%C@?2@HfOR@/^URVPJfTRZPKPSPTPZPUE4X0?#7X1J,0JX2J,0JX4J,0JX8JfIRZPJfSRSPKfM/8RPTPSPUE4X0?#7X1J,0JX2J,0JX4JP1PJfRRSPK18MQ,84PTPSPUE4X0?#7X1J,0JX2JP\PJfQR\PK16XP,8`,8[PTP\PUE4X0?#7X1JPaP?fPRaPK%1cRcfF#1R[%1_R_?3YO33PTPaPUE4X0?PB1DIB#B/6293Wb,81,8ZRZ9k@K%CB?2BHRH/>VP\PaP@PKPZfNRZP;1;K6R;1DI]#B/6293_Y93c[#S#G,9K726P@P71;K7R[g00mB#:Rc#:#:#:#:#:#:#:#:R_#GRY,9KR2,?7R]'>%=F#O#KRI,9KRB92[7R1P[P]P[P6X9?R]PIO1RW,9KRb,?71J5[AQ5[[e9j[[P]1?76#PXJ?X9?R[P7P7%A7RTP2PbP]P]P]P?P?g00ma1976Ci#AXA?XI?RbPKPK%AKPYPWP]P]%G6#AX9:R:P_PI%AIEhN:00GgEcP6CbP1g00nER_#`RW%~_R_1_?7%}?RY%|?R2P?1N?KROg00o1R`1]?0R0CL,M2P?P0g00oXRX1N?I9[?OCL,M25a2RO%wCRC1Z2=9e2OCY1v2DRDP6P9g010?ROg010_RI'J1u69=QOIdAt?87CsR8b=b>b?X6?X55A2;6B1W19[^6?^55P61;>=%KFRF,9>R172=P=P7O3b<b;%X7R;eO2W:X7?GVPHPVP7P\PaP@P>PUPZP61;>6%SU#G,9>726P@P71;>7R@%GcRU,9>RZ,?7Ra'>A2@71R1P@PaP@P]PFO1Ra,9>R\,?7%P@P]P[P7P7PTPZP\P]P]P]Pb1J?>PUPaP]P]P:PcPF%AFEhGrGgEcP6CbP1PWP_P?1_?9P7%q?CpPYP2P?1]?EREP`P0CL,M2P?P0PX1N?F9[?ECL,M25a2REPC1Z2<=e2ECYPDP8b=b>b?X6?X@?X551;76197F7261;97199F727,W=[^6?^@?^55P61;K=?2=BP>P=P7O4b<b;P;eO2W:X7?GVCUCUCHCHCHCHCHWGWDP7P6O2n2001000000121000000W3WFP7P6O2n2001000000121000000W3X0?P7P6O2n2001000000121100000W3X1JP7P6O2n2001000000121100000W3X2JP7P6O2n2001000000121100000W3X4JP7P6O2n2001000000121100000W3X8JP7P6O2n2011000000121100000W3WCWBXHGWAWEo"). Qed.

Definition rtarget_run_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at usegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so s) -> xcb_cells m ->
  rdrv_statics m -> rw_cells usegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM usegs (run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom usegs)).

End WithCeiling0.
