(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SmOcc4A to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/AFake_sm2L.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac InitMem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells AProto ABase ABytes AMalloc_iface ADepot_iface ARep ALayout AHeapP ARepExt FsKit AFake_iface F_tlsga F_m2s_b AFake_sm0 AFake_sm2 AFake_arep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import SmKit6a.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem Frame Arr MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg AFake_iface AFake_sm0 AFake_arep ARep AHeapP AInstance ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA Sm6a_0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS FrameOcc4SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells AProto ABase F_tryinit F_aunwind F_tlsga F_m2s_b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AKit FsKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import AFake_sm0g SmKit6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.
Lemma land_mask_mod4 : forall x, 0 <= x -> Z.land (x mod 18446744073709551616) 1023 = Z.land x 1023.
Proof.
  intros x Hx. change 1023 with (Z.ones 10). rewrite !Z.land_ones by lia.
  symmetry. apply Znumtheory.Zmod_div_mod; [lia | lia | exists (2 ^ 54); reflexivity].
Qed.

Section CANSEC1. Context {rc : runConstT}.
Definition ASTKMALLOC4 : Z := AddrAUS.f___asan_stack_malloc_4.

Definition sm4_W (sp fs flag F : Z) : list (Z * Z) :=
  [(sp - 208, sp); (fs + 32, fs + 40); (flag, flag + 1); (F + 24, F + 32); (F + 1016, F + 1024); (shad F, shad F + 128)].

Definition sm4_slots (m : amem) (fs : Z) : Prop :=
  forall pos, 0 <= pos < 1024 ->
    (exists b, rw_cells asegs m (fs + 34816 + pos) [C1 b])
    /\ (exists j, rw_cells asegs m (fs + (36864 + 4194304) + pos * 1024 + 24) [C8 j])
    /\ (exists j, rw_cells asegs m (fs + (36864 + 4194304) + pos * 1024 + 1016) [C8 j])
    /\ (exists js : list word, length js = 16%nat /\ rw_cells asegs m (shad (fs + (36864 + 4194304) + pos * 1024)) (map C8 js)).

Definition sm4_busy (m : amem) (fs h i : Z) : Prop :=
  forall j, 0 <= j < i -> exists b, m (wa (fs + 34816 + Z.land (h + j) 1023)) = Some b /\ b <> Z_to_bv 8 0.

Definition sm4g_cpost (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (lo fs h : Z) (h0 h1 h2 h3 : word) (hs : list byte) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ ((exists i, 0 <= i < 1024 /\ sm4_busy m fs h i
          /\ a0 = Z_to_bv 64 (fs + (36864 + 4194304) + Z.land (h + i) 1023 * 1024)
          /\ rw_cells asegs m (fs + 34816 + Z.land (h + i) 1023) [C1 (Z_to_bv 8 0)]
          /\ munch (sm4_W (bv_unsigned sp) fs (fs + 34816 + Z.land (h + i) 1023) (fs + (36864 + 4194304) + Z.land (h + i) 1023 * 1024)) m m'
          /\ rw_cells asegs m' fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 (Z_to_bv 64 (h + i + 1)); CB 48 hs]
          /\ rw_cells asegs m' (fs + 34816 + Z.land (h + i) 1023) [C1 (Z_to_bv 8 1)]
          /\ rw_cells asegs m' (fs + (36864 + 4194304) + Z.land (h + i) 1023 * 1024 + 24) [C8 sp]
          /\ rw_cells asegs m' (fs + (36864 + 4194304) + Z.land (h + i) 1023 * 1024 + 1016) [C8 (Z_to_bv 64 (fs + 34816 + Z.land (h + i) 1023))]
          /\ rw_cells asegs m' (shad (fs + (36864 + 4194304) + Z.land (h + i) 1023 * 1024)) (map C8 (repeat (Z_to_bv 64 0) 16)))
        \/ (a0 = Z_to_bv 64 0 /\ sm4_busy m fs h 1024
            /\ munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 32, fs + 40)] m m'
            /\ rw_cells asegs m' fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 (Z_to_bv 64 (h + 1024)); CB 48 hs])).

Lemma sm4g_found_tail :
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : amem),
    forall (lo ctx t B v fs h : Z),
    forall (h0 h1 h2 h3 : word),
    forall (hs : list byte),
    forall (LO : lo <= bv_unsigned sp - 208),
    forall (CEIL : ATOP <= lo),
    forall (TP : tp = Z_to_bv 64 (addr! (AddrAUS.d_builtin_tls + 0xc8))),
    forall (x13 : amem),
    forall (i flag F : Z),
    forall (m1 : amem),
    forall (INI : rt_inited m1),
    forall (TI : rw_cells asegs m1 AddrAUS.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
    forall (TK : rw_cells asegs m1 AddrAUS.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
    forall (T88 : rw_cells asegs m1 (addr! (AddrAUS.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAUS.d___pthread_tsd_main)]),
    forall (TSD : rw_cells asegs m1 AddrAUS.d___pthread_tsd_main [C8 (Z_to_bv 64 ctx)]),
    forall (REAL : rw_cells asegs m1 AddrAUS.d__ZN14__interception19real___tls_get_addrE [C8 (Z_to_bv 64 ATLSGA)]),
    forall (DESC : rw_cells asegs m1 (addr! (AddrAUS.sec_got_lo + 0xd40)) [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]),
    forall (DTVP : rw_cells asegs m1 (addr! (AddrAUS.d_builtin_tls + 0xc0)) [C8 (Z_to_bv 64 (addr! (AddrAUS.d_builtin_tls + 0xe8))); C8 (Z_to_bv 64 fs)]),
    forall (DTV1 : rw_cells asegs m1 (addr! (AddrAUS.d_builtin_tls + 0xf0)) [C8 (Z_to_bv 64 (addr! (AddrAUS.d_builtin_tls + 0x8c8)))]),
    forall (G50 : rw_cells asegs m1 (addr! (AddrAUS.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAUS.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAUS.d__ZN6__asan11kHighMemEndE)]),
    forall (CF : rw_cells asegs m1 (addr! (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + 0x89)) [C1 (Z_to_bv 8 1)]),
    forall (GB0 : rw_cells asegs m1 (addr! (AddrAUS.sec_got_lo + 0xb0)) [C8 (Z_to_bv 64 AddrAUS.d__ZN11__sanitizer17current_verbosityE)]),
    forall (VERB : rw_cells asegs m1 AddrAUS.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]),
    forall (G08 : rw_cells asegs m1 (addr! (AddrAUS.sec_got_lo + 0xd50)) [C8 (Z_to_bv 64 8)]),
    forall (DV : rw_cells asegs m1 (addr! (AddrAUS.d_builtin_tls + 0xd0)) [C8 (Z_to_bv 64 B)]),
    forall (tb te : word),
    forall (SHB : rw_cells asegs m1 AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
    forall (LAY : rw_cells asegs m1 AddrAUS.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (CX0 : 0 < ctx),
    forall (CX1 : ctx + 4096 <= ATOP),
    forall (T0 : 0 < t),
    forall (T1 : t + 4096 <= ATOP),
    forall (BLO : iclr B 4096),
    forall (BHI : B + 4096 <= ATOP),
    forall (V : 0 < v < 2 ^ 64),
    forall (FLO : ablk fs (fs + 11571200)),
    forall (FHI : fs + 11571200 <= ATOP),
    forall (FAL : fs mod 4096 = 0),
    forall (HB : 0 <= h < 2 ^ 64),
    forall (LOG : rw_cells asegs m1 (fs + 88) [C8 (Z_to_bv 64 20)]),
    forall (NGC : rw_cells asegs m1 (fs + 96) [C1 (Z_to_bv 8 0)]),
    forall (SL : sm4_slots m fs),
    forall (RIMG : rng RNG AddrAUS.img_lo (addr! (AddrAUS.img_hi - AddrAUS.img_lo))),
    forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
    forall (RCTX : rng RNG ctx 4096),
    forall (RT : rng RNG t 4096),
    forall (RB : rng RNG B 4096),
    forall (RFS : rng RNG fs 11571200),
    forall (RSH : rng RNG (shad fs) (shlen 11571200)),
    forall (FLOL : AddrAUS.img_hi <= fs),
    forall (TC0 : tlsga_cells m t B v (Z_to_bv 64 fs)),
    forall (WM : wmono asegs m m1),
    forall (LO0 : 0 <= lo),
    forall (junk : list byte),
    forall (FR0 : rw_cells asegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI2 : mem_inv asegs m1),
    forall (ST : stk asegs m1 lo (bv_unsigned sp + -32)),
    forall (Ka : fs <> 0),
    forall (Kb : 0 = 0),
    forall (Kc0 : 0 < 1024),
    forall (Kc1 : 1024 < 9223372036854775808),
    forall (d : nat),
    forall (IH : forall (i : Z) (t0' a5' a7' : word), d = Z.to_nat (1024 - i) -> 0 <= i < 1024 -> sm4_busy m fs h i -> evtF asegs RNG (sm4g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 hs m) (MS (mkR (Z_to_bv 64 (AddrAUS.f___asan_stack_malloc_4 + 36)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs) (Z_to_bv 64 (1024 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 34816)) (Z_to_bv 64 1023) a5' (Z_to_bv 64 (h + 1024)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12) FR (Z_to_bv 64 (AddrAUS.f___asan_stack_malloc_4 + 148)) fc None x13 (seg_rom asegs))),
    forall (t0' a5' a7' : word),
    forall (HD : S d = Z.to_nat (1024 - i)),
    forall (HI : 0 <= i < 1024),
    forall (BUSY : sm4_busy m fs h i),
    forall (pos : Z),
    forall (EPOS : pos = Z.land (h + i) 1023),
    forall (PB : 0 <= pos < 1024),
    forall (EFLAG : flag = fs + 34816 + pos),
    forall (FB : rw_cells asegs m flag [C1 (Z_to_bv 8 0)]),
    forall (j24 : word),
    forall (EF : F = fs + (36864 + 4194304) + pos * 1024),
    forall (J24 : rw_cells asegs m (F + 24) [C8 j24]),
    forall (j504 : word),
    forall (J504 : rw_cells asegs m (F + 1016) [C8 j504]),
    forall (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : word),
    forall (JL : 16%nat = 16%nat),
    forall (SH0 : rw_cells asegs m (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15]),
    forall (ATR : 140735332483072 <= ATOP <= 140737479966720),
    forall (Kd : bv_unsigned (Z_to_bv 8 0) = 0),
    forall (SHF : shad F = 2147450880 + F / 8),
    forall (SHD : shad F + 128 <= fs \/ fs + 11571200 <= shad F),
    forall (SHS : shad F + 128 <= bv_unsigned sp - 208),
    forall (SH0' : rw_cells asegs m1 (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15]),
    forall (MU : munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 32, fs + 40); (flag, flag + 1); (F + 24, F + 32); (F + 1016, F + 1024); (shad F, shad F + 128)] m m1),
    forall (HNT : rw_cells asegs m1 fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 (Z_to_bv 64 (h + i + 1)); CB 48 hs]),
    forall (FB' : rw_cells asegs m1 flag [C1 (Z_to_bv 8 1)]),
    forall (J24' : rw_cells asegs m1 (F + 24) [C8 sp]),
    forall (J504' : rw_cells asegs m1 (F + 1016) [C8 (Z_to_bv 64 flag)]),
    forall (x14 x15 x16 x17 x18 x19 x20 x21 : word),
    forall (RSF : rng RNG (shad F) 128),
    evtF asegs RNG (sm4g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 hs m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x19) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (shad F))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAUS.f___asan_stack_malloc_4 + 0x14c)))) (TNode (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 F)) (TNode TEmpty (Some s9) TEmpty)) (Some x14) (TNode (TNode TEmpty (Some s5) TEmpty) (Some x17) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x20) TEmpty) (Some sp) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 20)) TEmpty) (Some (Z_to_bv 64 F)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x18) (TNode TEmpty (Some x11) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrAUS.f___asan_stack_malloc_4 + 0x158))) fc None m1 (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 hs LO CEIL TP x13 i flag F m1 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 JL SH0 ATR Kd SHF SHD SHS SH0' MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21 RSF.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      do 6 zstep.
      lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
      release_frame FR0 ST9 (bv_unsigned sp).
      apply evtF_done. unfold sm4g_cpost.
      do 16 eexists. split; [reflexivity|].
      split; [exact WM|]. split; [exact MI2|]. split; [exact ST9|].
      left. exists i. split; [lia|]. split; [exact BUSY|].
      rewrite <- EPOS. replace (fs + 34816 + pos) with flag by lia. replace (fs + (36864 + 4194304) + pos * 1024) with F by lia.
      split; [reflexivity|]. split; [exact FB|]. split; [exact MU|]. split; [exact HNT|].
      split; [exact FB'|]. split; [exact J24'|]. split; [exact J504'|]. exact SH0'.
Qed.

Lemma stack_malloc4g_cspec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (FR : bvmap 5 word) fc (m : amem) (lo ctx t B v fs h : Z) (h0 h1 h2 h3 : word) (hs : list byte),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 208 -> ATOP <= lo ->
  tp = Z_to_bv 64 ATP ->
  rt_inited m ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  tlsga_cells m t B v (Z_to_bv 64 fs) ->
  rt_shbase m -> rt_layout m ->
  0 < ctx -> ctx + 4096 <= ATOP -> 0 < t -> t + 4096 <= ATOP -> iclr B 4096 -> B + 4096 <= ATOP -> 0 < v < 2^64 ->
  ablk fs (fs + 11571200) -> fs + 11571200 <= ATOP -> fs mod 4096 = 0 ->
  rw_cells asegs m fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 (Z_to_bv 64 h); CB 48 hs] -> 0 <= h < 2^64 ->
  rw_cells asegs m (fs + 88) [C8 (Z_to_bv 64 20)] -> rw_cells asegs m (fs + 96) [C1 (Z_to_bv 8 0)] ->
  sm4_slots m fs ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG B 4096 ->
  rng RNG fs 11571200 -> rng RNG (shad fs) (shlen 11571200) ->
  evtF asegs RNG (sm4g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 hs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 ASTKMALLOC4) fc None m (seg_rom asegs)).
Proof.
  intros until hs.
  intros MI ST LO CEIL TP INI TI TK T88 TSD CT TC SHB LAY CX0 CX1 T0 T1 BLO BHI V
         FLO FHI FAL HNT HB LOG NGC SL
         RIMG RSTK RCTX RT RB RFS RSH.
  pose proof (ablk_lin _ _ FLO) as (FLOL & _ & _ & _). unfold AIMG_HI in FLOL.
  pose proof TC as TC0. destruct TC as (REAL & DESC & DTVP & DTV1 & G50 & CF & GB0 & VERB & G08 & DV & BD & (tb & te & T48)).
  pose proof (munch_refl [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 32, fs + 40)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold AIMG_HI, AREAL_TLSGA, AFSDESC, ATP, ADTV, GOT_CFLAGS, ACFLAGS, ACF137, AVERB, ADTLSV, ATSDI, ATSDK, ATP88, ATSD, ASTKMALLOC4 in *.
  lit_in DTVP; lit_in DTV1.
  carve_frame 32%nat ST.
  do 5 zstep.
  zstep.
  zstep. zstep.
  zstep.
  zstep.
  box RCTX; box RT; box RB.
  call_sp tlsga_icpt_spec;
    first [ exact MI | exact ST | exact TP | reflexivity | exact INI | exact TI | exact TK | exact T88 | exact TSD | exact CT
          | (unfold tlsga_cells; repeat lazymatch goal with |- _ /\ _ => split end; first [eassumption | do 2 eexists; eassumption])
          | exact RIMG | (unbox RCTX; exact RCTX) | (unbox RT; exact RT) | (unbox RB; exact RB) | exact BLO
          | lia | solve_rng | idtac ].
  unbox RCTX; unbox RT; unbox RB.
  rename POST into ST. unfold ATP.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI2 end.
  zstep.
  zstep. if_cases Ka; zify_cond Ka; [exfalso; clear - Ka FLOL; lia|].
  zstep; rewrite zxb_lit by lia.
  zstep.
  zstep. if_cases Kb; zify_cond Kb; [| exfalso; clear - Kb; lia].
  zstep. zstep. zstep.
  zstep; lits.
  zstep. if_cases Kc; zify_cond Kc; [exfalso; clear - Kc; lia|].
  zstep. zstep. zstep. zstep. zstep.
  zstep.
  do 9 zstep.

  assert (LOOP : forall (d : nat) (i : Z) (t0' a5' a7' : word),
    d = Z.to_nat (1024 - i) -> 0 <= i < 1024 -> sm4_busy m fs h i ->
    evtF asegs RNG (sm4g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 hs m)
      (MS (mkR (Z_to_bv 64 (AddrAUS.f___asan_stack_malloc_4 + 0x24)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs)
               (Z_to_bv 64 (1024 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 34816))
               (Z_to_bv 64 1023) a5' (Z_to_bv 64 (h + 1024)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12)
          FR (Z_to_bv 64 (AddrAUS.f___asan_stack_malloc_4 + 0x94)) fc None x13 (seg_rom asegs))).
  { intros d. induction d as [|d IH]; intros i t0' a5' a7' HD HI BUSY; [lia|].
    zstep. zstep.
    rewrite (land_mask_mod4 (h + i)) by lia.
    remember (Z.land (h + i) 1023) as pos eqn:EPOS.
    assert (PB : 0 <= pos < 1024) by (subst pos; change 1023 with (Z.ones 10); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    destruct (SL pos PB) as ((fb & FB) & (j24 & J24) & (j504 & J504) & (js & JL & SH0)).
    remember (fs + 34816 + pos) as flag eqn:EFLAG.
    assert (FB' : rw_cells asegs x13 flag [C1 fb]).
    { eapply rw_cells_transport; [exact FB | exact MU | exact WM | cbn; lia]. }
    zstep.
    pose proof atop_range as ATR.
    zstep. if_cases Kd.
    {
      zify_cond Kd.
      assert (FB0 : fb = Z_to_bv 8 0).
      { apply bv_eq. rewrite Kd. reflexivity. }
      subst fb.
      remember (fs + (36864 + 4194304) + pos * 1024) as F eqn:EF.
      assert (J24' : rw_cells asegs x13 (F + 24) [C8 j24]).
      { eapply rw_cells_transport; [subst F; exact J24 | exact MU | exact WM | cbn; lia]. }
      assert (J504' : rw_cells asegs x13 (F + 1016) [C8 j504]).
      { eapply rw_cells_transport; [subst F; exact J504 | exact MU | exact WM | cbn; lia]. }
      assert (SHF : shad F = 2147450880 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      assert (SHD : shad F + 128 <= fs \/ fs + 11571200 <= shad F).
      { pose proof FLO as FLOB. unfold ablk, AIMG_HI, KLS in FLOB. rewrite SHF. subst F. clear - FLOB FHI PB ATR. lia. }
      assert (SHS : shad F + 128 <= bv_unsigned sp - 208).
      { rewrite SHF. clear - ATR CEIL LO FHI PB EF. Z.div_mod_to_equations. lia. }
      destruct js as [|q0 [|q1 [|q2 [|q3 [|q4 [|q5 [|q6 [|q7 [|q8 [|q9 [|q10 [|q11 [|q12 [|q13 [|q14 [|q15 [|q16 js]]]]]]]]]]]]]]]]]; cbn [length] in JL; try lia. cbn [map] in SH0.
      assert (SH0' : rw_cells asegs x13 (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15]).
      { eapply rw_cells_transport; [subst F; exact SH0 | exact MU | exact WM | cbn; lia]. }
      assert (MU2 : munch (sm4_W (bv_unsigned sp) fs flag F) m x13).
      { eapply munch_weaken; [| exact MU]. intros y Hy. unfold sm4_W in Hy. cbn in Hy |- *. tauto. }
      clear MU. rename MU2 into MU. unfold sm4_W in MU.
      zstep. zstep. zstep.
      zstep.
      zstep.
      zstep. zstep. zstep. zstep.
      zstep. zstep. zstep.
      match goal with |- context [Z_to_bv 64 (fs + 36864 + (4194304 + Z.shiftl pos 10))] =>
        replace (fs + 36864 + (4194304 + Z.shiftl pos 10)) with F by (rewrite Z.shiftl_mul_pow2 by lia; change (2^10) with 1024; lia) end.
      zstep. zstep.
      zstep.
      zstep. call m2sb_spec;
        first [ eassumption
              | (pose proof FLO as FLOB; unfold ablk, AIMG_HI, KLS in FLOB; rewrite unsigned_lit by (atop_facts; lia); unfold KLOW, KHIGH, KEND;
                 destruct FLOB as [FLOB|FLOB]; [left|right]; atop_facts; clear - FLOB FHI EF PB; lia)
              | idtac ].
      rewrite unsigned_lit by lia.
      zstep. zstep. zstep.
      assert (RSF : rng RNG (shad F) 128).
      { eapply rng_sub'; [exact RSH|]. rewrite SHF. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
        clear - FLOL FHI EF PB. Z.div_mod_to_equations. lia. }

      exact (sm4g_found_tail RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 hs LO CEIL TP x13 i flag F m1 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 JL SH0 ATR Kd SHF SHD SHS SH0' MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21 RSF). }
    {
      zify_cond Kd.
      assert (BUSY' : sm4_busy m fs h (i + 1)).
      { intros j Hj. destruct (Z.eq_dec j i) as [->|NE]; [| apply BUSY; lia].
        exists fb. split; [| intros E; apply Kd; rewrite E; reflexivity].
        rewrite <- EPOS, <- EFLAG. apply (rw_C1_high m flag fb FB). lia. }
      zstep. zstep.
      rewrite sm_swrap32_small by lia.
      zstep. if_cases Ke; zify_cond Ke.
      {
        replace (h + i + 1) with (h + (i + 1)) by lia.
        replace (1024 - i + -1) with (1024 - (i + 1)) by lia.
        try rewrite Z.mod_small in Ke by lia.
        eapply (IH (i + 1)); [lia | lia | exact BUSY']. }
      {
        try rewrite Z.mod_small in Ke by lia.
        assert (I16 : i = 1023) by lia. subst i.
        zstep. zstep.
        do 6 zstep.
        lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
        lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI9 end.
        release_frame FR0 ST9 (bv_unsigned sp).
        apply evtF_done. unfold sm4g_cpost.
        do 16 eexists. split; [reflexivity|].
        split; [exact WM|]. split; [exact MI9|]. split; [exact ST9|].
        right. split; [reflexivity|]. split; [exact BUSY'|]. split; [exact MU| exact HNT]. } } }
  replace (Z_to_bv 64 h) with (Z_to_bv 64 (h + 0)) by (f_equal; lia).
  eapply (LOOP (Z.to_nat 1024) 0); [reflexivity | lia | intros j Hj; lia].
Qed.

End CANSEC1.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac InitMem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells AProto ABase ABytes AMalloc_iface ADepot_iface ARep ALayout AHeapP ARepExt FsKit AFake_iface F_tlsga F_m2s_b AFake_sm0 AFake_sm2 AFake_arep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import SmKit6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma hblk4_split : forall m A (h0 h1 h2 : word) hs,
  rw_cells asegs m A [C8 h0; C8 h1; C8 h2; CB 64 hs] ->
  exists (h3 w : word) hs', rw_cells asegs m A [C8 h0; C8 h1; C8 h2; C8 h3; C8 w; CB 48 hs'].
Proof.
  intros m A h0 h1 h2 hs H. pose proof H as H0. destruct H0 as [[WF _] _]. cbn in WF.
  assert (LH : length hs = 64%nat) by tauto.
  exists (le_bytes_to_word (firstn 8 hs)), (le_bytes_to_word (firstn 8 (skipn 8 hs))), (skipn 8 (skipn 8 hs)).
  eapply rw_cells_recast; [exact H | | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_skipn, LH. repeat split; try reflexivity; tauto.
  - cbn [cells_bytes cbytes]. rewrite !le8_of_bytes by (rewrite ?length_firstn, ?length_skipn; lia).
    rewrite !app_nil_r, !firstn_skipn. reflexivity.
Qed.

Lemma hblk4_join : forall m A (h0 h1 h2 h3 w : word) hs',
  rw_cells asegs m A [C8 h0; C8 h1; C8 h2; C8 h3; C8 w; CB 48 hs'] -> exists hs, rw_cells asegs m A [C8 h0; C8 h1; C8 h2; CB 64 hs].
Proof.
  intros m A h0 h1 h2 h3 w hs' H. pose proof H as H0. destruct H0 as [[WF _] _]. cbn in WF.
  assert (LH : length hs' = 48%nat) by tauto.
  exists (le8 h3 ++ le8 w ++ hs'). eapply rw_cells_recast; [exact H | | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, LH. repeat split; try reflexivity; tauto.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section S.
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC).

Definition sm4g_postP (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (F : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 F) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp) /\ wmono asegs m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ munch [(bv_unsigned sp - 208, bv_unsigned sp); (al_fake L, al_fake L + FAKESZ);
              (shad (al_fake L), shad (al_fake L) + shlen FAKESZ)] m m'

    /\ (forall a, 0 <= a < 2^64 -> (in_block LB a \/ exists a', in_fake LB a' /\ a = shad a') ->
          m' (Z_to_bv 64 a) = m (Z_to_bv 64 a))

    /\ ((F = 0 /\ AHEAP_P (AH DI AQ ASEC) L RNG st LB m'
         /\ (forall pos, 0 <= pos < fk_nframes 4 -> In (mkABlock (ABFake 4) (fk_frame L 4 pos) (fk_fsize 4)) LB))
        \/ (0 < F /\ F mod 64 = 0 /\ ablk F (F + 1024)
            /\ AHEAP_P (AH DI AQ ASEC) L RNG st (mkABlock (ABFake 4) F 1024 :: LB) m'
            /\ (exists (j0 j1 j2 : word) (junk : list byte),
                  rw_cells asegs m' F [C8 j0; C8 j1; C8 j2; CB 992 junk; C8 (Z_to_bv 64 (fflag L 4 F))])
            /\ rw_cells asegs m' (shad F) (map C8 (repeat (Z_to_bv 64 0) 16)))).

Theorem stack_malloc_4_gPw : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
  AHEAP_P (AH DI AQ ASEC) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - SM_STACK ->
  bv_unsigned sp <= al_top L ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> afake_rng L RNG ->
  evtF asegs RNG (sm4g_postP L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 ASTKMALLOC4) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros AHP MI ST BOT LO SPT TP RSTK RIMG (RF & RSH & RD).
  pose proof AHP as (ALO & ARNG & [X [AR BL]] & HFK). cbn [AH ah_fake] in HFK.
  pose proof HFK as (G & CE & (h0 & h1 & h2 & hs & HNT) & LOG & NGC & DC1 & DC2 & FL & LV).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
  pose proof (ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4). pose proof G5 as (G5s & G5i & G5l). pose proof G7 as (G7s & G7i & G7l).
  unfold sclr, KLS in G5s, G7s. pose proof G7i as G7I. unfold iclr, AIMG_LO in G7I. pose proof atop_range as ATR.
  destruct CE as (REAL & DTVP & DV & DTV1 & BD & CF & VERB & T48).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4). pose proof (alayout_t_lin L ALO) as (TL5 & _).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_stack L ALO) as (SK1 & SK2 & SK3).
  destruct (AREP_cells DI AQ ASEC L st X m AR) as (R2 & R11 & R13 & R14 & R15 & R16 & R24 & R25 & R28 & RR).
  pose proof (relro_word m (addr! (AddrAUS.sec_got_lo + 0xb0)) AddrAUS.d__ZN11__sanitizer17current_verbosityE RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity)) as GB0.
  pose proof (relro_word m (addr! (AddrAUS.sec_got_lo + 0xd50)) 8 RR ltac:(unfold ARELRO_LO; lia) ltac:(unfold ARELRO_HI; lia) ltac:(vm_compute; reflexivity)) as G08.
  assert (DESC : rw_cells asegs m AFSDESC [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]).
  { unfold AFSDESC. apply (proj2 (rw_cells_app asegs m (addr! (AddrAUS.sec_got_lo + 0xd40)) [C8 (Z_to_bv 64 1)] [C8 (Z_to_bv 64 18446744073709549568)])).
    split; [| cbn]; (apply relro_word; [exact RR| unfold ARELRO_LO; lia| unfold ARELRO_HI; lia| vm_compute; reflexivity]). }
  unfold FAKESZ, KHIGH, AIMG_HI, SM_STACK in *.
  destruct (hblk4_split _ _ _ _ _ _ HNT) as (h3 & hw & hs3 & HNT3).
  set (h := bv_unsigned hw).
  assert (HB : 0 <= h < 2^64) by (subst h; apply bv_unsigned_in_range).
  assert (SHS : shad (al_fake L) = 2147450880 + (al_fake L) / 8 /\ shlen 11571200 = (1048576 + 262144 + 131072 + 4096 + 512)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. split; reflexivity. }
  destruct SHS as [SHS SHL]. rewrite SHL in *.

  assert (SL : sm4_slots m (al_fake L)).
  { intros p Hp.
    assert (SHP : shad (al_fake L + (36864 + 4194304) + p * 1024) = 2147450880 + (al_fake L + (36864 + 4194304) + p * 1024) / 8)
      by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    split; [apply c1_of_dc; apply (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) _ 1 DC1); lia|].
    split; [apply c8_of_dc; apply (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) _ 8 DC1); lia|].
    split; [apply c8_of_dc; apply (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) _ 8 DC1); lia|].
    apply c8s_of_dc6a; [rewrite SHP; clear - G1 GL1 G3 Hp ATR; Z.div_mod_to_equations; lia|].
    apply (dc_sub m (shad (al_fake L)) (1048576 + 262144 + 131072 + 4096 + 512) _ _ DC2); rewrite ?SHP, ?SHS;
      clear - G1 GL1 G3 Hp ATR; Z.div_mod_to_equations; lia. }
  destruct (c8c8_of_dc m _ T48) as (tb & te & T48').
  assert (HNT' : rw_cells asegs m (al_fake L) [C8 h0; C8 h1; C8 h2; C8 h3; C8 (Z_to_bv 64 h); CB 48 hs3]) by (subst h; rewrite Z_to_bv_bv_unsigned; exact HNT3).
  pose proof ARNG as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
  clearbody h.
  eapply evtF_mono.
  { eapply (stack_malloc4g_cspec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc m lo (al_ctx L) (al_t L) (al_dtls L) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP (al_fake L) h h0 h1 h2 h3 hs3);
      try exact MI; try exact ST; try exact TP; try exact SL; try exact HNT'; try eassumption; try reflexivity; try (unfold AIMG_HI; lia); try (lazymatch goal with |- 0 < ATP < _ => unfold ATP; lia end).
    all: try (unfold tlsga_cells; split; [exact REAL|]; split; [exact DESC|]; split; [exact DTVP|]; split; [exact DTV1|];
      split; [exact R2|]; split; [exact CF|]; split; [exact GB0|]; split; [exact VERB|]; split; [exact G08|];
      split; [exact DV|]; split; [exact BD|]; exists tb, te; exact T48').
    all: try (eapply rng_sub'; [exact RSTK| lia]).
    all: try (eapply rng_sub'; [exact A3| lia]). }
  cbv beta. intros ms' PO.
  destruct PO as (y0 & y1 & y2 & ya0 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m' & -> & WM & MI' & ST' & PO).

  assert (WBIG : forall W, Forall (fun iv => (bv_unsigned sp - 208 <= fst iv /\ snd iv <= bv_unsigned sp)
                                          \/ (al_fake L <= fst iv /\ snd iv <= al_fake L + 11571200)
                                          \/ (shad (al_fake L) <= fst iv /\ snd iv <= shad (al_fake L) + (1048576 + 262144 + 131072 + 4096 + 512))) W ->
             munch W m m' ->
             munch [(bv_unsigned sp - 208, bv_unsigned sp); (al_fake L, al_fake L + 11571200);
                    (shad (al_fake L), shad (al_fake L) + (1048576 + 262144 + 131072 + 4096 + 512))] m m').
  { intros W HW MUW. eapply munch_weaken; [| exact MUW]. intros y Hy. cbn [outside] in Hy. clear MUW.
    induction HW as [|[lo' hi'] W' Hiv HW' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in Hiv. split; [clear - Hiv Hy; lia| exact IH]. }
  Local Ltac xport H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; lia].
  Local Ltac xportk H MU WM K := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; first [K; lia | lia]].
  destruct PO as [(i & Hi & BUSY & EA0 & FL0 & MU & HNT2 & FL1 & F24' & F504' & SH') | (EA0 & BUSY & MU & HNT2)].
  -
    remember (Z.land (h + i) 1023) as pos eqn:POS.
    remember (al_fake L + 34816 + pos) as flag eqn:HFLAG.
    remember (al_fake L + (36864 + 4194304) + pos * 1024) as F eqn:HFF.
    assert (PB : 0 <= pos < 1024) by (subst pos; change 1023 with (Z.ones 10); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    assert (EFL : flag = fk_flag L 4 pos) by (subst flag; unfold fk_flag, fk_flags; change (32768 - 2 ^ (15 - 4)) with 30720; lia).
    assert (EFR : F = fk_frame L 4 pos) by (subst F; unfold fk_frame, fk_frames, fk_fsize; change (2 ^ (6 + 4)) with 1024; lia).
    assert (EFF : fflag L 4 F = flag) by (rewrite EFR, fflag_frame, <- EFL by lia; reflexivity).
    assert (SHF : shad F = 2147450880 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHB : shad (al_fake L) + (524288 + 4096 + 512) + 128 * pos = shad F /\ shad F + 128 <= shad (al_fake L) + (1048576 + 262144 + 131072 + 4096 + 512) /\ shad F + 128 <= 17594333495296).
    { rewrite SHF, SHS. subst F. clear - G1 GL1 G3 PB ATR. Z.div_mod_to_equations. lia. }
    destruct SHB as (SB1 & SB2 & SB3).
    assert (SHD : shad F + 128 <= al_fake L \/ al_fake L + 11571200 <= shad F).
    { pose proof G2 as G2c. unfold ablk, AIMG_HI, KLS in G2c. rewrite SHF. subst F. clear - G2c G3 PB ATR. lia. }
    assert (F64 : F mod 64 = 0) by (rewrite EFR; apply fk_frame_al64; [exact G1| lia]).

    assert (FLM : m (wa flag) = Some (Z_to_bv 8 0)) by (apply (rw_C1_high m flag _ FL0); lia).
    assert (NOTIN : ~ In (mkABlock (ABFake 4) F 1024) LB).
    { intros Hin. destruct (LV 4 F 1024 Hin) as (_ & _ & pos' & Hp' & HF' & B1).
      assert (pos' = pos) as ->.
      { rewrite EFR in HF'. unfold fk_frame, fk_fsize in HF'. change (2 ^ (6 + 4)) with 1024 in HF'. lia. }
      rewrite <- EFL, FLM in B1. assert (E01 : Z_to_bv 8 0 = Z_to_bv 8 1) by congruence. apply (f_equal bv_unsigned) in E01. vm_compute in E01. discriminate. }
    assert (MU' : munch [(bv_unsigned sp - 208, bv_unsigned sp); (al_fake L + 32, al_fake L + 40); (flag, flag + 1); (F + 24, F + 32);
                         (F + 1016, F + 1024); (2147450880 + F / 8, 2147450880 + F / 8 + 128)] m m').
    { unfold sm4_W in MU. rewrite SHF in MU. exact MU. }
    assert (OUT : forall a, 0 <= a < 2^64 ->
              ~ (bv_unsigned sp - 208 <= a < bv_unsigned sp) -> ~ ((al_fake L) + 32 <= a < (al_fake L) + 40) -> a <> flag ->
              ~ (F + 24 <= a < F + 32) -> ~ (F + 1016 <= a < F + 1024) -> ~ (2147450880 + F / 8 <= a < 2147450880 + F / 8 + 128) ->
              m' (wa a) = m (wa a)).
    { intros a Ha N1 N2 N3 N4 N5 N6. apply MU'. rewrite wa_unsigned by lia. cbn [outside]. repeat split; lia. }
    assert (AR' : AREP (AH DI AQ ASEC) L st X m').
    { eapply (AREP_frame_ext' DI AQ ASEC HL L st X m m' _ ALO AR MU' WM). atop_facts.
      apply Forall_cons; [cbn [fst snd]; intros _; right; right; lia|].
      apply Forall_cons; [cbn [fst snd]; intros _; left; lia|].
      apply Forall_cons; [cbn [fst snd]; intros _; left; lia|].
      apply Forall_cons; [cbn [fst snd]; intros _; left; lia|].
      apply Forall_cons; [cbn [fst snd]; intros _; left; lia|].
      apply Forall_cons; [cbn [fst snd]; intros _; right; left; rewrite <- SHF; lia|].
      apply Forall_nil. }
    assert (HFK' : AFAKE L (mkABlock (ABFake 4) F 1024 :: LB) m').
    { split; [exact G|]. split.
      { unfold afake_cells. split; [xport REAL MU' WM|]. split; [xport DTVP MU' WM|]. split; [xport DV MU' WM|]. split; [xport DTV1 MU' WM|].
        split; [xportk BD MU' WM ltac:(clear -G5s G6 G9 G3 GL1 BOT LO SPT HFLAG HFF PB SHF SB1 SB3 SHD ATR)|]. split; [xport CF MU' WM|]. split; [xport VERB MU' WM|]. eapply dc_at_any2; [exact T48| exact WM| clear -G7I; lia]. }
      split; [destruct (hblk4_join _ _ _ _ _ _ _ _ HNT2) as (hs' & HJ); do 4 eexists; exact HJ|].
      split; [xportk LOG MU' WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|]. split; [xportk NGC MU' WM ltac:(clear -G3 GL1 BOT LO SPT HFLAG HFF PB SHF SHD ATR)|].
      split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
      split; [eapply dc_at_any; [exact DC2| exact WM| lia]|].
      split.
      - intros c pos' b Hc Hp Hb NZ.
        destruct (Z.eq_dec c 4) as [->|NC]; [destruct (Z.eq_dec pos' pos) as [->|NP]|].
        + left. rewrite <- EFR. unfold fk_fsize. reflexivity.
        + right. pose proof (fk_flags_disjoint L 4 pos' 4 pos Hc Hp Hc ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L 4 pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
        + right. pose proof (fk_flags_disjoint L c pos' 4 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) ltac:(congruence)) as NE.
          rewrite <- EFL in NE. pose proof (fk_flag_range L c pos' Hc Hp) as FRG.
          rewrite OUT in Hb by (first [clear -FRG NE Hb G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). eapply FL; eauto.
      - intros c F' n' [E|Hin].
        + injection E as <- <- <-. split; [unfold FK_NCLS; lia|]. split; [reflexivity|].
          exists pos. split; [unfold fk_nframes; cbn; lia|]. split; [exact EFR|].
          rewrite <- EFL. try rewrite <- HFLAG in FL1. apply (rw_C1_high m' flag _ FL1). lia.
        + destruct (LV c F' n' Hin) as (Hc & Hn & pos' & Hp & HF' & B1).
          split; [exact Hc|]. split; [exact Hn|]. exists pos'. split; [exact Hp|]. split; [exact HF'|].
          assert (NE : fk_flag L c pos' <> flag).
          { rewrite EFL. apply (fk_flags_disjoint L c pos' 4 pos Hc Hp ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia)).
            intros E. injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn in Hin. unfold fk_fsize in Hin.
            change (2 ^ (6 + 4)) with 1024 in Hin. exact Hin. }
          pose proof (fk_flag_range L c pos' Hc Hp) as FRG. rewrite OUT by (first [clear -FRG NE G1 G3 GL1 GL2 GL3 GL4 BOT LO SPT HFF HFLAG PB SHD SHF ATR; unfold FAKESZ in *; lia | unfold FAKESZ in *; lia]). exact B1. }
    assert (BL' : ablocks L st X (mkABlock (ABFake 4) F 1024 :: LB)).
    { destruct BL as (B1 & B2 & B3 & B4). split; [|split; [|split]].
      - intros p A n [E|Hin]; [discriminate| exact (B1 p A n Hin)].
      - intros c A n [E|Hin]; [| exact (B2 c A n Hin)]. injection E as <- <- <-. unfold FAKESZ in *; lia.
      - cbn. exact B3.
      - constructor; [exact NOTIN| exact B4]. }

    assert (LIVE : forall z, in_fake LB z -> al_fake L + 36864 <= z < al_fake L + 11571200 /\ ~ (F <= z < F + 1024)).
    { intros z (c' & FA & fn & Hin & Hr).
      pose proof (afake_lb L LB m c' FA fn HFK Hin) as (Hc' & Hn' & Np' & _ & X1 & X2 & _ & _ & pos' & Hp' & HF' & _).
      assert (NEQ : (c', pos') <> (4, pos)).
      { intros E; injection E as -> ->. apply NOTIN. rewrite EFR, <- HF'. rewrite Hn' in Hin. unfold fk_fsize in Hin.
        change (2 ^ (6 + 4)) with 1024 in Hin. exact Hin. }
      pose proof (fk_frames_disjoint L c' pos' 4 pos Hc' Hp' ltac:(unfold FK_NCLS; lia) ltac:(unfold fk_nframes; cbn; lia) NEQ) as DJ.
      rewrite <- HF', <- EFR, <- Hn' in DJ. change (fk_fsize 4) with 1024 in DJ. unfold FAKESZ in *. clear - X1 X2 Hr DJ. lia. }
    assert (SHL0 : 2147450880 <= shad F) by (rewrite SHF; pose proof (Z.div_pos F 8 ltac:(lia) ltac:(lia)); lia).
    assert (G2c : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= al_fake L /\ al_fake L + 11571200 <= 2147446784) \/
                  (17594333495296 <= al_fake L /\ al_fake L + 11571200 <= ATOP)) by (pose proof G2 as G2c; unfold ablk, KLS in G2c; exact G2c).
    assert (LIVEB : forall z, in_block LB z ->
              z < ATOP /\ (z < al_fake L \/ al_fake L + 36864 <= z) /\ ~ (F <= z < F + 1024) /\
              (z < 2147446784 \/ 17594333495296 <= z)).
    { intros z (b & Hin & Hr). destruct b as [[p|c'] A' n']; cbn [ab_addr ab_size] in Hr.
      - pose proof (AHEAP_P_hb_range _ L RNG st LB m p A' n' AHP Hin) as (Q1 & Q2 & Q3 & Q4).
        pose proof (AHEAP_P_hb_fake _ L RNG st LB m p A' n' AHP Hin) as D.
        unfold ablk, AIMG_HI, KLS in Q1. clear - Q1 Q2 Q3 D Hr HFF PB G3. lia.
      - destruct (LIVE z (ex_intro _ c' (ex_intro _ A' (ex_intro _ n' (conj Hin Hr))))) as [L1 L2].
        clear - L1 L2 G2c G3. lia. }
    assert (FKK : forall a, 0 <= a < 2^64 -> (in_block LB a \/ exists a', in_fake LB a' /\ a = shad a') ->
                    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
    { intros a Ha Hf. change (Z_to_bv 64 a) with (wa a).
      assert (F8 : 0 <= F / 8) by (apply Z.div_pos; lia).
      assert (SFH : 2147450880 + F / 8 + 128 <= 17594333495296) by (clear - HFF PB G3 ATR; Z.div_mod_to_equations; lia).
      destruct Hf as [IF | (a' & IF & ->)].
      - destruct (LIVEB a IF) as (L1 & L2 & L3 & L4).
        remember (F / 8) as f8 eqn:EF8.
        apply OUT; clear - Ha L1 L2 L3 L4 G3 BOT LO HFLAG HFF PB F8 SFH ATR; lia.
      - destruct (LIVE a' IF) as [L1 L2].
        assert (QA8 : 0 <= a' / 8) by (apply Z.div_pos; lia).
        assert (SHA : shad a' = 2147450880 + a' / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        assert (SAB : 2147450880 + a' / 8 + 1 <= 2147450880 + F / 8 \/ 2147450880 + F / 8 + 128 <= 2147450880 + a' / 8).
        { clear - L2 F64 L1. Z.div_mod_to_equations. lia. }
        assert (SAT : 2147450880 + a' / 8 < 17594333495296) by (clear - L1 G3 ATR; Z.div_mod_to_equations; lia).
        rewrite SHA in Ha |- *.
        remember (F / 8) as f8 eqn:EF8. remember (a' / 8) as q eqn:EQ.
        apply OUT; clear - Ha L1 L2 G2c G3 BOT LO HFLAG HFF PB F8 SFH ATR QA8 SAB SAT; lia. }
    unfold sm4g_postP. exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
    split; [rewrite EA0; try rewrite <- POS; try rewrite <- HFF; reflexivity|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact WM|].
    split.
    { intros x Hx. lazymatch type of MU' with munch ?W _ _ => destruct (outside_or_in6a W (bv_unsigned x)) as [O|(l & hh & IN & R)] end; [rewrite (MU' x O); exact Hx|].
      pose proof (bv_unsigned_in_range 64 x) as XR.
      rewrite <- (Z_to_bv_bv_unsigned x). change (Z_to_bv 64 (bv_unsigned x)) with (wa (bv_unsigned x)).
      rewrite SHF in SH'.
      cbn [In] in IN. destruct IN as [E|[E|[E|[E|[E|[E|[]]]]]]]; injection E as <- <-.
      - eapply stk_some6a; [exact ST' | lia | lia].
      - eapply rwc_some6a; [exact HNT2 | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some6a; [exact FL1 | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some6a; [exact F24' | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some6a; [exact F504' | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia].
      - eapply rwc_some6a; [exact SH' | rewrite cells_size_c8s6a, repeat_length; cbn [Nat.mul Nat.add Z.of_nat]; lia | lia]. }
    split.
    { eapply WBIG; [| exact MU'].
      apply Forall_cons; [cbn [fst snd]; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; right; rewrite <- SHF; lia|].
      apply Forall_nil. }
    split; [exact FKK|].
    right. split; [lia|]. split; [exact F64|]. split; [eapply ablk_sub; [exact G2| clear - HFF PB; lia| clear - HFF PB; lia]|].
    split; [split; [exact ALO|]; split; [exact ARNG|]; split; [exists X; split; [exact AR'| exact BL']|]; cbn [AH ah_fake]; exact HFK'|].
    split.
    {
      pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) F 24 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ0.
      pose proof (dc_sub m ((al_fake L) + 4096) (11571200 - 4096) (F + 32) 984 DC1 ltac:(lia) ltac:(lia) ltac:(lia)) as DJ1.
      pose proof (dc_at_any m m' F 24 DJ0 WM ltac:(lia)) as DJ0'.
      pose proof (dc_at_any m m' (F + 32) 984 DJ1 WM ltac:(lia)) as DJ1'.
      destruct (dc_take m' F 24 8 DJ0' ltac:(lia)) as [DW0 DW12]. replace (24 - 8) with 16 in DW12 by reflexivity.
      destruct (c8_of_dc m' F DW0) as [j0 J0]. destruct (c8c8_of_dc m' (F + 8) DW12) as (j1 & j2 & J12).
      destruct DJ1' as [junk1 J1]. change (Z.to_nat 984) with 984%nat in J1.
      assert (LJ : length junk1 = 984%nat) by (destruct J1 as [[[WF _] _] _]; cbn in WF; lia).
      exists j0, j1, j2, (le8 sp ++ junk1).
      rewrite EFF.
      apply (proj2 (rw_cells_app asegs m' F [C8 j0] _)). split; [exact J0|]. cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app asegs m' (F + Z.of_nat 8) [C8 j1; C8 j2] _)). split; [replace (F + Z.of_nat 8) with (F + 8) by lia; exact J12|].
      cbn [cells_size csize Nat.add].
      apply (proj2 (rw_cells_app asegs m' (F + Z.of_nat 8 + Z.of_nat 16) [CB 992 (le8 sp ++ junk1)] _)). split.
      - replace (F + Z.of_nat 8 + Z.of_nat 16) with (F + 24) by lia.
        eapply rw_cells_recast; [apply (proj2 (rw_cells_app asegs m' (F + 24) [C8 sp] [CB 984 junk1])); split; [exact F24'|];
          cbn [cells_size csize Nat.add]; replace (F + 24 + Z.of_nat 8) with (F + 32) by lia; exact J1 | | |].
        + cbn [cells_wf cell_wf]. rewrite length_app, length_le8, LJ. split; [reflexivity| exact I].
        + cbn [cells_bytes cbytes app]. rewrite <- app_assoc. cbn [app]. rewrite !app_nil_r. reflexivity.
        + reflexivity.
      - cbn [cells_size csize Nat.add]. replace (F + Z.of_nat 8 + Z.of_nat 16 + Z.of_nat 992) with (F + 1016) by lia. exact F504'. }
    exact SH'.
  -
    assert (OUT : forall a, 0 <= a < 2^64 -> ~ (bv_unsigned sp - 208 <= a < bv_unsigned sp) -> ~ ((al_fake L) + 32 <= a < (al_fake L) + 40) ->
              m' (wa a) = m (wa a)).
    { intros a Ha N1 N2. apply MU. rewrite wa_unsigned by lia. cbn [outside]. repeat split; lia. }
    assert (AR' : AREP (AH DI AQ ASEC) L st X m').
    { eapply (AREP_frame_ext' DI AQ ASEC HL L st X m m' _ ALO AR MU WM). atop_facts.
      apply Forall_cons; [cbn [fst snd]; intros _; right; right; lia|].
      apply Forall_cons; [cbn [fst snd]; intros _; left; lia|].
      apply Forall_nil. }
    assert (HFK' : AFAKE L LB m').
    { split; [exact G|]. split.
      { unfold afake_cells. split; [xport REAL MU WM|]. split; [xport DTVP MU WM|]. split; [xport DV MU WM|]. split; [xport DTV1 MU WM|].
        split; [eapply rw_cells_transport; [exact BD| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add length]; clear -G5s G6 G9 G3 GL1 BOT LO SPT ATR; lia]|].
        split; [xport CF MU WM|]. split; [xport VERB MU WM|]. eapply dc_at_any2; [exact T48| exact WM| clear -G7I; lia]. }
      split; [destruct (hblk4_join _ _ _ _ _ _ _ _ HNT2) as (hs' & HJ); do 4 eexists; exact HJ|].
      split; [xport LOG MU WM|]. split; [xport NGC MU WM|].
      split; [eapply dc_at_any; [exact DC1| exact WM| lia]|].
      split; [eapply dc_at_any; [exact DC2| exact WM| lia]|].
      split.
      - intros c pos' b Hc Hp Hb NZ. pose proof (fk_flag_range L c pos' Hc Hp) as FRG.
        rewrite OUT in Hb by (unfold FAKESZ in *; lia). eapply FL; eauto.
      - intros c F' n' Hin. destruct (LV c F' n' Hin) as (Hc & Hn & pos' & Hp & HF' & B1).
        split; [exact Hc|]. split; [exact Hn|]. exists pos'. split; [exact Hp|]. split; [exact HF'|].
        pose proof (fk_flag_range L c pos' Hc Hp) as FRG. rewrite OUT by (unfold FAKESZ in *; lia). exact B1. }
    assert (G2c : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= al_fake L /\ al_fake L + 11571200 <= 2147446784) \/
                  (17594333495296 <= al_fake L /\ al_fake L + 11571200 <= ATOP)) by (pose proof G2 as G2c; unfold ablk, KLS in G2c; exact G2c).
    assert (FKK : forall a, 0 <= a < 2^64 -> (in_block LB a \/ exists a', in_fake LB a' /\ a = shad a') ->
                    m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
    { intros a Ha Hf. change (Z_to_bv 64 a) with (wa a).
      assert (LIVE0 : forall z, in_fake LB z -> al_fake L + 36864 <= z < al_fake L + 11571200).
      { intros z (c' & FA & fn & Hin & Hr). pose proof (afake_lb L LB m c' FA fn HFK Hin) as (_ & _ & _ & _ & X1 & X2 & _).
        unfold FAKESZ in *. lia. }
      destruct Hf as [IF | (a' & IF & ->)].
      - destruct IF as (b & Hin & Hr). destruct b as [[p|c'] A' n']; cbn [ab_addr ab_size] in Hr.
        + pose proof (AHEAP_P_hb_range _ L RNG st LB m p A' n' AHP Hin) as (Q1 & Q2 & Q3 & Q4).
          pose proof (AHEAP_P_hb_fake _ L RNG st LB m p A' n' AHP Hin) as D.
          apply OUT; clear - Ha Q3 D Hr G3 BOT LO ATR; lia.
        + pose proof (LIVE0 a (ex_intro _ c' (ex_intro _ A' (ex_intro _ n' (conj Hin Hr))))) as L1.
          apply OUT; clear - Ha L1 G3 BOT LO ATR; lia.
      - pose proof (LIVE0 a' IF) as L1.
        assert (QA8 : 0 <= a' / 8) by (apply Z.div_pos; lia).
        assert (SHA : shad a' = 2147450880 + a' / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        assert (SAT : 2147450880 + a' / 8 < 17594333495296) by (clear - L1 G3 ATR; Z.div_mod_to_equations; lia).
        rewrite SHA in Ha |- *. remember (a' / 8) as q eqn:EQ.
        apply OUT; clear - Ha L1 G2c G3 BOT LO ATR QA8 SAT; lia. }
    unfold sm4g_postP. exists 0, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
    split; [rewrite EA0; reflexivity|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact WM|].
    split.
    { intros x Hx. lazymatch type of MU with munch ?W _ _ => destruct (outside_or_in6a W (bv_unsigned x)) as [O|(l & hh & IN & R)] end; [rewrite (MU x O); exact Hx|].
      pose proof (bv_unsigned_in_range 64 x) as XR.
      rewrite <- (Z_to_bv_bv_unsigned x). change (Z_to_bv 64 (bv_unsigned x)) with (wa (bv_unsigned x)).
      cbn [In] in IN. destruct IN as [E|[E|[]]]; injection E as <- <-.
      - eapply stk_some6a; [exact ST' | lia | lia].
      - eapply rwc_some6a; [exact HNT2 | cbn [cells_size csize Nat.add Z.of_nat]; lia | lia]. }
    split; [eapply WBIG; [| exact MU];
            apply Forall_cons; [cbn [fst snd]; left; lia|]; apply Forall_cons; [cbn [fst snd]; right; left; lia|];
            apply Forall_nil|].
    split; [exact FKK|]. left. split; [reflexivity|].
    split.
    { split; [exact ALO|]. split; [exact ARNG|]. split; [exists X; split; [exact AR'| exact BL]|]. cbn [AH ah_fake]. exact HFK'. }

    intros pos Hp. unfold fk_nframes in Hp. change (2 ^ (14 - 4)) with 1024 in Hp.
    pose proof (Z.mod_pos_bound (pos - h) 1024 ltac:(lia)) as JB.
    destruct (BUSY ((pos - h) mod 1024) JB) as (b & Hb & NZ).
    assert (EP : Z.land (h + (pos - h) mod 1024) 1023 = pos).
    { change 1023 with (Z.ones 10). rewrite Z.land_ones by lia. change (2 ^ 10) with 1024.
      rewrite Z.add_mod_idemp_r by lia. replace (h + (pos - h)) with pos by lia. apply Z.mod_small. lia. }
    rewrite EP in Hb.
    apply (FL 4 pos b); [unfold FK_NCLS; lia | unfold fk_nframes; change (2 ^ (14 - 4)) with 1024; lia | | exact NZ].
    replace (fk_flag L 4 pos) with (al_fake L + 34816 + pos)
      by (unfold fk_flag, fk_flags; change (32768 - 2 ^ (15 - 4)) with 30720; lia).
    exact Hb.
Qed.

Corollary stack_malloc_4_gP : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
  AHEAP_P (AH DI AQ ASEC) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - SM_STACK ->
  bv_unsigned sp <= al_top L ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> afake_rng L RNG ->
  evtF asegs RNG (sm4g_postP L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 ASTKMALLOC4) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros AHP MI ST BOT LO SPT TP RSTK RIMG RF.
  apply stack_malloc_4_gPw; try assumption. eapply rng_sub'; [exact RSTK| lia].
Qed.

End S.
End CANSEC1.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem Frame Arr MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg AFake_iface AFake_sm0 AFake_arep ARep AHeapP AInstance ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA Sm6a_0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import FrameOccA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG.
Context {rc : runConstT}.

Theorem stack_malloc_occ4_AHI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameOcc4SAU.stack_malloc_occ4
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstance.AHI).
Proof.

  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameOcc4SAU.stack_malloc_occ4.
  intros L RNG st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc n lo AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn A0 TP LOLE RLO RIMG RF FREE.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.RunDraw.atop_range as ATR.
  unfold FrameA.SM_STK in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m (bv_unsigned sp - 4096) (bv_unsigned sp))
    by (replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia;
        apply Sm6a_0.sm_mapped_stk; [exact MAP | lia | lia]).
  replace (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f___asan_stack_malloc_4) with (Z_to_bv 64 ASTKMALLOC4) by (apply bv_eq; reflexivity).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  { apply (stack_malloc_4_gP _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstance.AHI_laws L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc m st LB (bv_unsigned sp - 4096) AHP0 MI STK);
    [ lia | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_arep.SM_STACK; lia | lia
    | rewrite TP; apply bv_eq; reflexivity
    | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact RLO | lia] | exact RIMG | exact RF ]. }
  cbv beta. intros ms' PO.
  destruct PO as (F & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m'
                  & EQ & MI' & ST' & WM & GROW & MUB & FKK & BR).
  destruct BR as [(F0 & _ & ALL) | (FP & F64 & FAB & AH' & FRM & SH')].
  { exfalso. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SmOcc6a.sm_free_contra L LB _ FREE ALL). }
  pose proof HFK as (GE & _).
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  unfold smocc_post, FrameA.SM_STK. exists F, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m'.
  split; [exact EQ|].
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold FrameA.fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen 11571200) with (1048576 + 262144 + 131072 + 4096 + 512).
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen 11571200) with (1048576 + 262144 + 131072 + 4096 + 512).
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (bv_unsigned sp - 4096) / 8 + 2147450880 + ((bv_unsigned sp - 4096 + 4096 - 1) / 8
                    - (bv_unsigned sp - 4096) / 8 + 1) <= bv_unsigned sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L / 8 + (1048576 + 262144 + 131072 + 4096 + 512) <= (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 11571200) / 8 <= (bv_unsigned sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : bv_unsigned sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((bv_unsigned sp - 4096) / 8) <= bv_unsigned sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
  pose proof AH' as (_ & _ & _ & HFK').
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.ah_fake] in HFK'.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_lb L _ m' 4 F 1024 HFK' (or_introl eq_refl)) as (_ & _ & _ & _ & FR1 & FR2 & _).
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024.
  split; [lia|]. split; [lia|].
  split; [exact AH'|].
  assert (N8 : nshz F 1024 = 128%nat)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct SH' as [[SWF SBA] SWR].
  split.
  { unfold shz0. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024. rewrite N8, <- SHE.
    lazymatch type of SBA with context [cells_bytes ?CS] =>
      replace (repeat (Z_to_bv 8 0) 128%nat) with (cells_bytes CS) by (vm_compute; reflexivity) end.
    exact SBA. }
  split; [ unfold shw; change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 4) with 1024; rewrite N8, <- SHE; exact SWR |].
  exact FRM.
Qed.

End FXG.
