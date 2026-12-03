(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_tlsga to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_tlsga.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg RtCells AProto ABase F_tryinit F_aunwind.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AKit FsKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Section CANSEC1. Context {rc : runConstT}.
Definition AFSDESC : Z := AddrA.a__ZN6__asan15SetTLSFakeStackEPNS_9FakeStackE_1.      
Definition AREAL_TLSGA : Z := AddrA.d__ZN14__interception19real___tls_get_addrE.   
Definition ATLSGA : Z := AddrA.f___tls_get_addr.        
Definition ADTLSF : Z := AddrA.f__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm.         
Definition ATLSGA_ICPT : Z := AddrA.f____interceptor___tls_get_addr.    
Definition ADTV : Z := addr! (ATP + 0x20).         
Definition ADTLSV : Z := addr! (ATP + 8).       
Definition AVERB : Z := AddrA.d__ZN11__sanitizer17current_verbosityE.         
Definition ACF137 : Z := (addr! (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x89)).        

 
End CANSEC1.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.

 
 
 
Section CANSEC2. Context {rc : runConstT}.
Lemma musl_tlsga_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (fsw : word),
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m AFSDESC [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)] ->
  rw_cells asegs m (ATP - 8) [C8 (Z_to_bv 64 ADTV); C8 fsw] ->
  rw_cells asegs m (ADTV + 8) [C8 (Z_to_bv 64 (ATP + 0x800))] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => exists a1' a2',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ATP) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AFSDESC) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ATLSGA) fc None m (seg_rom asegs)).
Proof.
  intros until fsw. intros -> DESC DTVP DTV1 RIMG.
  unfold AFSDESC, ATP, ADTV, ATLSGA in *. lit_in DTVP; lit_in DTV1.
  do 9 zstep. finish.
Qed.

 
 
 
Definition dtls_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma dtls_fast_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo B v : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 144 -> ATOP <= lo ->
  tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 AFSDESC ->
  rt_got m ->
  rw_cells asegs m ACF137 [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m AddrA.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 [C8 (Z_to_bv 64 AVERB)] ->
  rw_cells asegs m AVERB [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m AFSDESC [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)] ->
  rw_cells asegs m AddrA.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 [C8 (Z_to_bv 64 8)] ->
  rw_cells asegs m ADTLSV [C8 (Z_to_bv 64 B)] ->
  rw_cells asegs m (B + 24) [C8 (Z_to_bv 64 v)] ->
  iclr B 4096 -> B + 4096 <= ATOP -> 0 < v < 2^64 ->             
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG B 4096 ->
  evtF asegs RNG (dtls_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ADTLSF) fc None m (seg_rom asegs)).
Proof.
  intros until v. intros MI ST LO CEIL -> -> G50 CF GB0 VERB DESC G08 DV BD BLO BHI V RIMG RSTK RB. destruct BLO as [BLO _].    
  unfold GOT_CFLAGS, ACFLAGS, ACF137, AVERB, AFSDESC, ADTLSV, ADTLSF, ATP, AIMG_HI in *.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 144%nat ST.
  do 5 zstep. do 5 zstep. do 4 zstep.                             
  zstep.                                     
  zstep. zstep.                              
  zstep; rewrite zxb_lit by lia.             
  zstep. if_cases K; zify_cond K; [exfalso; clear - K; lia|].    
  zstep. zstep. zstep.                       
  zstep.                                     
  zstep. zstep; lits.                        
  zstep.                                     
  zstep. zstep.                              
  zstep. if_cases K2; zify_cond K2; [exfalso; clear - K2; lia|].    
  zstep.                                     
  zstep. zstep.                              
  zstep. if_cases K3; zify_cond K3; [exfalso; clear - K3 V BHI; lia|].       
  zstep. if_cases K4; zify_cond K4; [| exfalso; clear - K4 BLO; lia].       
  zstep. if_cases K5; zify_cond K5; [exfalso; clear - K5 BLO; lia|].         
  zstep. zstep.                              
  zstep. zstep. if_cases K6; zify_cond K6; [| exfalso; clear - K6; lia].    
  zstep. zstep. zstep.                       
  zstep.                                     
  zstep. if_cases K7; zify_cond K7; [exfalso; clear - K7 V; lia|].           
  do 16 zstep.                               
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

 
 
 
 
Definition tlsga_cells (m : amem) (t B v : Z) (fsw : word) : Prop :=
     rw_cells asegs m AREAL_TLSGA [C8 (Z_to_bv 64 ATLSGA)]
  /\ rw_cells asegs m AFSDESC [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]
  /\ rw_cells asegs m (ATP - 8) [C8 (Z_to_bv 64 ADTV); C8 fsw]
  /\ rw_cells asegs m (ADTV + 8) [C8 (Z_to_bv 64 (ATP + 0x800))]
  /\ rt_got m
  /\ rw_cells asegs m ACF137 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m AddrA.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 [C8 (Z_to_bv 64 AVERB)]
  /\ rw_cells asegs m AVERB [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m AddrA.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 [C8 (Z_to_bv 64 8)]
  /\ rw_cells asegs m ADTLSV [C8 (Z_to_bv 64 B)]
  /\ rw_cells asegs m (B + 24) [C8 (Z_to_bv 64 v)]
  /\ (exists tb te : word, rw_cells asegs m (t + 48) [C8 tb; C8 te]).

Definition tlsga_icpt_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ATP) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma tlsga_icpt_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo ctx t B v : Z) (fsw : word),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 176 -> ATOP <= lo ->
  tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 AFSDESC ->
  rt_inited m ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  tlsga_cells m t B v fsw ->
  0 < ctx -> ctx + 4096 <= ATOP -> 0 < t -> t + 4096 <= ATOP -> iclr B 4096 -> B + 4096 <= ATOP -> 0 < v < 2^64 ->      
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG B 4096 ->
  evtF asegs RNG (tlsga_icpt_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ATLSGA_ICPT) fc None m (seg_rom asegs)).
Proof.
  intros until fsw. intros MI ST LO CEIL TP A0 INI TI TK T88 TSD CT
         (REAL & DESC & DTVP & DTV1 & G50 & CF & GB0 & VERB & G08 & DV & BD & (tb & te & T48))
         C0 C1 T0 T1 BLO BHI V RIMG RSTK RCTX RT RB.
  subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 176, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
   
  unfold AIMG_HI, AREAL_TLSGA, AFSDESC, ATP, ADTV, GOT_CFLAGS, ACFLAGS, ACF137, AVERB, ADTLSV, ATSDI, ATSDK, ATP88, ATSD, ATLSGA_ICPT, ATLSGA in *.
  lit_in DTVP; lit_in DTV1.
  carve_frame 32%nat ST.
  do 5 zstep.                                
  zstep.                                     
   
  zstep. call_sp tryinit_spec;
    first [exact MI| exact ST| exact INI| exact RIMG| unfold KHIGH; lia| solve_rng | idtac].
  rename PC into ST. clear POST.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI1 end.
  zstep. zstep.                              
  zstep. zstep.                              
  zstep.                                     
  callp musl_tlsga_spec; first [exact TP| exact DESC| exact DTVP| exact DTV1| exact RIMG| idtac].
  zstep.                                     
  zstep. if_cases K; zify_cond K; [exfalso; clear - K; lia|].    
   
  box RT; box RB.
  zstep. call_sp get_current_thread_spec;
    first [exact ST| exact MI1| exact TP| exact TI| exact TK| exact T88| exact TSD| exact CT| exact RIMG| exact RCTX
          | atop_facts; lia| solve_rng | idtac].
  unbox RT; unbox RB. rename POST into ST.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI2 end.
  zstep. if_cases K2; zify_cond K2; [exfalso; clear - K2 T0; lia|].         
  zstep. zstep.                              
  zstep. zstep. zstep.                       
   
  zstep. call_sp dtls_fast_spec;
    first [exact MI2| exact ST| exact TP| reflexivity| exact G50| exact CF| exact GB0| exact VERB| exact DESC
          | exact G08| exact DV| exact BD| exact RIMG| exact RB| exact BLO| unfold AIMG_HI; lia| solve_rng | idtac].
  rename POST into ST.
  do 7 zstep.                                
  release_frame FR ST (bv_unsigned sp). subst tp. finish.
Qed.
End CANSEC2.
