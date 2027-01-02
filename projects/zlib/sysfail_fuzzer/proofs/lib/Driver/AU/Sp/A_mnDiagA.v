(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.

 
Definition A_FMT_USAGE : Z := AddrAUS.a_main_2.    
Definition A_FMT_OPEN : Z := AddrAUS.a_main_8.     
Definition A_FMT_READ : Z := AddrAUS.a_main_5.     
Definition A_FMT_BIG : Z := AddrAUS.a_main_6.      
Definition A_MSG_OOM : Z := AddrAUS.a_main_7.      
Definition A_MSG_SHORT : Z := AddrAUS.a_main_3.    
Definition A_MSG_OVER : Z := AddrAUS.a_main_4.     



Definition AFDIAG_STK : Z := 16384.

 
Definition afdiag_str (RNG : footprint) (m : word -> option byte) (p : Z) (s : list Z) (lo sp : Z) : Prop :=
  bytes_at psegsAUS m p (map (Z_to_bv 8) s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ zlength s < 2 ^ 30
  /\ shz psegsAUS m p (zlength s + 1)
  /\ rng RNG p (zlength s + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG p (zlength s + 1)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m p (zlength s + 1)    
  /\ str_slackA RNG m p (p + zlength s + 1)    
  /\ sp <= p    
  /\ AddrAUS.img_hi <= p /\ p + zlength s + 1 <= 2 ^ 47.

 
Definition afprintf_args (RNG : footprint) (d : Driver.diag_msg) (m : word -> option byte) (a1 a2 : word)
    (lo sp : Z) : Prop :=
  match d with
  | Driver.DUsage s => a1 = wz A_FMT_USAGE /\ afdiag_str RNG m (bv_unsigned a2) s lo sp
  | Driver.DCannotOpen s => a1 = wz A_FMT_OPEN /\ afdiag_str RNG m (bv_unsigned a2) s lo sp
  | Driver.DReadError s => a1 = wz A_FMT_READ /\ afdiag_str RNG m (bv_unsigned a2) s lo sp
  | Driver.DTooBig => a1 = wz A_FMT_BIG /\ a2 = wz 67108864
  | _ => False
  end.

 
Definition afwrite_args (d : Driver.diag_msg) (a0 a1 a2 : word) : Prop :=
  a2 = wz 1
  /\ match d with
     | Driver.DOom => a0 = wz A_MSG_OOM /\ a1 = wz 19
     | Driver.DShortHdr => a0 = wz A_MSG_SHORT /\ a1 = wz 31
     | Driver.DCfgOverrun => a0 = wz A_MSG_OVER /\ a1 = wz 31
     | _ => False
     end.

Section MnDiag. Context {rc : runConstT}.

  

  Definition afdiag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
      (m : word -> option byte) (s : PStateA) (RNG : footprint)
      (_u : unit) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    s' = s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
    /\ exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
              (m' : word -> option byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232); (RERRNO_A, RERRNO_A + 4)] m m'
      /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp)
      /\ stderr_wfile0A m' /\ (exists errv, rw_cells psegsAUS m' RERRNO_A [C4 errv])
      /\ stk_shz0 psegsAUS m' (bv_unsigned sp) AFDIAG_STK.

  

  Definition afdiag_pre (RNG : footprint) (sp tp : word) (lo : Z) (m : word -> option byte) : Prop :=
    stderr_wfile0A m /\ (exists errv, rw_cells psegsAUS m RERRNO_A [C4 errv])
    /\ (exists canary, ssp_cells m canary)
    /\ cli_strs_okA m    
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.artcells m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m /\ mem_inv psegsAUS m
    /\ stk psegsAUS m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - AFDIAG_STK /\ HIGHMEM_LO <= lo
    /\ bv_unsigned sp <= 2 ^ 47
    /\ stk_shz0 psegsAUS m (bv_unsigned sp) AFDIAG_STK /\ stk_shw psegsAUS m (bv_unsigned sp) AFDIAG_STK
    /\ tp = wz RATP_A
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG (shadow_of lo) (shadow_of (bv_unsigned sp) - shadow_of lo)
    /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo).

   
  Definition afprintf_diag_stmtA : Prop :=
    forall (d : Driver.diag_msg) (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
      afdiag_pre RNG sp tp lo m -> a0 = wz RSTDERR -> afprintf_args RNG d m a1 a2 lo (bv_unsigned sp) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->    
      implMDA RNG (Driver.io_diag (Driver.io_S psa_so set_so_psa) d) s
        (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAUS.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegsAUS)).

   
  Definition afwrite_diag_stmtA : Prop :=
    forall (d : Driver.diag_msg) (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
      afdiag_pre RNG sp tp lo m -> a3 = wz RSTDERR -> afwrite_args d a0 a1 a2 ->
      implMDA RNG (Driver.io_diag (Driver.io_S psa_so set_so_psa) d) s
        (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAUS.f___interceptor_trampoline_fwrite) fc None m (seg_rom psegsAUS)).
End MnDiag.
