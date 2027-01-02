(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSkArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSk64WalkLibA.

#[local] Abbreviation mem := (word -> option byte).

Section GzSk64WalkStmtA.
  Context {rc : runConstT}.

  Definition gzsk_refuse_checksA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p whence : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    a2 = Z_to_bv 64 whence -> - 2 ^ 31 <= whence < 2 ^ 31 ->
    - 2 ^ 31 <= gz_mode g < 2 ^ 31 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5)
       /\ (whence = 0 \/ whence = 1)) ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo (bv_unsigned sp) ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (seg_rom psegsAS)).

  Definition gzsk_epi_refA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (x1 x8 x9 x10 x11 x12 v x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t0 t1 t2 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp + -80) ->
    rw_cells psegsAS m (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    lo + 80 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (stk psegsAS m lo (bv_unsigned sp) ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v x11 x12 v x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 x8 x9 x10 x11 x12 v x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 868)) fc None m (seg_rom psegsAS)).

  Definition gzsk_checks_okA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = 0 \/ gz_err g = -5) ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (s1' a4' a5' a6' s3' s5' s7' : word) (m' : mem),
       s1' = Z_to_bv 64 (p + 120) -> a5' = Z_to_bv 64 (gz_mode g) -> s3' = Z_to_bv 64 SHB ->
       s5' = Z_to_bv 64 (Z.shiftr p 3 + SHB + 15) -> s7' = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo (bv_unsigned sp + -80) ->
       rw_cells psegsAS m' (bv_unsigned sp + -80)
         [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAS m' p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
         (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p) a1 a2 (Z_to_bv 64 (-1))
                  a5' a4' a6' a7 (Z_to_bv 64 (p + 24)) s3' s4 s5 s5' s7' s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 148)) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gzseek64) fc None m (seg_rom psegsAS)).

  Definition gzsk_planA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p offset whence : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s2 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> a1 = Z_to_bv 64 offset -> a2 = Z_to_bv 64 whence ->
    a3 = Z_to_bv 64 (-1) -> s3 = Z_to_bv 64 SHB -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> whence = 0 \/ whence = 1 -> - 2 ^ 63 <= offset < 2 ^ 63 ->
    - 2 ^ 31 <= gz_past g < 2 ^ 31 -> - 2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_skip g <= 2 ^ 62 ->
    gz_pos g + gz_skip g <= 2 ^ 62 ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    (sk64_ovf_refuse (sk64_pos0 g whence) offset (gz_pos g) = true ->
       forall (x8 x11 x12 x14 x16 x20 x22 : word),
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 x8 s1 a0 a1 x11 (Z_to_bv 64 (-1)) a4 x12 x14 x16 s2 s3 x20 x22 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 868)) fc None m (seg_rom psegsAS))) ->
    (sk64_ovf_refuse (sk64_pos0 g whence) offset (gz_pos g) = false ->
       forall (a1' a4' a6' : word),
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 16)) s1 a0 a1 a1' (Z_to_bv 64 (-1)) a4 (Z_to_bv 64 (gz_pos g))
                  a4' a6' s2 s3 (Z_to_bv 64 (SysState.s64 (sk64_pos0 g whence + offset)))
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 324)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 148)) fc None m (seg_rom psegsAS)).

  Definition gzsk_dispatchA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s2 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> a5 = Z_to_bv 64 (gz_pos g) ->
    a3 = Z_to_bv 64 (-1) -> a4 = Z_to_bv 64 (gz_mode g) -> s3 = Z_to_bv 64 SHB -> s4 = Z_to_bv 64 pos ->
    s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    0 <= pos < 2 ^ 63 -> - 2 ^ 63 <= gz_pos g < 2 ^ 63 -> - 2 ^ 31 <= gz_how g < 2 ^ 31 ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
     
    (gz_mode g = GZ_WRITE -> pos < gz_pos g -> forall (x11 : word),
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 868)) fc None m (seg_rom psegsAS))) ->
     
    ((gz_mode g = GZ_WRITE \/ (gz_mode g = GZ_READ /\ gz_how g <> COPY)) -> gz_pos g <= pos -> forall (a1' a3' : word),
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a3' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 692)) fc None m (seg_rom psegsAS))) ->
     
    (gz_mode g = GZ_READ -> gz_how g <> COPY -> pos < gz_pos g -> forall (a1' a3' : word),
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAS.f_gzseek64 + 676)) sp gp tp t0 t1 t2 s0 a0 a0 a1' a3' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAS.f_gzrewind) fc None m (seg_rom psegsAS))) ->
     
    (gz_mode g = GZ_READ -> gz_how g = COPY -> forall (a1' a3' : word),
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a3' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 368)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 324)) fc None m (seg_rom psegsAS)).

  Definition gzsk_tail_writeA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s2 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 SHB ->
    s4 = Z_to_bv 64 pos -> s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_WRITE ->
    - 2 ^ 63 <= pos <= GzSeekM.GZ_OFF_MAX -> - 2 ^ 63 <= gz_pos g <= pos -> pos - gz_pos g <= GzSeekM.GZ_OFF_MAX ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m' : mem) (t0' a1' a2' a3' a4' a5' a6' a7' : word) (nx' : Z),
       munch [(p, p + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned spe) ->
       rw_cells psegsAS m' p (GzStateP.gz_cells (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa nx' st0 jk hw ef rs fn ni
                                 no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
         (MS (mkR rao spe gp tp t0' t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4' a5' a6' a7' s2o s3o s4o s5o s6o s7o
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rao) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 692)) fc None m (seg_rom psegsAS)).

  Definition gzsk_tail_readA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s2 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 SHB ->
    s4 = Z_to_bv 64 pos -> s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
    - 2 ^ 63 <= pos <= GzSeekM.GZ_OFF_MAX -> - 2 ^ 63 <= gz_pos g <= pos -> pos - gz_pos g <= GzSeekM.GZ_OFF_MAX ->
    0 <= gz_have g < 2 ^ 32 ->
    (0 < gz_have g -> 0 < (if GzStateP.gz_next_live g then oa + gz_next g else nx)
                      /\ (if GzStateP.gz_next_live g then oa + gz_next g else nx) + gz_have g < 2 ^ 64) ->
    0 <= (if GzStateP.gz_next_live g then oa + gz_next g else nx) < 2 ^ 64 ->
    gz_pos g + gz_have g < 2 ^ 63 ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m' : mem) (t0' a1' a2' a3' a4' a5' a6' a7' : word) (nx' : Z),
       munch [(p, p + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned spe) ->
       rw_cells psegsAS m' p (GzStateP.gz_cells (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa nx' st0 jk hw ef rs fn ni
                                 no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
         (MS (mkR rao spe gp tp t0' t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4' a5' a6' a7' s2o s3o s4o s5o s6o s7o
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rao) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 692)) fc None m (seg_rom psegsAS)).

  Definition gzsk_copy_callA_stmt : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.tramp_sys_lseekSA_stmt -> forall (RNG : footprint) (Q : machine_state -> Prop)
        (ra spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
        (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
        (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
        (s : SysState.sysS) (errv : word),
      s0 = Z_to_bv 64 (p + 16) -> a0 = Z_to_bv 64 p -> a5 = Z_to_bv 64 (gz_pos g) -> s3 = Z_to_bv 64 SHB ->
      s4 = Z_to_bv 64 pos -> s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 15) ->
      0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
      0 <= pos < 2 ^ 63 -> - 2 ^ 63 <= gz_pos g < 2 ^ 63 -> - 2 ^ 63 <= pos - gz_pos g < 2 ^ 63 ->
      0 <= gz_have g < 2 ^ 32 -> - 2 ^ 63 <= pos - gz_pos g - gz_have g -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 ->
      rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      mem_inv psegsAS m ->
      p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
      gz_fpA RNG p ->
      rw_cells psegsAS m (bv_unsigned spe + -80)
        [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
      stk psegsAS m lo (bv_unsigned spe + -80) -> lo <= bv_unsigned spe - 96 -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
      rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m s ->
      rw_cells psegsAS m (errno_addr tp) [C4 errv] ->
      rng RNG (errno_addr tp) 4 -> amem_rng (errno_addr tp) 4 -> 164 <= bv_unsigned tp ->
      (errno_addr tp + 4 <= bv_unsigned spe - 96 \/ bv_unsigned spe <= errno_addr tp) ->
      (TrampSysStmt.SYS_END AddrAS.d_fabsent <= bv_unsigned spe - 96
       \/ bv_unsigned spe <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) ->
      (TrampSysStmt.SYS_END AddrAS.d_fabsent <= errno_addr tp
       \/ errno_addr tp + 4 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) ->
      (p + 248 <= bv_unsigned spe - 96 \/ bv_unsigned spe <= p) ->
      (p + 248 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ TrampSysStmt.SYS_END AddrAS.d_fabsent <= p) ->
      (p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p) ->
      (forall (m2 : mem) (r e' : Z) (s' : SysState.sysS)
              (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         SysState.sys_lseek s (bv_unsigned errv) (gz_fd g) (pos - gz_pos g - gz_have g) SysState.SEEK_CUR = (r, e', s') ->
         munch [(bv_unsigned spe - 96, bv_unsigned spe - 80);
                (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
                (errno_addr tp, errno_addr tp + 4)] m m2 ->
         wmono psegsAS m m2 -> mem_inv psegsAS m2 -> stk psegsAS m2 lo (bv_unsigned spe + -80) ->
         rw_cells psegsAS m2 (bv_unsigned spe + -80)
           [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
         rw_cells psegsAS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
         u8ro psegsAS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
         TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m2 s' ->
         rw_cells psegsAS m2 (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
         evtF psegsAS RNG Q
           (MS (mkR (Z_to_bv 64 (AddrAS.f_gzseek64 + 436)) (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp y5 y6 y7
                    (Z_to_bv 64 (p + 16)) s1 (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                    (Z_to_bv 64 (Z.shiftr p 3 + SHB)) (Z_to_bv 64 SHB) (Z_to_bv 64 pos) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2))
                    (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 p) s8 s9 s10 s11 y28 y29 y30 y31)
               F (Z_to_bv 64 (AddrAS.f_gzseek64 + 436)) fc None m2 (seg_rom psegsAS))) ->
      evtF psegsAS RNG Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrAS.f_gzseek64 + 368)) fc None m (seg_rom psegsAS)).

  Definition gzsk_copy_retA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos r : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s2 = Z_to_bv 64 (Z.shiftr p 3 + SHB) -> a0 = Z_to_bv 64 r -> s7 = Z_to_bv 64 p ->
    s3 = Z_to_bv 64 SHB -> s4 = Z_to_bv 64 pos -> s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) ->
    s1 = Z_to_bv 64 (p + 120) -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 15) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ -> gz_how g = COPY -> - 2 ^ 63 <= r < 2 ^ 63 ->
    rw_cells psegsAS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (r = -1 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 868)) fc None m (seg_rom psegsAS))) ->
    (r <> -1 -> forall (m2 : mem) (a3' : word),
       munch [(p, p + 120)] m m2 -> wmono psegsAS m m2 -> mem_inv psegsAS m2 ->
       stk psegsAS m2 lo (bv_unsigned spe + -80) ->
       rw_cells psegsAS m2 (bv_unsigned spe + -80)
         [C8 s8; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
       rw_cells psegsAS m2 p (sk64_c1_cells g pa ma ia oa (if GzStateP.gz_next_live g then oa + gz_next g else nx) st0 jk
                                 hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0
                  s1 (Z_to_bv 64 p) a3' (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 532)) fc None m2 (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 436)) fc None m (seg_rom psegsAS)).

  Definition gzsk_copy_endA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o s8o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s0 = Z_to_bv 64 (p + 16) -> a0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 SHB -> s4 = Z_to_bv 64 pos ->
    s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ -> gz_how g = COPY ->
    rw_cells psegsAS m p (sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m' : mem) (a1' a2' a3' : word),
       munch [(p + 16, p + 148)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned spe) ->
       rw_cells psegsAS m' p (GzStateP.gz_cells (GzSeekM.gz_seek_copy g pos) pa 0 ia oa nx st0 jk hw ef rs fn
                                 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) no ao
                                 pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
         (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4 a5 a6 a7 s2o s3o s4o s5o s6o s7o
                  s8o s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rao) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 616)) fc None m (seg_rom psegsAS)).

  Definition gzsk_back_retA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (rr : Z),
    - 2 ^ 63 <= rr < 2 ^ 63 ->
    (rr = -1 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 s1 (Z_to_bv 64 rr) a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 868)) fc None m (seg_rom psegsAS))) ->
    (rr <> -1 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 s1 (Z_to_bv 64 rr) a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gzseek64 + 692)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 676)) fc None m (seg_rom psegsAS)).
End GzSk64WalkStmtA.
