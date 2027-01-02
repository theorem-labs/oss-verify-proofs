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

Section ErrorCuts.
  Context {rc : runConstT}.

  Definition gzsk_err_nomsgA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> (gz_err g = 0 \/ gz_err g = -5) -> ma = 0 ->
    rw_cells psegsAS m p (sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned spe + -80) ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
    amem_rng p 248 -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m2 : mem),
       munch [(p + 120, p + 124)] m m2 -> wmono psegsAS m m2 -> mem_inv psegsAS m2 ->
       stk psegsAS m2 lo (bv_unsigned spe + -80) ->
       rw_cells psegsAS m2 (bv_unsigned spe + -80) [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
       rw_cells psegsAS m2 p (sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 16))
             (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p)) (Z_to_bv 64 (0)) a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (p + 128)) (Z_to_bv 64 (SHB)) (Z_to_bv 64 (pos)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (p)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s9
             s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrAS.f_gzseek64 + 616)) fc None m2 (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 16))
             (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p)) a1 a2 a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 (SHB)) (Z_to_bv 64 (pos)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (p)) s8 s9
             s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 532)) fc None m (seg_rom psegsAS)).

  Definition gzsk_err_to_freeA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> (gz_err g = 0 \/ gz_err g = -5) -> 0 < ma < 2 ^ 64 ->
    rw_cells psegsAS m p (sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned spe + -80) ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
    amem_rng p 248 -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 (AddrAS.f_gzseek64 + 588)) (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 16))
             (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (ma)) (Z_to_bv 64 (ma)) (Z_to_bv 64 (gz_err g)) (Z_to_bv 64 (-4)) a4 a5 a6 a7
             (Z_to_bv 64 (p + 128)) (Z_to_bv 64 (SHB)) (Z_to_bv 64 (pos)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (p)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s9
             s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrAS.f___interceptor_trampoline_free) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 16))
             (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p)) a1 a2 a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 (SHB)) (Z_to_bv 64 (pos)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (p)) s8 s9
             s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 532)) fc None m (seg_rom psegsAS)).

  Definition gzsk_err_from_freeA_stmt : Prop := forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word)
      (spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> (gz_err g = 0 \/ gz_err g = -5) ->
    rw_cells psegsAS m p (sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned spe + -80) ->
    rw_cells psegsAS m (bv_unsigned spe + -80) [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    p mod 8 = 0 -> u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
    amem_rng p 248 -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m2 : mem),
       munch [(p + 120, p + 136)] m m2 -> wmono psegsAS m m2 -> mem_inv psegsAS m2 ->
       stk psegsAS m2 lo (bv_unsigned spe + -80) ->
       rw_cells psegsAS m2 (bv_unsigned spe + -80) [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
       rw_cells psegsAS m2 p (sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAS RNG Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 16))
             (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p)) (Z_to_bv 64 (0)) a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (p + 128)) (Z_to_bv 64 (SHB)) (Z_to_bv 64 (pos)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (p)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s9
             s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrAS.f_gzseek64 + 616)) fc None m2 (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 16))
             (Z_to_bv 64 (p + 120)) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (p + 128)) (Z_to_bv 64 (SHB)) (Z_to_bv 64 (pos)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (p)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s9
             s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gzseek64 + 588)) fc None m (seg_rom psegsAS)).
End ErrorCuts.
