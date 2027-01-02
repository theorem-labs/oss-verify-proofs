(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDeflCallSA.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
Definition TUNE_STACK_A : Z := 16.
Definition strm_ivlsA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, pv + 112) :: ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds).

Definition zd_preA (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) (STK : Z) : Prop :=
  mem_inv psegsAS m /\ rt_cellsA m /\ stk psegsAS m lo (bv_unsigned sp) /\ lo + STK <= bv_unsigned sp
  /\ AddrAS.img_hi <= lo /\ HIGHMEM_LO <= lo /\ bv_unsigned sp <= 2 ^ 47 /\ bv_unsigned sp mod 16 = 0
  /\ stk_shz0 psegsAS m (bv_unsigned sp) STK
  /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.

Definition stk_apartA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (strm_ivlsA L pv ds).

Notation slice_okA := GzDeflCallSA.gzd_slice_okA.
Definition zd_fpA (RNG : footprint) (m : mem) (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (sp : word)
    (STK : Z) : Prop :=
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN /\ rng RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN
  /\ rng RNG (bv_unsigned sp - STK) STK
  /\ slice_okA RNG m pv 112
  /\ (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> slice_okA RNG m (snd (fst blk)) (snd blk)).

Definition zd_retA (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (STK : Z) (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegsAS)
    /\ frm0 fc' /\ -2^31 <= rcv < 2^31
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ rt_cellsA m'
    /\ stk psegsAS m' lo (bv_unsigned sp) /\ stk_shz0 psegsAS m' (bv_unsigned sp) STK
    /\ P m'.
Section Callee.
Context {rc : runConstT}.
Definition deflateTune_calleeSA_stmt : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv good lazy nice chain : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> deflateTune_calleeSA_contract.zd_preA m lo sp ra fc TUNE_STACK_A ->
    deflateTune_calleeSA_contract.stk_apartA L pv ds lo sp -> deflateTune_calleeSA_contract.zd_fpA RNG m L pv ds sp TUNE_STACK_A ->
    -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
    (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->
    evtF psegsAS RNG
      (fun ms' => let '(ds', rcv) := DeflateApi2.deflateTune_m ds good lazy nice chain in
         deflateTune_calleeSA_contract.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) TUNE_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
               (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_deflateTune) fc None m (seg_rom psegsAS)).

End Callee.
