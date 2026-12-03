(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

Definition A_DEFLATESETDICTIONARY : Z := AddrAU.f_deflateSetDictionary.



Definition SD_STACK_A : Z := 288 + 4464.

 
Definition strm_ivlsA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, pv + 112) :: ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds).



Definition zd_preA (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) (STK : Z) : Prop :=
  mem_inv psegs m /\ rt_cellsA m /\ stk psegs m lo (bv_unsigned sp) /\ lo + STK <= bv_unsigned sp
  /\ AddrAU.img_hi <= lo /\ HIGHMEM_LO <= lo /\ bv_unsigned sp <= 2 ^ 47 /\ bv_unsigned sp mod 16 = 0
  /\ stk_shz0 psegs m (bv_unsigned sp) STK
  /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.

 
Definition stk_apartA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (strm_ivlsA L pv ds).



Definition slice_okA (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegs m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

 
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
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ -2^31 <= rcv < 2^31
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ rt_cellsA m'
    /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) STK
    /\ P m'.

Section ZdStmtA.
Context {rc : runConstT}.



Definition deflateSetDictionary_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv dp : Z) (d : list Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> zd_preA m lo sp ra fc SD_STACK_A -> stk_apartA L pv ds lo sp ->
    zd_fpA RNG m L pv ds sp SD_STACK_A -> Ck6aStmt.ck_tabs_shz0 m ->
    

    bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2^31 -> 0 < dp ->
    (dp + zlength d <= lo \/ bv_unsigned sp <= dp) ->
    (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    slice_okA RNG m dp (Z.max 1 (zlength d)) ->
    evtF psegs RNG
      (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) d in
         zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivlsA L pv ds) SD_STACK_A m (zr_rc zr)
           (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATESETDICTIONARY) fc None m (seg_rom psegs)).

End ZdStmtA.
