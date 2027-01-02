(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SymPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP RMalloc_ifaceP ZRepLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP ZiStmtDP ZiStmt2DP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiInitCellP H_reset2P H_ir2RunP H_uwrunP ZiReset2KitP HookRawPProof IS6P.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require H_reset2U ZiReset2U HookUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiInitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiInit2P.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


Section Init2P.
  Context {rc : runConstT}.

   
  

  Ltac plcPi PLC := let pb := fresh "pb" in let PBin := fresh "PBin" in let PB0 := fresh "PB0" in
    let PB1 := fresh "PB1" in let F0 := fresh "F0" in let F1 := fresh "F1" in
    destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)];
    [ right; right; exists pb; cbn [fst snd]; simpl_sizes; split; [first [exact PBin| right; exact PBin]| lia]
    | left; cbn [fst snd]; simpl_sizes; lia ].
  Ltac zs_over_hookPi C RP PLC := eapply rpres_rw_cells; [exact RP| exact C| plcPi PLC
                                                     | simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia].
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.

  Hypothesis ZFR : zfree_hook_raw.

   
  Definition inflateInit2_stmtP2 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegsS m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      -2^31 <= wb < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist)
                              /\ ZiRepP.srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells'
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT2_) fc None m (seg_rom psegsS)).

  

  Lemma init2_P2_acc2 :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegsS m0 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsS m0 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsS m0 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsS m0 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrPS.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegsS m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegsS m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegsS m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegsS m pv [C8 z64])
      (K8 : rw_cells psegsS m (pv + 8) [C4 z64])
      (K12 : rw_cells psegsS m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegsS m (pv + 16) [C8 z64])
      (K24 : rw_cells psegsS m (pv + 24) [C8 z64])
      (K32 : rw_cells psegsS m (pv + 32) [C4 z64])
      (K36 : rw_cells psegsS m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegsS m (pv + 40) [C8 z64])
      (K56 : rw_cells psegsS m (pv + 56) [C8 z64])
      (K88 : rw_cells psegsS m (pv + 88) [C4 z64])
      (K92 : rw_cells psegsS m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegsS m (pv + 96) [C8 z64])
      (K104 : rw_cells psegsS m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegsS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegsS m m0)
      (Z48 : rw_cells psegsS m0 (pv + 48) [C8 z64])
      (ST : stk psegsS m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsS m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegsS (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegsS m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegsS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegsS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegsS m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegsS m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A1)
      (ERR3h : hide (rw_cells psegsS m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrPS.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (ZZA3 : rw_cells psegsS m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegsS m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegsS m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegsS m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (mm6 : mem)
      (MI5 : mem_inv psegsS mm6)
      (FR5 : rw_cells psegsS mm6 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (ST5 : stk psegsS mm6 lo (bv_unsigned sp - 32))
      (ZZA5 : rw_cells psegsS mm6 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF5 : rw_cells psegsS mm6 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16m : rw_cells psegsS mm6 (pv + 16) [C8 z64])
      (Z40m : rw_cells psegsS mm6 (pv + 40) [C8 z64])
      (Z48m : rw_cells psegsS mm6 (pv + 48) [C8 z64])
      (Z88m : rw_cells psegsS mm6 (pv + 88) [C4 z64])
      (Z96m : rw_cells psegsS mm6 (pv + 96) [C8 z64])
      (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5))
      (WM5h : hide (wmono psegsS m3 m5))
      (LZ : length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))
      (ZBl : hide (rw_cells psegsS m5 (S + 8) [CB (length (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (ZBh : hide (rw_cells psegsS m5 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (zb (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))]))
      (Q16 : rw_cells psegsS mm6 (S + 16) [C4 z64])
      (Q20 : rw_cells psegsS mm6 (S + 20) [C4 z64])
      (Q64 : rw_cells psegsS mm6 (S + 64) [C4 z64])
      (Q68 : rw_cells psegsS mm6 (S + 68) [C4 z64])
      (MU6 : munch [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); ( S + 16, S + 24); (S + 64, S + 72)] m5 mm6)
      (WM6 : wmono psegsS m5 mm6)
      (Z56m : rw_cells psegsS mm6 (pv + 56) [C8 (Z_to_bv 64 S)])
      (C0 : rw_cells psegsS mm6 S [C8 (Z_to_bv 64 pv)])
      (CM : rw_cells psegsS mm6 (S + 8) [C4 (Z_to_bv 64 16180)])
      (y15 : word)
      (y16 : word),
    evt psegsS (fun ms' : machine_state => implM psegsS (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegsS ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsS) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 w) (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z))) (Z_to_bv 64 wr) y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x124)%Z))) fc' None mm6 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 mm6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBl ZBh Q16 Q20 Q64 Q68 MU6 WM6 Z56m C0 CM y15 y16.
      

       
      pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] mm6) as MUs. pose proof (wmono_refl psegsS mm6) as WMs.
      hideQi FR5. hideQi ZZA5. hideQi ZZF5. hideQi Z16m. hideQi Z40m. hideQi Z48m. hideQi Z88m. hideQi Z96m.
      hideQi Z56m. hideQi C0. hideQi CM.
      zstep. zstep. zstep. zstep. zstep. zstep.
      match type of MU6 with munch _ _ ?mm => rename mm into m6 end.
      unfold hide in FR5, ZZA5, ZZF5, Z16m, Z40m, Z48m, Z88m, Z96m, Z56m, C0, CM.
      trQPi FR5 MUs WMs ARB. trQPi ZZA5 MUs WMs ARB. trQPi ZZF5 MUs WMs ARB. trQPi Z16m MUs WMs ARB.
      trQPi Z40m MUs WMs ARB. trQPi Z48m MUs WMs ARB. trQPi Z88m MUs WMs ARB. trQPi Z96m MUs WMs ARB.
      trQPi Z56m MUs WMs ARB. trQPi C0 MUs WMs ARB. trQPi CM MUs WMs ARB.
      clear MUs WMs.
       
      unfold hide in ZBl.
      zc4b ZBl LZ S 4%nat Q12. trQPi Q12 MU6 WM6 ARB.
      zc8b ZBl LZ S 16%nat Q24. trQPi Q24 MU6 WM6 ARB.
      zc4b ZBl LZ S 24%nat Q32. trQPi Q32 MU6 WM6 ARB.
      zc8b ZBl LZ S 40%nat Q48. trQPi Q48 MU6 WM6 ARB.
      zc8b ZBl LZ S 48%nat Q56. trQPi Q56 MU6 WM6 ARB.
      zc8b ZBl LZ S 64%nat Q72. trQPi Q72 MU6 WM6 ARB.
      zc4b ZBl LZ S 72%nat Q80. trQPi Q80 MU6 WM6 ARB.
      zc8b ZBl LZ S 80%nat C88. trQPi C88 MU6 WM6 ARB.
      zc8b ZBl LZ S 88%nat Q96. trQPi Q96 MU6 WM6 ARB.
      zc4b ZBl LZ S 96%nat Q104. trQPi Q104 MU6 WM6 ARB.
      zc8b ZBl LZ S 112%nat Q120. trQPi Q120 MU6 WM6 ARB.
      zc8b ZBl LZ S 120%nat Q128. trQPi Q128 MU6 WM6 ARB.
      zc8b ZBl LZ S 152%nat Q160. trQPi Q160 MU6 WM6 ARB.
      zc8b ZBl LZ S 7152%nat Q7160. trQPi Q7160 MU6 WM6 ARB.
      clear ZBl.
      

      assert (SPZ : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
      eapply (H_ir2RunP.ir_run_keep FR' fc' (bv_unsigned sp + -32) lo pv S
                ltac:(clear - LOSP; lia) ltac:(clear - SPAB AB; lia) ltac:(clear - PV0 PV8 PVB AH; lia)
                ltac:(clear - ES RA1 RA2 RA4 AH; lia) ltac:(clear - PVB ATL LOSP; lia) ltac:(clear - ES RA4 ATL; lia)
                ltac:(clear - AL ATL; lia) ltac:(clear - ES RA5; lia) ltac:(clear - PVB; lia) PVS)
        with (W := 0) (rb := w) (wbits := w) (rqw := wr) (za := (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z))) (zf := (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z))) (mode := 16180)
             (p96 := Z_to_bv 64 0).
      + unfold H_reset2P.ir2_pre. rewrite SPZ.
        split; [exact ST5|]. split; [exact MI5|]. split; [exact Z56m|]. split; [exact ZZA5|]. split; [exact ZZF5|].
        split; [apply (proj2 (rw_cells_cons2 _ _ _ _ _)); split; [exact C0| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; exact CM]|].
        lia.
      + exact Q20.
      + exact Q64.
      + exact Q68.
      + exact C88.
      + lia.
      + clear - WOK; lia.
      + clear - WOK; lia.
      + clear - WRR; lia.
      + intros (NE & _). apply NE. reflexivity.
      + eexists. exact Q16.
      + unfold H_ir2RunP.ir_old.
        split.
        { apply (cells8_c8 _ _ [C4 (Z_to_bv 64 16180); C4 (Z_to_bv 64 0)]); [| reflexivity].
          apply (proj2 (rw_cells_cons2 _ _ _ _ _)). split; [exact CM|].
          cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. replace (S + 8 + 4) with (S + 12) by lia. exact Q12. }
        split; [eexists; exact Q24|]. split; [eexists; exact Q32|]. split; [eexists; exact Q48|].
        split; [eexists; exact Q56|]. split; [eexists; exact Q72|]. split; [eexists; exact Q80|].
        split; [eexists; exact Q96|]. split; [eexists; exact Q104|]. split; [eexists; exact Q120|].
        split; [eexists; exact Q128|]. split; [eexists; exact Q160|]. split; [eexists; exact Q7160|].
        split; [eexists; exact Z16m|]. split; [eexists; exact Z40m|]. split; [eexists; exact Z48m|].
        split; [eexists; exact Z88m| exact Z96m].
      + intros m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7.
        exact (init2_P2_tail d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 m6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBh MU6 WM6 Z56m C0 CM y15 y16 Q16 Q20 Q64 Q68 Q12 Q24 Q32 Q48 Q56 Q72 Q80 C88 Q96 Q104 Q120 Q128 Q160 Q7160 SPZ m7 z11 z12 z13 z14 z15 MU7 WM7 MI7 ST7 N68 NEW7).
  Qed.
  

  

  Lemma init2_P2_accepted1b :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegsS m0 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsS m0 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsS m0 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsS m0 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrPS.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegsS m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegsS m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegsS m0 (pv + 80) [C8 z64])
      (K0 : rw_cells psegsS m pv [C8 z64])
      (K8 : rw_cells psegsS m (pv + 8) [C4 z64])
      (K12 : rw_cells psegsS m (pv + 12) [CB 4 (zb 4)])
      (K16 : rw_cells psegsS m (pv + 16) [C8 z64])
      (K24 : rw_cells psegsS m (pv + 24) [C8 z64])
      (K32 : rw_cells psegsS m (pv + 32) [C4 z64])
      (K36 : rw_cells psegsS m (pv + 36) [CB 4 (zb 4)])
      (K40 : rw_cells psegsS m (pv + 40) [C8 z64])
      (K56 : rw_cells psegsS m (pv + 56) [C8 z64])
      (K88 : rw_cells psegsS m (pv + 88) [C4 z64])
      (K92 : rw_cells psegsS m (pv + 92) [CB 4 (zb 4)])
      (K96 : rw_cells psegsS m (pv + 96) [C8 z64])
      (K104 : rw_cells psegsS m (pv + 104) [C8 z64])
      (ERRh : rw_cells psegsS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegsS m m0)
      (Z48 : rw_cells psegsS m0 (pv + 48) [C8 z64])
      (ST : stk psegsS m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsS m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (false, wr, w))
      (WOK : w = 0 \/ 8 <= w <= 15)
      (WRR : 0 <= wr <= 7)
      (ist1 : inflate_state)
      (Eist1 : ist1 = init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w)
      (q1 : bptr)
      (pst3 : PState)
      (ms3 : machine_state)
      (HR : evt psegsS (fun ms'' : machine_state => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z)))) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' /\ ps_so pst3 = ps_so st /\ rw_cells psegsS m' A [C8 (Z_to_bv 64 (1 * 7176))] /\ (exists body : list byte, rw_cells psegsS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' (dd_tick d) /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0 m') ms3)
      (t0' : word)
      (t1' : word)
      (t2' : word)
      (a1' : word)
      (a2' : word)
      (a3' : word)
      (a4' : word)
      (a5' : word)
      (a6' : word)
      (a7' : word)
      (t3' : word)
      (t4' : word)
      (t5' : word)
      (t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m3 : mem)
      (errv3 : word)
      (A1 : Z)
      (FRM3 : frm0 fc')
      (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3)
      (SO3 : ps_so pst3 = ps_so st)
      (HDR1 : rw_cells psegsS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))])
      (body1 : list byte)
      (S : Z)
      (ES : S = A1 + 32)
      (BODY1 : rw_cells psegsS m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1])
      (AEF3 : aef_cells psegsS PAEF_BLOCK PAEF_EXT m3 (dd_tick d))
      (MI3 : mem_inv psegsS m3)
      (ST3 : stk psegsS m3 lo (bv_unsigned sp - 32))
      (ERR3 : rw_cells psegsS m3 RERRNO [C4 errv3])
      (AUX3 : rauxv_ok m3 ab)
      (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 32) hook_X m0 m3)
      (RA1 : 0 < A1)
      (RA2 : A1 mod 16 = 0)
      (RA3 : 0 <= 32 + 1 * 7176)
      (RA4 : A1 + (32 + 1 * 7176) <= ATOP)
      (RA5 : A1 + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A1)
      (ERR3h : hide (rw_cells psegsS m3 RERRNO [C4 errv3]))
      (PVS : pv + 112 <= S \/ S + 7176 <= pv)
      (AH : ATOP <= 140737479966720)
      (ARB : hide ((pv + 112 <= S \/ S + 7176 <= pv) /\ (pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrPS.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv) /\ S = A1 + 32 /\ 0 < A1 /\ A1 + (32 + 1 * 7176) <= ATOP /\ (A1 + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A1) /\ ATOP <= lo /\ lo + 16384 <= bv_unsigned sp /\ 140735332483072 <= ATOP /\ 0 < pv))
      (Z56 : rw_cells psegsS m3 (pv + 56) [C8 z64])
      (ZZA3 : rw_cells psegsS m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF3 : rw_cells psegsS m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (Z16 : rw_cells psegsS m3 (pv + 16) [C8 z64])
      (Z40 : rw_cells psegsS m3 (pv + 40) [C8 z64])
      (Z48' : rw_cells psegsS m3 (pv + 48) [C8 z64])
      (Z88 : rw_cells psegsS m3 (pv + 88) [C4 z64])
      (Z96 : rw_cells psegsS m3 (pv + 96) [C8 z64])
      (FR1 : rw_cells psegsS m3 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (LBODY : length body1 = Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil))))))
      (BODYh : hide (rw_cells psegsS m3 S [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D7 (Decimal.D6 Decimal.Nil)))))) body1]))
      (PT : rw_cells psegsS m3 (S + 8) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))) (ZiInitCellP.sl body1 8 (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D7 (Decimal.D1 (Decimal.D6 (Decimal.D8 Decimal.Nil)))))))])
      (v0 : word)
      (C0m3 : rw_cells psegsS m3 S [C8 v0])
      (t0m : word)
      (t1m : word)
      (t2m : word)
      (a1m : word)
      (a2m : word)
      (a3m : word)
      (a4m : word)
      (a5m : word)
      (a6m : word)
      (a7m : word)
      (t3m : word)
      (t4m : word)
      (t5m : word)
      (t6m : word)
      (m5 : mem)
      (MU5 : munch [(S + 8, S + 8 + 7168)] m3 m5)
      (WM5 : wmono psegsS m3 m5)
      (MI5 : mem_inv psegsS m5)
      (ZB : rw_cells psegsS m5 (S + 8) [CB (Z.to_nat 7168) (repeat (Z_to_bv 8 0) (Z.to_nat 7168))]),
    evt psegsS (fun ms' : machine_state => implM psegsS (match (Some q1, d).1 with | Some p => modify (fun d0 : DS => sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (fun (pr : () * DS) (s' : PState) (ms'0 : machine_state) => implM psegsS ((modify (fun d0 : DS => sd_alloc_n d0 (zg_tick {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}));;; ret (Some ist1, zret0 {| zs_total_in := 0; zs_total_out := 0; zs_adler := if wr =? 0 then 0 else Z.land wr 1; zs_data_type := 0; zs_msg := MSG_NULL |} Z_OK)) pr.2) s' (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'1 : machine_state) => let '(os, zr, d') := r in exists (t0'0 t1'0 t2'0 a1 a2 a3 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsS) /\ frm0 fc'0 /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (S + 8)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FR' (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x9c)%Z)))) fc' None m5 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1 LBODY BODYh PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x9c)%Z)))) with (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x9c)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
       
      match type of FR1 with rw_cells _ _ ?A ?cs => assert (FR5 : rw_cells psegsS m5 A cs) by tr5b FR1 MU5 WM5 ARB end.
      assert (ST5 : stk psegsS m5 lo (bv_unsigned sp - 32)).
      { eapply stk_transport_disjoint; [exact ST3| exact MU5| exact WM5|]. cbn. clear - ARB. unfold hide in ARB. lia. }
      assert (Z56m : rw_cells psegsS m5 (pv + 56) [C8 (Z_to_bv 64 0)]) by tr5b Z56 MU5 WM5 ARB.
      assert (ZZA5 : rw_cells psegsS m5 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))]) by tr5b ZZA3 MU5 WM5 ARB.
      assert (ZZF5 : rw_cells psegsS m5 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))]) by tr5b ZZF3 MU5 WM5 ARB.
      assert (Z16m : rw_cells psegsS m5 (pv + 16) [C8 (Z_to_bv 64 0)]) by tr5b Z16 MU5 WM5 ARB.
      assert (Z40m : rw_cells psegsS m5 (pv + 40) [C8 (Z_to_bv 64 0)]) by tr5b Z40 MU5 WM5 ARB.
      assert (Z48m : rw_cells psegsS m5 (pv + 48) [C8 (Z_to_bv 64 0)]) by tr5b Z48' MU5 WM5 ARB.
      assert (Z88m : rw_cells psegsS m5 (pv + 88) [C4 (Z_to_bv 64 0)]) by tr5b Z88 MU5 WM5 ARB.
      assert (Z96m : rw_cells psegsS m5 (pv + 96) [C8 (Z_to_bv 64 0)]) by tr5b Z96 MU5 WM5 ARB.
      assert (C0 : rw_cells psegsS m5 S [C8 v0]) by tr5b C0m3 MU5 WM5 ARB.
      clear FR1 Z56 Z16 Z40 Z48' Z88 Z96 C0m3.
       
      assert (MU5h : hide (munch [(S + 8, S + 8 + 7168)] m3 m5)) by exact MU5.
      assert (WM5h : hide (wmono psegsS m3 m5)) by exact WM5. clear MU5 WM5.
       
      change (Z.to_nat 7168) with 7168%nat in ZB. change (repeat (Z_to_bv 8 0) 7168) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 7168) in ZB.
      assert (LZ : length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 7168) = 7168%nat) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb; apply repeat_length).
      assert (ZBl : rw_cells psegsS m5 (S + 8) [CB (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 7168)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 7168)]) by (rewrite LZ; exact ZB).
      assert (ZBh : hide (rw_cells psegsS m5 (S + 8) [CB 7168 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 7168)])) by exact ZB. clear ZB.
      

      zc4b ZBl LZ S 0%nat CM. zc4b ZBl LZ S 8%nat Q16. zc4b ZBl LZ S 12%nat Q20.
      zc4b ZBl LZ S 56%nat Q64. zc4b ZBl LZ S 60%nat Q68.
      let T := type of ZBl in change (hide T) in ZBl.
      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12); (S + 16, S + 24); (S + 64, S + 72)] m5) as MU6.
      pose proof (wmono_refl psegsS m5) as WM6.
      

      pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 8); (S + 8, S + 12)] m5) as MUr. pose proof (wmono_refl psegsS m5) as WMr.
      hideQi FR5. hideQi Z16m. hideQi Z40m. hideQi Z48m. hideQi Z88m. hideQi Z96m.
      hideQi Q16. hideQi Q20. hideQi Q64. hideQi Q68.
      

      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. bf B8.
      

      match type of MU6 with munch _ _ ?mm => rename mm into mm6 end.
      unfold hide in FR5, Z16m, Z40m, Z48m, Z88m, Z96m, Q16, Q20, Q64, Q68.
      trQPi FR5 MUr WMr ARB. trQPi Z16m MUr WMr ARB. trQPi Z40m MUr WMr ARB. trQPi Z48m MUr WMr ARB.
      trQPi Z88m MUr WMr ARB. trQPi Z96m MUr WMr ARB. trQPi Q16 MUr WMr ARB. trQPi Q20 MUr WMr ARB.
      trQPi Q64 MUr WMr ARB. trQPi Q68 MUr WMr ARB.
      clear MUr WMr.
      

      lazymatch goal with
      | |- evt _ ?Q _ =>
          assert (OKTAIL : forall (y11 y14 y15 y16 : word), y11 = Z_to_bv 64 w -> y14 = Z_to_bv 64 wr ->
                    evt psegsS Q
                      (MS (mkR (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x9c)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m
                               (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) y11 (Z_to_bv 64 pv) (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))
                               y14 y15 y16 a7m (Z_to_bv 64 wb) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m)
                          FR' (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x124)%Z))) fc' None mm6 (seg_rom psegsS)))
      end.
      2: { 

        pose proof WBD as OK.
        zstep. zstep. unfold H_reset2U.ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
        - br_t_by DN ltac:(clear - DN WBR WN; brlia DN). clear DN.
          rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
          assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
          destruct Ew as (EB & EWR & EW). clear OK.
          assert (W8 : 8 <= - wb <= 15) by (clear - WOK EW WN; lia).
          

          apply Z.ltb_ge in EB. zstep. zstep. br_f_by D1 ltac:(clear - D1 WBR WN EB; brlia D1).
          zstep. zstep. first [rewrite (negw_land wb) by lia | rewrite (H_reset2U.negw_small wb) by lia].
          zstep. zstep. zstep. br_t_by D2 ltac:(clear - D2 WBR W8; brlia D2).
          apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
        - br_f_by DP ltac:(clear - DP WBR WP; brlia DP). clear DP.
          rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
          assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
          destruct Ew as (EWR & EW). clear OK.
           
          zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
          destruct (Z_lt_le_dec wb 48) as [W48|W48].
          + rewrite (proj2 (Z.ltb_lt _ _) W48) in EW.
            br_f_by D1 ltac:(clear - D1 WBR WP W48; brlia D1).
             
            zstep. zstep. zstep.
            assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
            assert (LH : Z.land wb 15 <= 15).
            { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
              pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
             
            zstep. zstep.
            destruct (Z.eq_dec (Z.land wb 15) 0) as [L0|L0].
            *  
              br_f_by D2 ltac:(clear - D2 L0; brlia D2).
              zstep. zstep. br_f_by D3 ltac:(clear - D3 L0; brlia D3).
              apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
            * assert (W8 : 8 <= Z.land wb 15 <= 15) by (clear - WOK EW L0; lia).
              br_t_by D2 ltac:(clear - D2 W8; brlia D2).
              apply OKTAIL; [rewrite EW; reflexivity| rewrite EWR; reflexivity].
          + rewrite (proj2 (Z.ltb_ge _ _) W48) in EW. exfalso. clear - WOK EW W48. lia. }
      intros y11 y14 y15 y16 -> ->.
        exact (init2_P2_acc2 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 Eist1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB ZZA3 ZZF3 LBODY BODYh PT v0 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 mm6 MI5 FR5 ST5 ZZA5 ZZF5 Z16m Z40m Z48m Z88m Z96m MU5h WM5h LZ ZBl ZBh Q16 Q20 Q64 Q68 MU6 WM6 Z56m C0 CM y15 y16).
  Qed.
  Lemma init2_P2_accepted :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegsS m0 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsS m0 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsS m0 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsS m0 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrPS.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegsS m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegsS m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegsS m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegsS m pv [C8 z64] /\ rw_cells psegsS m (pv + 8) [C4 z64] /\ rw_cells psegsS m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegsS m (pv + 16) [C8 z64] /\ rw_cells psegsS m (pv + 24) [C8 z64] /\ rw_cells psegsS m (pv + 32) [C4 z64] /\ rw_cells psegsS m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegsS m (pv + 40) [C8 z64] /\ rw_cells psegsS m (pv + 56) [C8 z64] /\ rw_cells psegsS m (pv + 88) [C4 z64] /\ rw_cells psegsS m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegsS m (pv + 96) [C8 z64] /\ rw_cells psegsS m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegsS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegsS m m0)
      (Z48 : rw_cells psegsS m0 (pv + 48) [C8 z64])
      (ST : stk psegsS m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegsS m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsS m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (bad : bool)
      (wr : Z)
      (w : Z)
      (WBD : H_reset2U.ir2_wb wb = (bad, wr, w))
      (BF : bad = false)
      (WOK : w = 0 \/ 8 <= w <= 15),
    evt psegsS (fun ms' : machine_state => implM psegsS (match Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) (Z.to_N (d_alloc_n d))) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}) (fun p : inflate_state * zstrm * Z * zghost => (let '(s, z, ret) := p.1 in if negb (ret =? Z_OK) then fun s12 : zghost => ZIface.sret (None, zret0 z ret) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} else ZIface.sret (Some s, zret0 z ret)) p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD BF WOK.
      subst bad.
      pose proof (H_ir2RunP.ir2_wb_wrap wb wr w WBR WBD WOK) as WRR.
      rewrite (ir2_init_keepPi _ _ _ wb wr w) by first [reflexivity| exact WBD| exact WOK].
      cbn [Prog.mbind fst snd].
       
      match goal with |- context [Inflate.inflateReset ivar_16 ?s0 ?z0] =>
        change (Inflate.inflateReset ivar_16 s0 z0)
          with (Inflate.inflateReset ivar_16 (init_pre2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w) (zs_set_msg MSG_NULL zstrm0))
      end.
      rewrite reset_init2Pi.
      set (ist1 := init_st2Pi (fun _ : Z => 0) (Z.to_N (d_alloc_n d)) wr w).
      cbn [negb Z.eqb Z_OK ZIface.sret].
      apply evt_done. cbn [rev app zg_log replayD].
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                  & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
      unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
      unfold HOOK_HDR in *.
      change (Z.to_nat (1 * 7176)) with 7176%nat in BODY1.
      assert (ERR3h : hide (rw_cells psegsS m3 RERRNO [C4 errv3])) by exact ERR3.
       
      assert (PVS : pv + 112 <= A1 + 32 \/ A1 + 32 + 7176 <= pv).
      { apply apart_of_pointwise; [lia| lia|]. intros a Ha Hb.
        apply (fresh_apart_addr pst3 (LB ++ LBL) m3 q1 A1 _ (bv_unsigned sp) a HP3); [| lia| unfold req_fa; lia].
        plcPi PLC. }
      remember (A1 + 32) as S eqn:ES.
      pose proof (@ATOP_hi rc) as AH.
       
      pose proof (conj PVS (conj PVB (conj ES (conj RA1 (conj RA4 (conj RA5 (conj ATL (conj LOSP (conj AL PV0))))))))) as ARB0.
      match type of ARB0 with ?T => assert (ARB : hide T) by exact ARB0 end. clear ARB0.
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
       
      assert (K56' : rw_cells psegsS m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM.
      assert (Z56 : rw_cells psegsS m3 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K56' RP3 PLC. clear K56'.
      assert (ZZA3 : rw_cells psegsS m3 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))]) by zs_over_hookPi ZZA RP3 PLC.
      assert (ZZF3 : rw_cells psegsS m3 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))]) by zs_over_hookPi ZZF RP3 PLC.
      assert (K16' : rw_cells psegsS m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM.
      assert (Z16 : rw_cells psegsS m3 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K16' RP3 PLC. clear K16'.
      assert (K40' : rw_cells psegsS m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM.
      assert (Z40 : rw_cells psegsS m3 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K40' RP3 PLC. clear K40'.
      assert (Z48' : rw_cells psegsS m3 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi Z48 RP3 PLC.
      assert (K88' : rw_cells psegsS m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM.
      assert (Z88 : rw_cells psegsS m3 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_over_hookPi K88' RP3 PLC. clear K88'.
      assert (K96' : rw_cells psegsS m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM.
      assert (Z96 : rw_cells psegsS m3 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi K96' RP3 PLC. clear K96'.
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegsS m3 A cs)
          by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
      

      assert (BODYS : rw_cells psegsS m3 S [CB 7176 body1]) by (first [exact BODY1 | rewrite ES; exact BODY1]).
      assert (LBODY : length body1 = 7176%nat) by (destruct BODYS as [[[W _] _] _]; exact W).
      assert (BODYh : hide (rw_cells psegsS m3 S [CB 7176 body1])) by exact BODYS.
      rewrite <- LBODY in BODYS.
      pose proof (piece_cb m3 S body1 0 8 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as P0.
      pose proof (piece_cb m3 S body1 8 7168 BODYS ltac:(rewrite LBODY; apply Nat.leb_le; vm_compute; reflexivity)) as PT.
      change (Z.of_nat 0) with 0 in P0. rewrite Z.add_0_r in P0. change (Z.of_nat 8) with 8 in PT.
      destruct (cells8_c8 _ _ _ P0 eq_refl) as (v0 & C0m3). clear P0 BODYS.
      

      

      zstep. assert (BQ7 : bv_eqb (Z_to_bv 64 S) z64 = false).
      { pose proof (@ATOP_hi rc) as AHq. clear - ES RA1 RA4 AHq.
        destruct (bv_eqb (Z_to_bv 64 S) z64) eqn:B7; [exfalso; zify_cond B7; brlia B7| reflexivity]. }
      rewrite BQ7. clear BQ7. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply memset_Z0 with (D := S + 8) (n := 7168) (junk := ZiInitCellP.sl body1 8 7168);
        [clear - ES RA1; lia| clear - ES RA4 AH; lia| lia| exact PT| exact MI3|].
      intros t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB.
        exact (init2_P2_accepted1b d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP K0 K8 K12 K16 K24 K32 K36 K40 K56 K88 K92 K96 K104 ERRh MU WM Z48 ST junk USP ERR0 WOKS HP0 AUX0 HPR1 GB1 wr w WBD WOK WRR ist1 eq_refl q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 HP3 SO3 HDR1 body1 S ES BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RA5 ERR3h PVS AH ARB Z56 ZZA3 ZZF3 Z16 Z40 Z48' Z88 Z96 FR1 LBODY BODYh PT v0 C0m3 t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m m5 MU5 WM5 MI5 ZB).
  Qed.
  

  Lemma init2_P2_zrefused :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
      (HA : Z -> option Z)
      (m : mem)
      (ra : word)
      (sp : word)
      (gp : word)
      (tp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo : Z)
      (ab : Z)
      (pv : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0 : mem)
      (AR : rw_cells psegsS m0 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsS m0 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsS m0 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsS m0 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0)
      (ATL : ATOP <= lo)
      (LOSP : lo + 16384 <= bv_unsigned sp)
      (SPAB : bv_unsigned sp <= ab)
      (AB : ab <= 2 ^ 47)
      (SP16 : bv_unsigned sp mod 16 = 0)
      (TP : tp = Z_to_bv 64 RATP)
      (RAE : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (SCH : 0 <= d_sched32 d < 2 ^ 32)
      (AN0 : 0 <= d_alloc_n d)
      (AN1 : d_alloc_n d + 1 < 2 ^ 31)
      (CFG : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (PV8 : pv mod 8 = 0)
      (PV0 : 0 < pv)
      (PLC : (exists b : block, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)
      (PVAB : pv + 112 <= ab)
      (WBR : - 2 ^ 31 <= wb < 2 ^ 31)
      (AL : 140735332483072 <= ATOP)
      (PVB : pv + 112 <= ATOP /\ (pv + 112 <= 65536 \/ AddrPS.img_hi <= pv) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2 ^ 47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv)
      (ZZA : rw_cells psegsS m0 (pv + 64) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))])
      (ZZF : rw_cells psegsS m0 (pv + 72) [C8 (Z_to_bv 64 (symaddr ((SymPS.s_fa_zfree_hook + 0x0)%Z)))])
      (ZOP : rw_cells psegsS m0 (pv + 80) [C8 z64])
      (ZKh : hide (rw_cells psegsS m pv [C8 z64] /\ rw_cells psegsS m (pv + 8) [C4 z64] /\ rw_cells psegsS m (pv + 12) [CB 4 (zb 4)] /\ rw_cells psegsS m (pv + 16) [C8 z64] /\ rw_cells psegsS m (pv + 24) [C8 z64] /\ rw_cells psegsS m (pv + 32) [C4 z64] /\ rw_cells psegsS m (pv + 36) [CB 4 (zb 4)] /\ rw_cells psegsS m (pv + 40) [C8 z64] /\ rw_cells psegsS m (pv + 56) [C8 z64] /\ rw_cells psegsS m (pv + 88) [C4 z64] /\ rw_cells psegsS m (pv + 92) [CB 4 (zb 4)] /\ rw_cells psegsS m (pv + 96) [C8 z64] /\ rw_cells psegsS m (pv + 104) [C8 z64]))
      (ERRh : rw_cells psegsS m RERRNO [C4 errv])
      (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv + 48, pv + 56)] m m0)
      (WM : wmono psegsS m m0)
      (Z48 : rw_cells psegsS m0 (pv + 48) [C8 z64])
      (ST : stk psegsS m0 lo (bv_unsigned sp + -32))
      (junk : list byte)
      (FR0 : rw_cells psegsS m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32)
      (ERR0 : rw_cells psegsS m0 RERRNO [C4 errv])
      (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)])
      (HP0 : RHEAP st (LB ++ LBL) m0)
      (AUX0 : rauxv_ok m0 ab)
      (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab)
      (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    evt psegsS (fun ms' : machine_state => implM psegsS (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (d_alloc_n d)] |})) (fun p : option (Prog.blk * (Z -> Z)) * zghost => match p.1 with | Some (b, _) => fun s : zghost => Prog.mbind (Inflate.inflateReset2 ivar_16 (hooksD req_fa G0) (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) (fun _ : Z => 0) b) None) (arr_make 0 0)) HEAD) (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) wb s) (fun p1 : inflate_state * zstrm * Z * zghost => (let '(s12, z, ret) := p1.1 in if negb (ret =? Z_OK) then fun s13 : zghost => Prog.mbind (Prog.MRet ((), {| zg_tick := zg_tick s13; zg_sched32 := zg_sched32 s13; zg_cfg := zg_cfg s13; zg_log := ZF b :: zg_log s13 |})) (fun p3 : () * zghost => ZIface.sret (None, zret0 z ret) p3.2) else ZIface.sret (Some s12, zret0 z ret)) p1.2) | None => ZIface.sret (None, zret0 (zs_set_msg MSG_NULL (zc_strm {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |})) Z_MEM_ERROR) end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (fun d0 : DS => sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (fun (r : option inflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 (zr_rc zr))) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m' /\ - (2147483648) <= zr_rc zr < 2147483648 /\ match os with | Some ist => zr_rc zr = Z_OK /\ Permutation.Permutation (map fst nb) (inf_blks ist) /\ ZiRepP.srep_inf m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells' /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 112)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z)))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 wb)) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-6))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (symaddr ((SymPS.s_fa_zalloc_hook + 0x0)%Z))) fc None m0 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1.
      cbn [Prog.mbind fst snd].
      eapply evt_cut.
      { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
          [exact HPR1| lia| lia| unfold HOOK_HDR; lia| exact GB1]. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                            & E1 & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
      subst ms1. rewrite USP in RP', ST'.
      replace (ret_pc (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z)))) with (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR1 : rw_cells psegsS m2 A cs)
          by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; lia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; lia])
      end.
      clear FR0.
       
      zstep. bt B6. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST' (bv_unsigned sp). zstep. zstep. zstep.
      apply evt_done.
      cbn [rev app zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
       
      unfold hide in ZKh. destruct ZKh as (K0 & K8 & K12 & K16 & K24 & K32 & K36 & K40 & K56 & K88 & K92 & K96 & K104).
      assert (FRESH2 : rw_cells psegsS m2 pv fresh_zstream_cells').
      { unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK''.
        apply fresh_join.
        - assert (C : rw_cells psegsS m0 pv [C8 (Z_to_bv 64 0)]) by zs_to_m0 K0 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 8) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K8 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 4)]) by zs_to_m0 K12 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 16) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K16 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 24) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K24 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 32) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K32 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 4)]) by zs_to_m0 K36 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 40) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K40 MU WM. zs_over_hookPi C RP' PLC.
        - zs_over_hookPi Z48 RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 56) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K56 MU WM. zs_over_hookPi C RP' PLC.
        - zs_over_hookPi ZZA RP' PLC.
        - zs_over_hookPi ZZF RP' PLC.
        - zs_over_hookPi ZOP RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 88) [C4 (Z_to_bv 64 0)]) by zs_to_m0 K88 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 4)]) by zs_to_m0 K92 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 96) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K96 MU WM. zs_over_hookPi C RP' PLC.
        - assert (C : rw_cells psegsS m0 (pv + 104) [C8 (Z_to_bv 64 0)]) by zs_to_m0 K104 MU WM. zs_over_hookPi C RP' PLC. }
      assert (MSG2 : rw_cells psegsS m2 (pv + 48) [C8 (Z_to_bv 64 0)]) by zs_over_hookPi Z48 RP' PLC.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM'|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by lia; unfold ZI_TICKS; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP'|].
      split; [reflexivity|].
      split; [unfold dd_tick in AEF'; exact AEF'|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
          constructor; [right; cbn [fst snd]; split; lia| constructor; [left; cbn [fst snd]; intros a Ha; unfold ziiX, ZSTRM_SIZE'; left; lia| constructor]].
        - eapply rpres_weaken; [exact RP'| lia| auto| intros a Ha; right; exact Ha]. }
      cbn [zr_rc zr_strm zret0 zs_msg zs_set_msg zc_strm]. split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact FRESH2|].
      exists 0. split; [reflexivity| exact MSG2].
  Qed.
  Theorem init2_P2 : inflateInit2_stmtP2.
  Proof.
    unfold inflateInit2_stmtP2. intros until errv.
    intros HP LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZSF PV8 PV0 PVBLK PVAB WBR.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZI_STACK_P in LOSP. unfold ZI_TICKS in AN1. unfold ZSTRM_SIZE', P_ZLIB_VERSION_STR', P_INFLATEINIT2_ in *.
     
    rename PVBLK into PLC.
    assert (PVB : (pv + 112 <= ATOP /\ (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv))
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab /\ ab <= 2^47 /\ AddrPS.img_hi <= pv /\ ATOP <= pv)).
    { destruct PLC as [(pb & PBin & PB0 & PB1)|(F0 & F1)]; [left| right; lia].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP PBin) as (QB0 & QB1 & QB2 & QB3 & QB4). lia. }
    destruct (fresh_split m pv ZSF) as (Z0 & Z8 & Z12 & Z16 & Z24 & Z32 & Z36 & Z40 & Z48 & Z56 & ZZA & ZZF & ZOP & Z88 & Z92 & Z96 & Z104).
    clear ZSF.
     
    assert (ZKh : hide (rw_cells psegsS m pv [C8 (Z_to_bv 64 0)] /\ rw_cells psegsS m (pv + 8) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegsS m (pv + 12) [CB 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 4)] /\ rw_cells psegsS m (pv + 16) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegsS m (pv + 24) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsS m (pv + 32) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegsS m (pv + 36) [CB 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 4)] /\ rw_cells psegsS m (pv + 40) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegsS m (pv + 56) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsS m (pv + 88) [C4 (Z_to_bv 64 0)]
               /\ rw_cells psegsS m (pv + 92) [CB 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiInitP.zb 4)] /\ rw_cells psegsS m (pv + 96) [C8 (Z_to_bv 64 0)]
               /\ rw_cells psegsS m (pv + 104) [C8 (Z_to_bv 64 0)])) by (unfold hide; tauto).
    clear Z0 Z8 Z12 Z16 Z24 Z32 Z36 Z40 Z56 Z88 Z92 Z96 Z104.
    assert (ERRh : hide (rw_cells psegsS m RERRNO [C4 errv])) by exact ERR. clear ERR.
    unfold P_FA_ZALLOC_HOOK'', P_FA_ZFREE_HOOK'' in *.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateInit2_m.
    apply implM_prefix'.
     
    zstep. zstep. bf B0. zstep. zstep. bf B1. zstep. zstep. zstep. bf B2. zstep. bf B3.
     
    zstep. zstep. zstep. bt B4.
     
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. bt B5.
    

    zstep. zstep. zstep. zstep. zstep. zstep.
     
    match type of MU with munch _ _ ?mm => first [constr_eq mm m0 | rename mm into m0] end.
     
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; lia).
    unfold hide in ERRh.
    assert (ERR0 : rw_cells psegsS m0 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERRh| exact MU| exact WM| cbn [disjoint_from]; unfold RERRNO; simpl_sizes; lia]. }
    assert (WOKS : Forall (rclient_write_ok (LB ++ LBL)) [(bv_unsigned sp - 32, bv_unsigned sp); (pv + 48, pv + 56)]).
    { constructor; [left; cbn [fst]; lia| constructor; [| constructor]].
      plcPi PLC. }
    assert (HP0 : RHEAP st (LB ++ LBL) m0) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WOKS]).
    assert (AUX0 : rauxv_ok m0 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
    assert (HPR1 : hook_preR d st (LB ++ LBL) m0 errv (Z_to_bv 64 (symaddr ((SymPS.s_inflateInit2_ + 0x80)%Z))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_preR. rewrite USP.
      split; [exact HP0|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]|].
      split; [exact ERR0|]. split; [exact AUX0|]. split; [exact MI|].
      split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 32) with h by lia; exact ST end|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
    -  
        exact (init2_P2_zrefused d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1).
    -  
      cbn [Prog.mbind fst snd].
       
      destruct (H_reset2U.ir2_wb wb) as [[bad wr] w] eqn:WBD.
      assert (DEC : (bad = false /\ (w = 0 \/ 8 <= w <= 15)) \/ ~ H_reset2U.ir2_ok wb).
      { unfold H_reset2U.ir2_ok. rewrite WBD. destruct bad; [right; intros (Hb & _); discriminate|].
        destruct (Z.eq_dec w 0) as [W0|W0]; [left; split; [reflexivity| left; exact W0]|].
        destruct (Z_le_dec 8 w) as [W8|W8]; [destruct (Z_le_dec w 15) as [W15|W15]|].
        - left. split; [reflexivity| right; lia].
        - right. intros (_ & [Hw|Hw]); lia.
        - right. intros (_ & [Hw|Hw]); lia. }
      destruct DEC as [(BF & WOK)|NOK].
      2: {  
        exact (init2_P2_refused ZAG ZFR d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD NOK).
      }
        exact (init2_P2_accepted d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb errv HP LBL0 m0 AR NC EL rest RL EXT AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PV8 PV0 PLC PVAB WBR AL PVB ZZA ZZF ZOP ZKh ERRh MU WM Z48 ST junk FR0 USP ERR0 WOKS HP0 AUX0 HPR1 GB1 bad wr w WBD BF WOK).
  Qed.
End Init2P.

 
Section Discharge2.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem init2_P2_ok : inflateInit2_stmtP2.
  Proof.
    exact (init2_P2 HookRawPProof.zalloc_hook_denied_ok (HookRawPProof.zalloc_hook_granted_ok MALLOC)
                    (HookRawPProof.zfree_hook_raw_ok FREE)).
  Qed.

   
  Theorem init2_P_ok : ZiStmtDP.inflateInit2_stmtP ZiRepP.srep_inf.
  Proof. exact init2_P2_ok. Qed.
End Discharge2.
