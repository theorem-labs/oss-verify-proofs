(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookUEProof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookUProof. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiBackStmtDU ZiBackRepU ZiBackEndU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma wsize_val : forall wb, 8 <= wb <= 15 -> bv_swrap 32 (Z.shiftl 1 (wb mod 32)) = shl32 1 wb.
Proof.
  intros wb H.
  assert (C : wb = 8 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

Section StmtE.
  Context {rc : runConstT}.
  Variable brep_inf : mem -> (N -> option block) -> Z -> Z -> inflate_state -> Prop.

  Definition inflateBackInit_stmtUE : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv w wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsUS m pv ZiStmtDU.fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
       
      0 < w < 2^64 -> 8 <= wb <= 15 ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, z1, rcv) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDU.zbiX pv) m m'
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks ist) /\ 0 < is_wsize ist <= ZiBackStmtDU.WIN_U
                              /\ is_wnext ist = 0 /\ is_sane ist = 1    
                              /\ exists (S : Z) (j1 j2 : list byte),
                                   ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ZiBackStmtDU.ISTATE_SIZE
                                   /\ rw_cells psegsUS m' pv (ZiBackStmtDU.zstrm_back_cells j1 S j2)
                                   /\ brep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsUS m' pv ZiStmtDU.fresh_zstream_cells'
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE') a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiBackStmtDU.U_INFLATEBACKINIT_) fc None m (seg_rom psegsUS)).
End StmtE.

Section Init.
  Context {rc : runConstT}.
  Hypothesis ZALLOC : zalloc_hookUE G0.

   

   
  Lemma backinit__s224 :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv w wb : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0' : mem),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegsUS m0'),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PP : 0 < pv),
    forall (PHI : pv + 112 <= 2 ^ 64),
    forall (SPV : bv_unsigned sp <= pv),
    forall (PAB : pv + 112 <= ab),
    forall (WP : 0 < w < 2 ^ 64),
    forall (WB : 8 <= wb <= 15),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv, pv + 112)] m m0'),
    forall (WM : wmono psegsUS m m0'),
    forall (ST : stk psegsUS m0' lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32),
    forall (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    forall (d' : DS),
    forall (s' : PState),
    forall (t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m : word),
    forall (FRm : bvmap 5 word),
    forall (fcm : bv 32),
    forall (m2 : mem),
    forall (errv2 : word),
    forall (A : Z),
    forall (FRM2 : frm0 fcm),
    forall (p : bptr),
    forall (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1))),
    forall (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d)),
    forall (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2),
    forall (SOE : ps_so s' = ps_so st),
    forall (m1 : mem),
    forall (AR2 : rw_cells psegsUS m1 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC2 : rw_cells psegsUS m1 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))]),
    forall (EL2 : rw_cells psegsUS m1 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))]),
    forall (rest2 : list byte),
    forall (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat),
    forall (EXT2 : rw_cells psegsUS m1 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)]),
    forall (MI2 : mem_inv psegsUS m1),
    forall (ERR2 : rw_cells psegsUS m1 RERRNO [C4 errv2]),
    forall (AUX2 : rauxv_ok m2 ab),
    forall (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -32) hook_X m0' m2),
    forall (LR2' : lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)]),
    forall (HDR : rw_cells psegsUS m1 A [C8 (Z_to_bv 64 (1 * 7176))]),
    forall (body : list byte),
    forall (BODYw : rw_cells psegsUS m1 (A + 128) [CB (4000 - 0) (firstn (4000 - 0) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (3064 - 0) (firstn (3064 - 0) (skipn (4000 - 0) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))]),
    forall (BR1 : 0 < A),
    forall (BR5 : A + (32 + 1 * 7176) <= AddrUS.img_lo ∨ AddrUS.img_hi <= A),
    forall (BR4 : A + (32 + 1 * 7176) <= ATOP),
    forall (BR3 : 0 <= 32 + 1 * 7176),
    forall (NHX : ∀ a : Z, bv_unsigned sp + -32 <= a → ¬ hook_X a),
    forall (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m1),
    forall (WM3 : wmono psegsUS m2 m1),
    forall (ZS2 : rw_cells psegsUS m1 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (A + 32)); C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]]),
    forall (BODYa : rw_cells psegsUS m1 (A + 32) [CB 32 (firstn 32 body); C4 (Z_to_bv 64 32768); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 (shl32 1 wb)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); C8 (Z_to_bv 64 w)]),
    forall (BODYs : rw_cells psegsUS m1 (A + 7192) [C4 (Z_to_bv 64 1); CB 12 (firstn 12 (skipn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))]),
    forall (ST2 : stk psegsUS m1 lo (bv_unsigned sp)),
    ∃ (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32))))) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (A + 32))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 32768)) (TNode TEmpty (Some t3m) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (A + 8224))) (TNode TEmpty (Some t5m) TEmpty))))) FRm (ret_pc ra) fcm None m1 (seg_rom psegsUS) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP s' (LB ++ NL ++ LBL) m' ∧ ps_so s' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv2] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDU.zbiX pv) m m' ∧ - (2147483648) <= Z_OK < 2147483648 ∧ Z_OK = Z_OK ∧ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) ∧ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDU.WIN_U ∧ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 ∧ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 ∧ ∃ (S : Z) (j1 j2 : list byte), ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDU.ISTATE_SIZE ∧ rw_cells psegsUS m' pv (ZiBackStmtDU.zstrm_back_cells j1 S j2) ∧ ZiBackRepU.brep_infU m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE m1 AR2 NC2 EL2 rest2 RL2 EXT2 MI2 ERR2 AUX2 RP2 LR2' HDR body BODYw BR1 BR5 BR4 BR3 NHX MU3 WM3 ZS2 BODYa BODYs ST2.
    unfold PAEF_BLOCK in AR2, NC2, EL2.
    unfold PAEF_EXT in EXT2.
    unfold RERRNO in ERR2.
      clear SP16 RAE.    
      set (ist := iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax
                    (is_of_oracle (iv_lay ivar_16) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None)
                    (arr_make 0 0)) 0) 0) 1).
      assert (ISELF : is_self_blk ist = Z.to_N (d_alloc_n d)) by reflexivity.
      assert (IWB : is_window_blk ist = None) by reflexivity.
       
       
      match type of BODYa with rw_cells ?sg ?mm _ ?csa => match type of BODYw with rw_cells _ _ _ ?csw =>
        match type of BODYs with rw_cells _ _ _ ?css =>
          assert (BODY : rw_cells sg mm (A + 32) (csa ++ csw ++ css));
          [ assert (Ea : Z.of_nat (cells_size csa) = 96) by (vm_compute; reflexivity);
            assert (Ew : Z.of_nat (cells_size csw) = 7064) by (vm_compute; reflexivity);
            apply Startup_kit.rw_cells_app; split; [exact BODYa|]; apply Startup_kit.rw_cells_app; split;
            [ replace (A + 32 + Z.of_nat (cells_size csa)) with (A + 128) by lia; exact BODYw
            | replace (A + 32 + Z.of_nat (cells_size csa) + Z.of_nat (cells_size csw)) with (A + 7192) by lia; exact BODYs ]
          | cbn [app] in BODY; clear BODYa BODYw BODYs ] end end end.
       
      match type of BODY with rw_cells _ ?mm _ _ =>
        assert (BODY' : exists j0 j1 jp j3 j3' j4, rw_cells psegsUS mm (A + 32) (ZiBackRepU.bstate_cells j0 j1 jp j3 j3' j4 w ist)) end.
      { match type of BODY with
          rw_cells _ _ _ [CB _ ?x0; _; CB _ ?x1; _; _; _; _; CB _ ?xp; _; CB _ ?x3; CB _ ?x3'; _; CB _ ?x4] =>
          exists x0, x1, xp, x3, x3', x4 end.
        pose proof BODY as [[BWF _] _].
        eapply rw_cells_recast; [exact BODY| | reflexivity| reflexivity].
        cbn in BWF |- *. first [solve [clear - BWF; tauto]| tauto]. }    
      do 17 eexists. eexists. eexists.
      split; [reflexivity|].
      split; [exact FRM2|].
      split; [rewrite ED; reflexivity|].
      split.
      { rewrite ED. cbn [d_alloc_n sd_alloc_n]. rewrite m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia. lia. }
      split.
      { intros b0 [<-|[]]. rewrite ED. cbn [d_alloc_n sd_alloc_n fst]. rewrite m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia.
        rewrite Z2N.id by lia. lia. }
      split; [repeat constructor; intros []|].
      split; [exact LR2'|].
      split.
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU3| exact WM3|].
        constructor; [left; cbn [fst snd]; lia|]. constructor; [| constructor].
        right; right. exists (p, A, 32 + 1 * 7176). cbn [fst snd blk_addr blk_size].
        split; [apply in_or_app; right; left; reflexivity| lia]. }
      split; [exact SOE|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR2|]; split; [exact NC2|]; split; [exact EL2|]; exists rest2; split; [exact RL2| exact EXT2]|].
      split; [exact MI2|]. split; [exact ST2|]. split; [unfold RERRNO; exact ERR2|].
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; unfold ATOP in *; lia| constructor]]. }
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| unfold ATOP in *; lia].
          constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; intros a Ha; left; exact Ha| constructor].
        - eapply rpres_trans.
          + eapply rpres_weaken; [exact RP2| lia| intros b Hb; exact Hb| intros a Ha; right; exact Ha].
          + eapply HookUProof.rpres_of_munch; [exact MU3| exact WM3|].
            intros a Ha HC HX. unfold ZiBackStmtDU.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE' in HX. cbn [outside].
            split; [lia|]. split; [| exact I].
            destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]]; [lia| unfold ATOP in *; lia|].
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HEAP2) as ND.
            assert (Hb' : In b (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL)) by (apply in_app_or in Hb; destruct Hb; apply in_or_app; [left| right; right]; assumption).
            assert (NE : blk_id (p, A, 32 + 1 * 7176) <> blk_id b).
            { intros E0. rewrite !map_app in ND. cbn [map app] in ND. apply List.NoDup_remove_2 in ND. apply ND.
              rewrite E0, <- map_app. apply in_map. exact Hb. }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HEAP2 ltac:(apply in_or_app; right; left; reflexivity) Hb' NE) as DJ.
            cbn in DJ. lia. }
      split; [unfold Z_OK; lia|].
      split; [reflexivity|]. split; [cbn; apply Permutation_refl|].
      split.
      { assert (EW : is_wsize ist = shl32 1 wb) by reflexivity. rewrite EW. unfold ZiBackStmtDU.WIN_U, SC_WIN. clear -WB.
        assert (C : wb = 8 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
        destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; split; vm_compute; first [reflexivity| intros H; discriminate H]. }
      split; [reflexivity|]. split; [reflexivity|].    
      exists (A + 32), (repeat (Z_to_bv 8 0) 56), (repeat (Z_to_bv 8 0) 24).
      assert (GR : ZRepU.grant_at (bmap ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d) ([(p, A, 32 + 1 * 7176)] ++ LBL)) (is_self_blk ist) (A + 32) ZiBackStmtDU.ISTATE_SIZE).
      { exists (p, A, 32 + 1 * 7176). rewrite ISELF. cbn [bmap app]. rewrite N.eqb_refl.
        split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, ZiBackStmtDU.ISTATE_SIZE, SIZEOF_inflate_state. lia. }
      split; [exact GR|].
      split.
      { unfold ZiBackStmtDU.zstrm_back_cells, ZiStmtDU.U_FA_ZALLOC_HOOK'', ZiStmtDU.U_FA_ZFREE_HOOK''.
        eapply rw_cells_recast; [exact ZS2| | reflexivity| reflexivity]. cbn. repeat split; reflexivity. }
      split; [exact GR|]. split; [exact IWB|].
      destruct BODY' as (j0 & j1 & jp & j3 & j3' & j4 & BC). exists j0, j1, jp, j3, j3', j4.
      split; [exact BC| split; [reflexivity| split; reflexivity]].    
  Qed.

   
  Lemma backinit__s208 :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv w wb : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0' : mem),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegsUS m0'),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PP : 0 < pv),
    forall (PHI : pv + 112 <= 2 ^ 64),
    forall (SPV : bv_unsigned sp <= pv),
    forall (PAB : pv + 112 <= ab),
    forall (WP : 0 < w < 2 ^ 64),
    forall (WB : 8 <= wb <= 15),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv, pv + 112)] m m0'),
    forall (WM : wmono psegsUS m m0'),
    forall (ST : stk psegsUS m0' lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32),
    forall (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    forall (d' : DS),
    forall (s' : PState),
    forall (t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m : word),
    forall (FRm : bvmap 5 word),
    forall (fcm : bv 32),
    forall (m2 : mem),
    forall (errv2 : word),
    forall (A : Z),
    forall (FRM2 : frm0 fcm),
    forall (p : bptr),
    forall (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1))),
    forall (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d)),
    forall (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2),
    forall (SOE : ps_so s' = ps_so st),
    forall (AR2 : rw_cells psegsUS m2 PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC2 : rw_cells psegsUS m2 (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))]),
    forall (EL2 : rw_cells psegsUS m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))]),
    forall (rest2 : list byte),
    forall (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat),
    forall (EXT2 : rw_cells psegsUS m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)]),
    forall (MI2 : mem_inv psegsUS m2),
    forall (ST2 : stk psegsUS m2 lo (bv_unsigned sp + -32)),
    forall (ERR2 : rw_cells psegsUS m2 RERRNO [C4 errv2]),
    forall (AUX2 : rauxv_ok m2 ab),
    forall (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -32) hook_X m0' m2),
    forall (LR2' : lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)]),
    forall (HDR : rw_cells psegsUS m2 A [C8 (Z_to_bv 64 (1 * 7176))]),
    forall (body : list byte),
    forall (BODYa : rw_cells psegsUS m2 (A + 32) [CB 32 (firstn 32 body); CB 4 (firstn 4 (skipn 32 body)); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); CB 4 (firstn 4 (skipn 32 (skipn 4 (skipn 32 body)))); CB 4 (firstn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); CB 8 (firstn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))]),
    forall (BODYw : rw_cells psegsUS m2 (A + 128) [CB (Z.to_nat 4000) (firstn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (Z.to_nat 3064) (firstn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))]),
    forall (BODYs : rw_cells psegsUS m2 (A + 7192) [CB 4 (firstn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))); CB 12 (firstn 12 (skipn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))]),
    forall (BR1 : 0 < A),
    forall (BR2 : A mod 16 = 0),
    forall (BR5 : A + (32 + 1 * 7176) <= AddrUS.img_lo ∨ AddrUS.img_hi <= A),
    forall (BR4 : A + (32 + 1 * 7176) <= ATOP),
    forall (BR3 : 0 <= 32 + 1 * 7176),
    forall (NHX : ∀ a : Z, bv_unsigned sp + -32 <= a → ¬ hook_X a),
    forall (ZS2 : rw_cells psegsUS m2 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); CB 8 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]]),
    forall (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m2),
    forall (WM3 : wmono psegsUS m2 m2),
    evt psegsUS (λ ms' : machine_state, ∃ (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP s' (LB ++ NL ++ LBL) m' ∧ ps_so s' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv2] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDU.zbiX pv) m m' ∧ - (2147483648) <= Z_OK < 2147483648 ∧ Z_OK = Z_OK ∧ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) ∧ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDU.WIN_U ∧ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 ∧ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 ∧ ∃ (S : Z) (j1 j2 : list byte), ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDU.ISTATE_SIZE ∧ rw_cells psegsUS m' pv (ZiBackStmtDU.zstrm_back_cells j1 S j2) ∧ ZiBackRepU.brep_infU m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0m t1m t2m (Z_to_bv 64 w) (Z_to_bv 64 wb) (Z_to_bv 64 (A + 32)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FRm (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) fcm None m2 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BODYa BODYw BODYs BR1 BR2 BR5 BR4 BR3 NHX ZS2 FR2 MU3 WM3.
    unfold PAEF_BLOCK in AR2, NC2, EL2.
    unfold PAEF_EXT in EXT2.
    unfold RERRNO in ERR2.
      zstep. br_f B10. clear B10.
      zstep. zstep. zstep. zstep.
      rewrite (land7_mod8 (A + 32)) by lia. br_f B11. clear B11.
      clear BR2.    
      

      zstep. zstep. zstep. zstep.    
      zstep. zstep. zstep.    
      zstep. zstep. zstep. zstep.    
       
      change (Z.to_nat 4000) with (4000 - 0)%nat in BODYw. change (Z.to_nat 3064) with (3064 - 0)%nat in BODYw.
      zstep.
      rewrite (wsize_val wb WB) in BODYa.
       
      zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
      apply evt_done. cbv beta.
      exact (backinit__s224 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE m1 AR2 NC2 EL2 rest2 RL2 EXT2 MI2 ERR2 AUX2 RP2 LR2' HDR body BODYw BR1 BR5 BR4 BR3 NHX MU3 WM3 ZS2 BODYa BODYs ST2).
  Qed.

   
  Lemma backinit__s168 :
    forall (d : DS),
    forall (st : PState),
    forall (LB LBL : list block),
    forall (m : mem),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo ab pv w wb : Z),
    forall (errv : word),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBL0 : lbl_rel (d_blocks d) LBL),
    forall (m0' : mem),
    forall (AR : rw_cells psegsUS m0' PAEF_BLOCK [C1 (Z_to_bv 8 1)]),
    forall (NC : rw_cells psegsUS m0' (PAEF_BLOCK + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
    forall (EL : rw_cells psegsUS m0' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
    forall (rest : list byte),
    forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
    forall (EXT : rw_cells psegsUS m0' PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
    forall (ERR : rw_cells psegsUS m0' RERRNO [C4 errv]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegsUS m0'),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (SP16 : bv_unsigned sp mod 16 = 0),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (PP : 0 < pv),
    forall (PHI : pv + 112 <= 2 ^ 64),
    forall (SPV : bv_unsigned sp <= pv),
    forall (PAB : pv + 112 <= ab),
    forall (WP : 0 < w < 2 ^ 64),
    forall (WB : 8 <= wb <= 15),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (MU : munch [(bv_unsigned sp + -32, bv_unsigned sp); (pv, pv + 112)] m m0'),
    forall (WM : wmono psegsUS m m0'),
    forall (ST : stk psegsUS m0' lo (bv_unsigned sp + -32)),
    forall (junk : list byte),
    forall (FR0 : rw_cells psegsUS m0' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (ZS : rw_cells psegsUS m0' pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); CB 8 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]]),
    forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32),
    forall (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab),
    forall (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
    forall (d' : DS),
    forall (s' : PState),
    forall (ms' : machine_state),
    forall (PO : let '(o, d') := (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)), d') in ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' (Z_to_bv 64 w) (Z_to_bv 64 wb) (Z_to_bv 64 match NL with | [] => 0 | [blk] => blk_addr blk + HOOK_HDR | blk :: _ :: _ => 0 end) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m s')) <> Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (m32 (d_alloc_n d + 1)) ∧ match o with | Some (b, _) => b = Z.to_N (d_alloc_n d) ∧ ∃ p0 : bptr, nb = [(b, (p0, req_fa 1 7176))] | None => nb = [] ∧ NL = [] end ∧ lbl_rel nb NL ∧ RHEAP s' (LB ++ NL ++ LBL) m' ∧ ps_so s' = ps_so st ∧ (∀ blk : block, In blk NL → rw_cells psegsUS m' (blk_addr blk) [C8 (Z_to_bv 64 (1 * 7176))] ∧ ∃ body : list byte, rw_cells psegsUS m' (blk_addr blk + HOOK_HDR) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) hook_X m0' m'),
    evt psegsUS (λ ms'0 : machine_state, let '(os, _, rcv) := (Some (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1), zs_set_msg MSG_NULL zstrm0, Z_OK) in ∃ (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP s' (LB ++ NL ++ LBL) m' ∧ ps_so s' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDU.zbiX pv) m m' ∧ - (2147483648) <= rcv < 2147483648 ∧ match os with | Some ist => rcv = Z_OK ∧ Permutation (map fst nb) (inf_blks ist) ∧ 0 < is_wsize ist <= ZiBackStmtDU.WIN_U ∧ is_wnext ist = 0 ∧ is_sane ist = 1 ∧ ∃ (S : Z) (j1 j2 : list byte), ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ZiBackStmtDU.ISTATE_SIZE ∧ rw_cells psegsUS m' pv (ZiBackStmtDU.zstrm_back_cells j1 S j2) ∧ ZiBackRepU.brep_infU m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rw_cells psegsUS m' pv ZiStmtDU.fresh_zstream_cells' end) ms'.
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PP PHI SPV PAB WP WB AL AH MU WM ST junk FR0 ZS USP HPRE BIT d' s' ms' PO.
    unfold PAEF_BLOCK in AR, NC, EL.
    unfold PAEF_EXT in EXT.
    unfold RERRNO in ERR.
      destruct PO as (t0m & t1m & t2m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & FRm & fcm & m2 & nb & NL
                      & EMS & CB2 & FRM2 & ED & ONB & LR2 & HEAP2 & SOE & BLK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      destruct ONB as (EB & p & ->). subst ms'.
      pose proof LR2 as LR2'.
      destruct NL as [|blk [|blk' NL']]; cbn in LR2; try contradiction; [| destruct LR2 as (_ & _ & [])].
      destruct LR2 as (EI & EN & _).
      destruct (BLK2 blk (or_introl eq_refl)) as [HDR (body & BODY)]. clear BLK2.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HEAP2 ltac:(apply in_or_app; right; left; reflexivity)) as (BR1 & BR2 & BR3 & BR4 & BR5).
      destruct blk as [[q A] n]. cbn [blk_addr blk_size blk_id fst snd] in *. subst q n.
      unfold HOOK_HDR, req_fa in *.
      rewrite USP in ST2, RP2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NHX : forall a, bv_unsigned sp + -32 <= a -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (ZS2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 ZS ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      assert (FR2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 FR0 ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      clear ZS FR0.
      destruct AEF2 as (AR2 & NC2 & EL2 & (rest2 & RL2 & EXT2)). unfold PAEF_BLOCK, PAEF_EXT in AR2, NC2, EL2, EXT2.
      unfold RERRNO in ERR2.
      clear AR NC EL EXT ERR.
      

      

      apply (rw_cells_split_CB psegsUS m2 (A + 32) [] _ _ _ [32; 4; 32; 4; 4; 4; 4; 4; 8; Z.to_nat 4000; Z.to_nat 3064; 4; 12]%nat) in BODY; [| reflexivity].
      cbn [mk_CB_cells app] in BODY.
      

      match type of BODY with rw_cells ?sg ?mm ?a [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9; ?c10; ?c11; ?c12] =>
        change (rw_cells sg mm a ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ ([c9; c10] ++ [c11; c12]))) in BODY end.
      apply Startup_kit.rw_cells_app in BODY. destruct BODY as [BODYa BODY].
      apply Startup_kit.rw_cells_app in BODY. destruct BODY as [BODYw BODYs].
      match type of BODYw with rw_cells _ _ (_ + Z.of_nat (cells_size ?cs)) _ =>
        let E := fresh "E9" in assert (E : Z.of_nat (cells_size cs) = 96) by (vm_compute; reflexivity); rewrite E in BODYw, BODYs; clear E end.
      match type of BODYs with rw_cells _ _ (_ + Z.of_nat (cells_size ?cs)) _ =>
        let E := fresh "EW" in assert (E : Z.of_nat (cells_size cs) = 7064) by (vm_compute; reflexivity); rewrite E in BODYs; clear E end.
       
      replace (A + 32 + 96 + 7064) with (A + 7192) in BODYs by lia. replace (A + 32 + 96) with (A + 128) in BODYw by lia.
      pose proof (munch_refl [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2) as MU3.
      pose proof (wmono_refl psegsUS m2) as WM3.
      exact (backinit__s208 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BODYa BODYw BODYs BR1 BR2 BR5 BR4 BR3 NHX ZS2 FR2 MU3 WM3).
  Qed.

  Theorem inflateBackInit_proofUE : inflateBackInit_stmtUE ZiBackRepU.brep_infU.
  Proof.
    unfold inflateBackInit_stmtUE. intros until errv.
    intros HP CBRK LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS P8 PP PHI SPV PAB WP WB.
    unfold ZiStmtDU.ZSTRM_SIZE' in *. unfold ZiStmtDU.ZI_STACK_U, ZiStmtDU.ZI_TICKS in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold RERRNO in ERR.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)). unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    unfold ZiStmtDU.fresh_zstream_cells', ZiStmtDU.U_FA_ZALLOC_HOOK'', ZiStmtDU.U_FA_ZFREE_HOOK'' in ZS.
     
    apply (rw_cells_split_CB psegsUS m pv [] 64 _ _ [48; 8; 8]%nat) in ZS; [| reflexivity]. cbn [mk_CB_cells app firstn skipn repeat] in ZS.
    apply HookUProof.implM_prefix'.
    unfold ZiBackStmtDU.U_INFLATEBACKINIT_, ZiStmtDU.U_ZLIB_VERSION_STR'.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv, pv + 112)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep.
    zstep. br_f B1. clear B1.
    zstep. zstep. br_f B2. clear B2.
    zstep.    
    zstep. zstep. br_f B3. clear B3.
    zstep. zstep. zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.swrap32_id (wb + -16)) by lia.
    destruct (bv_ltu (Z_to_bv 64 (wb + -16)) (Z_to_bv 64 (-8))) eqn:B4.
    { exfalso. zify_cond B4. change 18446744073709551615 with (Z.ones 64) in B4. rewrite Z.land_ones in B4 by lia.
      rewrite <- (Z.mod_unique (wb + -16) (2^64) (-1) (wb + -16 + 2^64)) in B4 by lia. lia. }
    zify_cond B4. clear B4.    
    zstep. br_f B5. clear B5.    
    zstep. br_f B6. clear B6.    
    zstep. zstep. rewrite (land7_mod8 pv) by lia. br_f B7. clear B7.
    clear P8.    
    zstep.    
    zstep.    
    zstep. br_t B8. clear B8.    
    zstep. zstep. zstep. zstep. br_t B9. clear B9.    
    zstep. zstep. zstep. zstep. zstep.
    zstep.    
    apply evt_done.
    name_mem m0'.
     
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit by lia; lia).
    assert (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_pre. rewrite USP.
      split.
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
        constructor; [left; cbn [fst snd]; lia| constructor; [left; cbn [fst snd]; lia| constructor]]. }
      split; [exact LBL0|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|]; exists rest; split; [exact RL| exact EXT]|].
      split; [unfold RERRNO; exact ERR|].
      split.
      { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
        constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
      split; [exact MI|]. split; [exact ST|]. split; [exact ATL|].
      split; [unfold HOOK_STACK_U; lia|].
      split; [lia|]. split; [exact AB|]. split; [lia|]. split; [exact TP|].
      split; [rewrite unsigned_lit by lia; reflexivity|].
      split; [exact FRM|]. split; [exact SCH|]. split; [exact AN0|]. split; [exact AN1|]. split; [exact CFG| exact IDS]. }
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    -  
      eapply (ZiBackEndU.implM_zliftD_then req_fa G0 (fun hk => zalloc hk 1 7176) (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false)
                None (None, zs_set_msg MSG_NULL zstrm0, Z_MEM_ERROR)).
      { cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold InfBack.inflateBackInit_m. rewrite (proj2 (Z.ltb_ge wb 8)) by lia. rewrite (proj2 (Z.ltb_ge 15 wb)) by lia.
        cbn [orb]. unfold sbind. cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold zalloc_hookUE in ZALLOC. eapply ZALLOC with (items := 1) (size := 7176) (lo := lo) (ab := ab) (errv := errv); [exact HPRE| lia| lia| unfold HOOK_HDR; lia| exact CBRK]. }
      cbv beta. intros d' s' ms' PO.
      destruct PO as (t0m & t1m & t2m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & FRm & fcm & m2 & nb & NL
                      & EMS & CB2 & FRM2 & ED & ONB & LR2 & HEAP2 & SOE & BLK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      destruct ONB as [-> ->]. subst ms'.
      rewrite USP in ST2, RP2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateBackInit_ + 0xa4))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NHX : forall a, bv_unsigned sp + -32 <= a -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (ZS2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 ZS ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      assert (FR2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 FR0 ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      clear ZS FR0.
      destruct AEF2 as (AR2 & NC2 & EL2 & (rest2 & RL2 & EXT2)). unfold PAEF_BLOCK, PAEF_EXT in AR2, NC2, EL2, EXT2.
      unfold RERRNO in ERR2.
      clear AR NC EL EXT ERR.
      cbn [app] in *.
       
      zstep. br_t B10. clear B10.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
      apply evt_done. cbv beta.
      do 17 eexists. exists [], [].
      split; [reflexivity|].
      split; [exact FRM2|].
      split; [rewrite ED; reflexivity|].
      split.
      { rewrite ED. cbn [d_alloc_n sd_alloc_n]. rewrite m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia. lia. }
      split; [intros b []|]. split; [constructor|]. split; [exact LR2|]. split; [exact HEAP2|]. split; [exact SOE|].
      split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR2|]; split; [exact NC2|]; split; [exact EL2|]; exists rest2; split; [exact RL2| exact EXT2]|].
      split; [exact MI2|]. split; [exact ST2|]. split; [unfold RERRNO; exact ERR2|]. split; [exact AUX2|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| unfold ATOP in *; lia].
          constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; intros a Ha; left; exact Ha| constructor].
        - eapply rpres_weaken; [exact RP2| lia| intros b Hb; exact Hb| intros a Ha; right; exact Ha]. }
      split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      unfold ZiStmtDU.fresh_zstream_cells', ZiStmtDU.U_FA_ZALLOC_HOOK'', ZiStmtDU.U_FA_ZFREE_HOOK''.
      eapply rw_cells_recast; [exact ZS2| | reflexivity| reflexivity].
      cbn. repeat split; reflexivity.
    -  
      eapply (ZiBackEndU.implM_zliftD_then req_fa G0 (fun hk => zalloc hk 1 7176) (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false)
                (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) _ _).
      { cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold InfBack.inflateBackInit_m. rewrite (proj2 (Z.ltb_ge wb 8)) by lia. rewrite (proj2 (Z.ltb_ge 15 wb)) by lia.
        cbn [orb]. unfold sbind. cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold zalloc_hookUE in ZALLOC. eapply ZALLOC with (items := 1) (size := 7176) (lo := lo) (ab := ab) (errv := errv); [exact HPRE| lia| lia| unfold HOOK_HDR; lia| exact CBRK]. }
      cbv beta. intros d' s' ms' PO.
      exact (backinit__s168 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS PP PHI SPV PAB WP WB AL AH MU WM ST junk FR0 ZS USP HPRE BIT d' s' ms' PO).
  Qed.
End Init.

 
Theorem inflateBackInit_okUE {rc : runConstT} : inflateBackInit_stmtUE ZiBackRepU.brep_infU.
Proof. apply inflateBackInit_proofUE. apply HookUEProof.zalloc_hookUE_ok. exact RF_mallocE.rmalloc_spec_e. Qed.
