(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookPEProof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookPProof ZiBackStmtDP ZiBackRepP ZiBackEndP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Ltac trBk C MU WM :=
  lazymatch type of C with
  | rw_cells ?sg _ ?A0 ?cs =>
      lazymatch type of MU with
      | munch _ _ ?m' =>
          let H' := fresh "Htr" in
          assert (H' : rw_cells sg m' A0 cs)
            by (eapply rw_cells_transport; [exact C| exact MU| exact WM| cbn [disjoint_from];
                repeat match goal with |- context [Z.of_nat (cells_size ?c)] =>
                         change (Z.of_nat (cells_size c)) with 4096 end;
                simpl_sizes; lia]);
          clear C; rename H' into C
      end
  end.
Open Scope Z_scope.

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

  Definition inflateBackInit_stmtPE : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv w wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDP.ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsS m pv ZiStmtDP.fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
       
      0 < w < 2^64 -> 8 <= wb <= 15 ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, z1, rcv) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDP.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m'
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks ist) /\ 0 < is_wsize ist <= ZiBackStmtDP.WIN_P
                              /\ is_wnext ist = 0 /\ is_sane ist = 1    
                              /\ exists (S : Z) (j1 j2 : list byte),
                                   ZRepP.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE
                                   /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2)
                                   /\ brep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv ZiStmtDP.fresh_zstream_cells'
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiBackStmtDP.P_INFLATEBACKINIT_) fc None m (seg_rom psegsS)).
End StmtE.

Section Init.
  Context {rc : runConstT}.
  Hypothesis ZALLOC : zalloc_hookPE G0.

  

  Lemma init_back_postE :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (d' : DS)
      (s' : PState)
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
      (FRm : bvmap 5 word)
      (fcm : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A : Z)
      (FRM2 : frm0 fcm)
      (p : bptr)
      (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)))
      (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d))
      (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2)
      (SOE : ps_so s' = ps_so st)
      (rest2 : list byte)
      (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat)
      (m0 : mem)
      (m1 : mem)
      (MI2 : mem_inv psegsS m1)
      (AUX2 : rauxv_ok m2 ab)
      (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -48) hook_X m0' m2)
      (LR2' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)])
      (HDR : rw_cells psegsS m1 A [C8 (Z_to_bv 64 (1 * 7176))])
      (body : list byte)
      (BR1 : 0 < A)
      (BR2 : A mod 16 = 0)
      (BR5 : A + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A)
      (BR4 : A + (32 + 1 * 7176) <= ATOP)
      (BR3 : 0 <= 32 + 1 * 7176)
      (NHX : forall a : Z, bv_unsigned sp + -48 <= a -> ~ hook_X a)
      (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m1)
      (WM3 : wmono psegsS m2 m1)
      (ZS2 : rw_cells psegsS m1 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (A + 32)); C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (BODY : rw_cells psegsS m1 (A + 32) [CB 32 (firstn 32 body); C4 (Z_to_bv 64 32768); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 (shl32 1 wb)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); C8 (Z_to_bv 64 w); CB (4000 - 0) (firstn (4000 - 0) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (3064 - 0) (firstn (3064 - 0) (skipn (4000 - 0) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))))))); C4 (Z_to_bv 64 1); CB 12 (firstn 12 (skipn 4 (skipn 3064 (skipn 4000 (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))])
      (AR2 : rw_cells psegsS m1 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC2 : rw_cells psegsS m1 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))])
      (EL2 : rw_cells psegsS m1 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))])
      (EXT2 : rw_cells psegsS m1 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)])
      (ERR2 : rw_cells psegsS m1 (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv2])
      (ST2 : stk psegsS m1 lo (bv_unsigned sp)),
    exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some a5m) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (A + 32))) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32))))) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 32768)) (TNode TEmpty (Some t3m) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4m) (TNode TEmpty (Some t5m) TEmpty))))) FRm (ret_pc ra) fcm None m1 (seg_rom psegsS) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP s' (LB ++ NL ++ LBL) m' /\ ps_so s' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv2] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= Z_OK < 2147483648 /\ Z_OK = Z_OK /\ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) /\ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDP.WIN_P /\ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 /\ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE rest2 RL2 m0 m1 MI2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX MU3 WM3 ZS2 BODY AR2 NC2 EL2 EXT2 ERR2 ST2.
      set (ist := iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax
                    (is_of_oracle (iv_lay ivar_16) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None)
                    (arr_make 0 0)) 0) 0) 1).
      assert (ISELF : is_self_blk ist = Z.to_N (d_alloc_n d)) by reflexivity.
      assert (IWB : is_window_blk ist = None) by reflexivity.
       
       
      match type of BODY with rw_cells _ ?mm _ _ =>
        assert (BODY' : exists j0 j1 jp j3 j3' j4, rw_cells psegsS mm (A + 32) (ZiBackRepP.bstate_cells j0 j1 jp j3 j3' j4 w ist)) end.
      { match type of BODY with
          rw_cells _ _ _ [CB _ ?x0; _; CB _ ?x1; _; _; _; _; CB _ ?xp; _; CB _ ?x3; CB _ ?x3'; _; CB _ ?x4] =>
          exists x0, x1, xp, x3, x3', x4 end.
        pose proof BODY as [[BWF _] _].
        eapply rw_cells_recast; [exact BODY| | reflexivity| reflexivity].
        first [ exact BWF | (cbn in BWF |- *; tauto) ]. }    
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
          + eapply HookPProof.rpres_of_munch; [exact MU3| exact WM3|].
            intros a Ha HC HX. unfold ZiBackStmtDP.zbiX, ZiStmtDP.ziiX, ZiStmtDP.ZSTRM_SIZE' in HX. cbn [outside].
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
      { assert (EW : is_wsize ist = shl32 1 wb) by reflexivity. rewrite EW. unfold ZiBackStmtDP.WIN_P, SC_WIN. clear -WB.
        assert (C : wb = 8 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
        destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; split; vm_compute; first [reflexivity| intros H; discriminate H]. }
      split; [reflexivity|]. split; [reflexivity|].    
      exists (A + 32), (repeat (Z_to_bv 8 0) 56), (repeat (Z_to_bv 8 0) 24).
      assert (GR : ZRepP.grant_at (bmap ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d) ([(p, A, 32 + 1 * 7176)] ++ LBL)) (is_self_blk ist) (A + 32) ZiBackStmtDP.ISTATE_SIZE).
      { exists (p, A, 32 + 1 * 7176). rewrite ISELF. cbn [bmap app]. rewrite N.eqb_refl.
        split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold ZRepP.HOOK_HDR, ZiBackStmtDP.ISTATE_SIZE, SIZEOF_inflate_state. lia. }
      split; [exact GR|].
      split.
      { unfold ZiBackStmtDP.zstrm_back_cells, ZiStmtDP.P_FA_ZALLOC_HOOK'', ZiStmtDP.P_FA_ZFREE_HOOK''.
        eapply rw_cells_recast; [exact ZS2| | reflexivity| reflexivity]. cbn. repeat split; reflexivity. }
      split; [exact GR|]. split; [exact IWB|].
      destruct BODY' as (j0 & j1 & jp & j3 & j3' & j4 & BC). exists j0, j1, jp, j3, j3', j4.
      split; [exact BC| split; [reflexivity| split; reflexivity]].    
  Qed.
  

  Lemma init_back_tgranted3E :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (d' : DS)
      (s' : PState)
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
      (FRm : bvmap 5 word)
      (fcm : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A : Z)
      (FRM2 : frm0 fcm)
      (p : bptr)
      (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)))
      (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d))
      (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2)
      (SOE : ps_so s' = ps_so st)
      (AR2 : id (rw_cells psegsS m2 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)]))
      (NC2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))]))
      (EL2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))]))
      (rest2 : list byte)
      (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat)
      (EXT2 : id (rw_cells psegsS m2 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)]))
      (m0 : mem)
      (m1 : mem)
      (MI2 : mem_inv psegsS m1)
      (ST2 : stk psegsS m1 lo (bv_unsigned sp + -48))
      (ERR2 : id (rw_cells psegsS m2 (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv2]))
      (AUX2 : rauxv_ok m2 ab)
      (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -48) hook_X m0' m2)
      (LR2' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)])
      (HDR : rw_cells psegsS m1 A [C8 (Z_to_bv 64 (1 * 7176))])
      (body : list byte)
      (BR1 : 0 < A)
      (BR2 : A mod 16 = 0)
      (BR5 : A + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A)
      (BR4 : A + (32 + 1 * 7176) <= ATOP)
      (BR3 : 0 <= 32 + 1 * 7176)
      (NHX : forall a : Z, bv_unsigned sp + -48 <= a -> ~ hook_X a)
      (FR2 : rw_cells psegsS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m1)
      (WM3 : wmono psegsS m2 m1)
      (ZS2 : rw_cells psegsS m1 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (A + 32)); C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (BODY : rw_cells psegsS m1 (A + 32) [CB 32 (firstn 32 body); C4 (Z_to_bv 64 32768); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32)))); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); C8 (Z_to_bv 64 w); CB (4000 - 0) (firstn (4000 - 0) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (3064 - 0) (firstn (3064 - 0) (skipn (4000 - 0) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))))))); C4 (Z_to_bv 64 1); CB 12 (firstn 12 (skipn 4 (skipn 3064 (skipn 4000 (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))]),
    evt psegsS (fun ms' : machine_state => exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP s' (LB ++ NL ++ LBL) m' /\ ps_so s' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv2] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= Z_OK < 2147483648 /\ Z_OK = Z_OK /\ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) /\ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDP.WIN_P /\ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 /\ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some a5m) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty) (Some (Z_to_bv 64 (A + 32))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some (Z_to_bv 64 w)) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32))))) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some (Z_to_bv 64 wb)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 32768)) (TNode TEmpty (Some t3m) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (A + 8224))) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4m) (TNode TEmpty (Some t5m) TEmpty))))) FRm (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xe0))) fcm None m1 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 m0 m1 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX FR2 MU3 WM3 ZS2 BODY.
      unfold id in AR2, NC2, EL2, EXT2, ERR2.
      trBk AR2 MU3 WM3. trBk NC2 MU3 WM3. trBk EL2 MU3 WM3. trBk EXT2 MU3 WM3. trBk ERR2 MU3 WM3.
      rewrite (wsize_val wb WB) in BODY.
       
      zstep.    
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
      apply evt_done. cbv beta.
        exact (init_back_postE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE rest2 RL2 m0 m1 MI2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX MU3 WM3 ZS2 BODY AR2 NC2 EL2 EXT2 ERR2 ST2).
  Qed.
  

  Lemma init_back_tgranted2E :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (d' : DS)
      (s' : PState)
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
      (FRm : bvmap 5 word)
      (fcm : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A : Z)
      (FRM2 : frm0 fcm)
      (p : bptr)
      (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)))
      (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d))
      (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2)
      (SOE : ps_so s' = ps_so st)
      (AR2 : id (rw_cells psegsS m2 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)]))
      (NC2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))]))
      (EL2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))]))
      (rest2 : list byte)
      (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat)
      (EXT2 : id (rw_cells psegsS m2 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)]))
      (m0 : mem)
      (MI2 : mem_inv psegsS m0)
      (ST2 : stk psegsS m0 lo (bv_unsigned sp + -48))
      (ERR2 : id (rw_cells psegsS m2 (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv2]))
      (AUX2 : rauxv_ok m2 ab)
      (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -48) hook_X m0' m2)
      (LR2' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)])
      (HDR : rw_cells psegsS m0 A [C8 (Z_to_bv 64 (1 * 7176))])
      (body : list byte)
      (BR1 : 0 < A)
      (BR2 : A mod 16 = 0)
      (BR5 : A + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A)
      (BR4 : A + (32 + 1 * 7176) <= ATOP)
      (BR3 : 0 <= 32 + 1 * 7176)
      (NHX : forall a : Z, bv_unsigned sp + -48 <= a -> ~ hook_X a)
      (FR2 : rw_cells psegsS m0 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m0)
      (WM3 : wmono psegsS m2 m0)
      (ZS2 : rw_cells psegsS m0 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (A + 32)); C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (BODY : rw_cells psegsS m0 (A + 32) [CB 32 (firstn 32 body); C4 (Z_to_bv 64 32768); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32)))); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); C8 (Z_to_bv 64 w); CB (Z.to_nat 4000) (firstn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (Z.to_nat 3064) (firstn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))))))); CB 4 (firstn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))); CB 12 (firstn 12 (skipn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))]),
    evt psegsS (fun ms' : machine_state => exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP s' (LB ++ NL ++ LBL) m' /\ ps_so s' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv2] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= Z_OK < 2147483648 /\ Z_OK = Z_OK /\ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) /\ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDP.WIN_P /\ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 /\ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some a5m) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty) (Some (Z_to_bv 64 (A + 32))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some (Z_to_bv 64 w)) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32))))) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some (Z_to_bv 64 wb)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 32768)) (TNode TEmpty (Some t3m) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (A + 8224))) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4m) (TNode TEmpty (Some t5m) TEmpty))))) FRm (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xdc))) fcm None m0 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 m0 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX FR2 MU3 WM3 ZS2 BODY.
      change (Z.to_nat 4000) with (4000 - 0)%nat in BODY. change (Z.to_nat 3064) with (3064 - 0)%nat in BODY.
      

      match type of BODY with rw_cells ?sg ?mm ?AA ?cs =>
        pose proof (proj1 (Startup_kit.rw_cells_app sg mm AA (firstn 11 cs) (skipn 11 cs))
                      ltac:(rewrite firstn_skipn; exact BODY)) as (BD1 & BD2);
        pose proof (munch_refl [(A + 7192, A + 7196)] mm) as MUsn; pose proof (wmono_refl psegsS mm) as WMsn
      end.
      cbn [firstn skipn] in BD1, BD2. clear BODY.
      match type of BD1 with rw_cells _ _ _ ?c1 => assert (SB1 : Z.of_nat (cells_size c1) = 7160) by (vm_compute; reflexivity) end.
       
      rewrite SB1 in BD2. replace (A + 32 + 7160) with (A + 7192) in BD2 by lia.
      let T := type of BD1 in change (id T) in BD1.
      

      let T := type of HDR in change (id T) in HDR.
      let T := type of FR2 in change (id T) in FR2.
      let T := type of ZS2 in change (id T) in ZS2.
      zstep.
      unfold id in BD1, HDR, FR2, ZS2.
      match type of BD1 with rw_cells ?sg _ ?AA ?c1 => match type of MUsn with munch _ _ ?m' =>
        assert (BD1' : rw_cells sg m' AA c1)
          by (eapply rw_cells_transport; [exact BD1| exact MUsn| exact WMsn| cbn [disjoint_from]; rewrite SB1; lia]) end end.
      match type of HDR with rw_cells ?sg _ ?AA ?c => match type of MUsn with munch _ _ ?m' =>
        assert (SZh : Z.of_nat (cells_size c) = 8) by (vm_compute; reflexivity);
        assert (HDR' : rw_cells sg m' AA c)
          by (eapply rw_cells_transport; [exact HDR| exact MUsn| exact WMsn| cbn [disjoint_from]; rewrite SZh; lia]) end end.
      match type of FR2 with rw_cells ?sg _ ?AA ?c => match type of MUsn with munch _ _ ?m' =>
        assert (SZf : Z.of_nat (cells_size c) = 48) by (vm_compute; reflexivity);
        assert (FR2' : rw_cells sg m' AA c)
          by (eapply rw_cells_transport; [exact FR2| exact MUsn| exact WMsn| cbn [disjoint_from]; rewrite SZf; lia]) end end.
      match type of ZS2 with rw_cells ?sg _ ?AA ?c => match type of MUsn with munch _ _ ?m' =>
        assert (SZz : Z.of_nat (cells_size c) = 112) by (vm_compute; reflexivity);
        assert (ZS2' : rw_cells sg m' AA c)
          by (eapply rw_cells_transport; [exact ZS2| exact MUsn| exact WMsn| cbn [disjoint_from]; rewrite SZz; lia]) end end.
      clear BD1 HDR FR2 ZS2 SZh SZf SZz MUsn WMsn.
      rename BD1' into BD1. rename HDR' into HDR. rename FR2' into FR2. rename ZS2' into ZS2.
      replace (A + 7192) with (A + 32 + 7160) in BD2 by lia. rewrite <- SB1 in BD2.
      match type of BD1 with rw_cells ?sg ?mm ?AA ?c1 => match type of BD2 with rw_cells _ _ _ ?c2 =>
        pose proof (proj2 (Startup_kit.rw_cells_app sg mm AA c1 c2) (conj BD1 BD2)) as BODY end end.
      clear BD1 BD2 SB1. cbn [app] in BODY.
        exact (init_back_tgranted3E d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 m0 m1 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX FR2 MU3 WM3 ZS2 BODY).
  Qed.
  

  Lemma init_back_tgranted1cE :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (d' : DS)
      (s' : PState)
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
      (FRm : bvmap 5 word)
      (fcm : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A : Z)
      (FRM2 : frm0 fcm)
      (p : bptr)
      (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)))
      (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d))
      (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2)
      (SOE : ps_so s' = ps_so st)
      (AR2 : id (rw_cells psegsS m2 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)]))
      (NC2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))]))
      (EL2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))]))
      (rest2 : list byte)
      (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat)
      (EXT2 : id (rw_cells psegsS m2 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)]))
      (m0 : mem)
      (MI2 : mem_inv psegsS m0)
      (ST2 : stk psegsS m0 lo (bv_unsigned sp + -48))
      (ERR2 : id (rw_cells psegsS m2 (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv2]))
      (AUX2 : rauxv_ok m2 ab)
      (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -48) hook_X m0' m2)
      (LR2' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)])
      (HDR : rw_cells psegsS m0 A [C8 (Z_to_bv 64 (1 * 7176))])
      (body : list byte)
      (BR1 : 0 < A)
      (BR2 : A mod 16 = 0)
      (BR5 : A + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A)
      (BR4 : A + (32 + 1 * 7176) <= ATOP)
      (BR3 : 0 <= 32 + 1 * 7176)
      (NHX : forall a : Z, bv_unsigned sp + -48 <= a -> ~ hook_X a)
      (FR2 : rw_cells psegsS m0 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m0)
      (WM3 : wmono psegsS m2 m0)
      (ZS2 : rw_cells psegsS m0 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (A + 32)); C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (BODY : rw_cells psegsS m0 (A + 32) [CB 32 (firstn 32 body); CB 4 (firstn 4 (skipn 32 body)); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); CB 4 (firstn 4 (skipn 32 (skipn 4 (skipn 32 body)))); CB 4 (firstn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))); C4 (Z_to_bv 64 0); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); C8 (Z_to_bv 64 w); CB (Z.to_nat 4000) (firstn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (Z.to_nat 3064) (firstn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))))))); CB 4 (firstn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))); CB 12 (firstn 12 (skipn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))]),
    evt psegsS (fun ms' : machine_state => exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP s' (LB ++ NL ++ LBL) m' /\ ps_so s' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv2] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= Z_OK < 2147483648 /\ Z_OK = Z_OK /\ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) /\ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDP.WIN_P /\ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 /\ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6m) TEmpty) (Some a5m) TEmpty) (Some t2m) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty) (Some (Z_to_bv 64 (A + 32))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) (TNode (TNode (TNode TEmpty (Some a7m) TEmpty) (Some (Z_to_bv 64 w)) (TNode TEmpty (Some s9) TEmpty)) (Some t0m) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (bv_swrap 32 (1 ≪ (wb mod 32))))) (TNode TEmpty (Some t4m) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6m) TEmpty) (Some (Z_to_bv 64 wb)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 32768)) (TNode TEmpty (Some t3m) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (A + 8224))) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1m) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4m) (TNode TEmpty (Some t5m) TEmpty))))) FRm (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xcc))) fcm None m0 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 m0 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX FR2 MU3 WM3 ZS2 BODY.
      zstep. zstep. zstep. zstep.    
       
        exact (init_back_tgranted2E d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 m0 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX FR2 MU3 WM3 ZS2 BODY).
  Qed.
  

  Lemma init_back_tgranted1bE :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (d' : DS)
      (s' : PState)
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
      (FRm : bvmap 5 word)
      (fcm : bv 32)
      (m2 : mem)
      (errv2 : word)
      (A : Z)
      (FRM2 : frm0 fcm)
      (p : bptr)
      (ED : d' = sd_alloc_n (sd_blocks d ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)))
      (EB : Z.to_N (d_alloc_n d) = Z.to_N (d_alloc_n d))
      (HEAP2 : RHEAP s' (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) m2)
      (SOE : ps_so s' = ps_so st)
      (AR2 : id (rw_cells psegsS m2 AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)]))
      (NC2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d')); C4 (Z_to_bv 64 (d_alloc_n d'))]))
      (EL2 : id (rw_cells psegsS m2 (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d'))))]))
      (rest2 : list byte)
      (RL2 : length rest2 = (4096 - length (sched_ext (d_cfg d')))%nat)
      (EXT2 : id (rw_cells psegsS m2 AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d')) ++ rest2)]))
      (MI2 : mem_inv psegsS m2)
      (ST2 : stk psegsS m2 lo (bv_unsigned sp + -48))
      (ERR2 : id (rw_cells psegsS m2 (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv2]))
      (AUX2 : rauxv_ok m2 ab)
      (RP2 : rpres (LB ++ LBL) (bv_unsigned sp + -48) hook_X m0' m2)
      (LR2' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel [(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] [(p, A, 32 + 1 * 7176)])
      (HDR : rw_cells psegsS m2 A [C8 (Z_to_bv 64 (1 * 7176))])
      (body : list byte)
      (BODY : rw_cells psegsS m2 (A + 32) [CB 32 (firstn 32 body); CB 4 (firstn 4 (skipn 32 body)); CB 32 (firstn 32 (skipn 4 (skipn 32 body))); CB 4 (firstn 4 (skipn 32 (skipn 4 (skipn 32 body)))); CB 4 (firstn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))); CB 4 (firstn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))); CB 8 (firstn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))))); CB (Z.to_nat 4000) (firstn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))); CB (Z.to_nat 3064) (firstn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body))))))))))); CB 4 (firstn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))); CB 12 (firstn 12 (skipn 4 (skipn (Z.to_nat 3064) (skipn (Z.to_nat 4000) (skipn 8 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 4 (skipn 32 (skipn 4 (skipn 32 body)))))))))))))])
      (BR1 : 0 < A)
      (BR2 : A mod 16 = 0)
      (BR5 : A + (32 + 1 * 7176) <= 65536 \/ AddrPS.img_hi <= A)
      (BR4 : A + (32 + 1 * 7176) <= ATOP)
      (BR3 : 0 <= 32 + 1 * 7176)
      (NHX : forall a : Z, bv_unsigned sp + -48 <= a -> ~ hook_X a)
      (ZS2 : rw_cells psegsS m2 pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); CB 8 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (MU3 : munch [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2 m2)
      (WM3 : wmono psegsS m2 m2),
    evt psegsS (fun ms' : machine_state => exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP s' (LB ++ NL ++ LBL) m' /\ ps_so s' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv2] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= Z_OK < 2147483648 /\ Z_OK = Z_OK /\ Permutation (map fst nb) (inf_blks (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) /\ 0 < is_wsize (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) <= ZiBackStmtDP.WIN_P /\ is_wnext (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 0 /\ is_sane (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1) = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w (iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax (is_of_oracle (iv_lay ivar_ref) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1)) (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0m t1m t2m (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 (A + 32)) a1m a2m a3m a4m a5m a6m a7m (Z_to_bv 64 8192) (Z_to_bv 64 1) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3m t4m t5m t6m) FRm (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) fcm None m2 (seg_rom psegsS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BODY BR1 BR2 BR5 BR4 BR3 NHX ZS2 FR2 MU3 WM3.
      zstep. br_f B10. clear B10.
      zstep. zstep. zstep.    
      zstep. zstep. zstep. zstep. zstep.    
        exact (init_back_tgranted1cE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv2 A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 m0 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BR1 BR2 BR5 BR4 BR3 NHX FR2 MU3 WM3 ZS2 BODY).
  Qed.
  

  Lemma init_back_tgrantedE :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (AR : rw_cells psegsS m0' AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsS m0' (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsS m0' (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsS m0' AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegsS m0' (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ZS : rw_cells psegsS m0' pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); CB 8 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (FR0 : rw_cells psegsS m0' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false)
      (CBRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
    implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk : zhooks zghost => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st (fun (r : option inflate_state * zstrm * Z * DS) (st' : PState) (ms' : machine_state) => let '(os, _, rcv, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= ZiBackStmtDP.WIN_P /\ is_wnext ist = 0 /\ is_sane ist = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv ZiStmtDP.fresh_zstream_cells' end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 pv)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 w)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrPS.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 112)) TEmpty) (Some (Z_to_bv 64 wb)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 8192)) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-8))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) fc None m0' (seg_rom psegsS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ZS ST junk FR0 USP HPRE BIT CBRK.
      eapply (ZiBackEndP.implM_zliftD_then req_fa G0 (fun hk => zalloc hk 1 7176) (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false)
                (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) _ _).
      { cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold InfBack.inflateBackInit_m. rewrite (proj2 (Z.ltb_ge wb 8)) by lia. rewrite (proj2 (Z.ltb_ge 15 wb)) by lia.
        cbn [orb]. unfold sbind. cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold zalloc_hookPE in ZALLOC. eapply ZALLOC with (items := 1) (size := 7176) (lo := lo) (ab := ab) (errv := errv); [exact HPRE| lia| lia| unfold HOOK_HDR; lia| exact CBRK]. }
      cbv beta. intros d' s' ms' PO.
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
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) with (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NHX : forall a, bv_unsigned sp + -48 <= a -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (ZS2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 ZS ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      assert (FR2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 FR0 ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      clear ZS FR0.
      destruct AEF2 as (AR2 & NC2 & EL2 & (rest2 & RL2 & EXT2)). unfold PAEF_BLOCK, PAEF_EXT in AR2, NC2, EL2, EXT2.
      unfold RERRNO in ERR2.
      clear AR NC EL EXT ERR.
      

      

      apply (rw_cells_split_CB psegsS m2 (A + 32) [] _ _ _ [32; 4; 32; 4; 4; 4; 4; 4; 8; Z.to_nat 4000; Z.to_nat 3064; 4; 12]%nat) in BODY; [| reflexivity].
      cbn [mk_CB_cells app] in BODY.
      pose proof (munch_refl [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2) as MU3.
      pose proof (wmono_refl psegsS m2) as WM3.
      

      let T := type of AR2 in change (id T) in AR2. let T := type of NC2 in change (id T) in NC2.
      let T := type of EL2 in change (id T) in EL2. let T := type of EXT2 in change (id T) in EXT2.
      let T := type of ERR2 in change (id T) in ERR2.
        exact (init_back_tgranted1bE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' rest RL AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ST junk USP HPRE BIT d' s' t0m t1m t2m a1m a2m a3m a4m a5m a6m a7m t3m t4m t5m t6m FRm fcm m2 errv A FRM2 p ED EB HEAP2 SOE AR2 NC2 EL2 rest2 RL2 EXT2 MI2 ST2 ERR2 AUX2 RP2 LR2' HDR body BODY BR1 BR2 BR5 BR4 BR3 NHX ZS2 FR2 MU3 WM3).
  Qed.
  

  Lemma init_back_deniedE :
    forall (d : DS)
      (st : PState)
      (LB : list block)
      (LBL : list block)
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
      (w : Z)
      (wb : Z)
      (errv : word)
      (HP : RHEAP st (LB ++ LBL) m)
      (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL)
      (m0' : mem)
      (AR : rw_cells psegsS m0' AddrPS.d_aef_armed [C1 (Z_to_bv 8 1)])
      (NC : rw_cells psegsS m0' (AddrPS.d_aef_armed + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))])
      (EL : rw_cells psegsS m0' (AddrPS.d_aef_armed + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))])
      (rest : list byte)
      (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat)
      (EXT : rw_cells psegsS m0' AddrPS.d_aef_ext [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])
      (ERR : rw_cells psegsS m0' (addr! (AddrPS.d_builtin_tls + 0x24)) [C4 errv])
      (AUX : rauxv_ok m ab)
      (MI : mem_inv psegsS m0')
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
      (P8 : pv mod 8 = 0)
      (PP : 0 < pv)
      (PHI : pv + 112 <= 2 ^ 64)
      (SPV : bv_unsigned sp <= pv)
      (PAB : pv + 112 <= ab)
      (WP : 0 < w < 2 ^ 64)
      (WB : 8 <= wb <= 15)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp); (pv, pv + 112)] m m0')
      (WM : wmono psegsS m m0')
      (ZS : rw_cells psegsS m0' pv [CB 48 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 0); CB 8 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]; C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]])
      (ST : stk psegsS m0' lo (bv_unsigned sp + -48))
      (junk : list byte)
      (FR0 : rw_cells psegsS m0' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48)
      (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab)
      (BIT : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true)
      (CBRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
    implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk : zhooks zghost => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st (fun (r : option inflate_state * zstrm * Z * DS) (st' : PState) (ms' : machine_state) => let '(os, _, rcv, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZiBackStmtDP.zbiX pv) m m' /\ - (2147483648) <= rcv < 2147483648 /\ match os with | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= ZiBackStmtDP.WIN_P /\ is_wnext ist = 0 /\ is_sane ist = 1 /\ exists (S : Z) (j1 j2 : list byte), ZRepP.grant_at (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1 S j2) /\ ZiBackRepP.brep_infP m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv ZiStmtDP.fresh_zstream_cells' end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some (Z_to_bv 64 pv)) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 1)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 w)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 AddrPS.f_fa_zalloc_hook)) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 112)) TEmpty) (Some (Z_to_bv 64 wb)) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 pv)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 8192)) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 (-8))) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) fc None m0' (seg_rom psegsS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ZS ST junk FR0 USP HPRE BIT CBRK.
      eapply (ZiBackEndP.implM_zliftD_then req_fa G0 (fun hk => zalloc hk 1 7176) (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false)
                None (None, zs_set_msg MSG_NULL zstrm0, Z_MEM_ERROR)).
      { cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold InfBack.inflateBackInit_m. rewrite (proj2 (Z.ltb_ge wb 8)) by lia. rewrite (proj2 (Z.ltb_ge 15 wb)) by lia.
        cbn [orb]. unfold sbind. cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold zalloc_hookPE in ZALLOC. eapply ZALLOC with (items := 1) (size := 7176) (lo := lo) (ab := ab) (errv := errv); [exact HPRE| lia| lia| unfold HOOK_HDR; lia| exact CBRK]. }
      cbv beta. intros d' s' ms' PO.
      destruct PO as (t0m & t1m & t2m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & FRm & fcm & m2 & nb & NL
                      & EMS & CB2 & FRM2 & ED & ONB & LR2 & HEAP2 & SOE & BLK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      destruct ONB as [-> ->]. subst ms'.
      rewrite USP in ST2, RP2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8)))) with (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NHX : forall a, bv_unsigned sp + -48 <= a -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (ZS2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 ZS ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      assert (FR2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 FR0 ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      clear ZS FR0.
      destruct AEF2 as (AR2 & NC2 & EL2 & (rest2 & RL2 & EXT2)). unfold PAEF_BLOCK, PAEF_EXT in AR2, NC2, EL2, EXT2.
      unfold RERRNO in ERR2.
      clear AR NC EL EXT ERR.
      cbn [app] in *.
       
      zstep. br_t B10. clear B10.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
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
      unfold ZiStmtDP.fresh_zstream_cells', ZiStmtDP.P_FA_ZALLOC_HOOK'', ZiStmtDP.P_FA_ZFREE_HOOK''.
      eapply rw_cells_recast; [exact ZS2| | reflexivity| reflexivity].
      cbn. repeat split; reflexivity.
  Qed.
  Theorem inflateBackInit_proofE : inflateBackInit_stmtPE ZiBackRepP.brep_infP.
  Proof.
    unfold inflateBackInit_stmtPE. intros until errv.
    intros HP CBRK LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS P8 PP PHI SPV PAB WP WB.
    unfold ZiStmtDP.ZSTRM_SIZE' in *. unfold ZiStmtDP.ZI_STACK_P, ZiStmtDP.ZI_TICKS in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold RERRNO in ERR.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)). unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    unfold ZiStmtDP.fresh_zstream_cells', ZiStmtDP.P_FA_ZALLOC_HOOK'', ZiStmtDP.P_FA_ZFREE_HOOK'' in ZS.
     
    apply (rw_cells_split_CB psegsS m pv [] 64 _ _ [48; 8; 8]%nat) in ZS; [| reflexivity]. cbn [mk_CB_cells app firstn skipn repeat] in ZS.
    apply HookPProof.implM_prefix'.
    unfold ZiBackStmtDP.P_INFLATEBACKINIT_, ZiStmtDP.P_ZLIB_VERSION_STR'.
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (pv, pv + 112)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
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
    

    zstep.    
    zstep.    
    zstep. br_t B8. clear B8.    
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.    
    zstep. zstep. zstep. zstep. br_t B9. clear B9.    
    zstep. zstep. zstep. zstep. zstep. zstep.    
    zstep.    
    apply evt_done.
    name_mem m0'.
     
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (rewrite unsigned_lit by lia; lia).
    assert (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrPS.f_inflateBackInit_ + 0xa8))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab).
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
      split; [unfold HOOK_STACK_P; lia|].
      split; [lia|]. split; [exact AB|]. split; [lia|]. split; [exact TP|].
      split; [rewrite unsigned_lit by lia; reflexivity|].
      split; [exact FRM|]. split; [exact SCH|]. split; [exact AN0|]. split; [exact AN1|]. split; [exact CFG| exact IDS]. }
    destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    -  
        exact (init_back_deniedE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ZS ST junk FR0 USP HPRE BIT CBRK).
    -  
        exact (init_back_tgrantedE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv w wb errv HP LBL0 m0' AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS P8 PP PHI SPV PAB WP WB AL AH MU WM ZS ST junk FR0 USP HPRE BIT CBRK).
  Qed.
End Init.

 
Theorem inflateBackInit_okE {rc : runConstT} : inflateBackInit_stmtPE ZiBackRepP.brep_infP.
Proof. apply inflateBackInit_proofE. apply HookPEProof.zalloc_hookPE_closed. Qed.
