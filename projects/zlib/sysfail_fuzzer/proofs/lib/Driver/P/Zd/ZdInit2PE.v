(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitHookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitHookPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookRawPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitRaw2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdInitRawU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdEndWalk1P ZdInitEndP ZdInitFailP ZdInitOkP ZdInitRsP ZdInitRstP ZdInitRepP ZdInitBadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeqInitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdReset2P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdReset2RawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdInitCellP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiPostU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1U.    
Import ListNotations.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Ltac hl := unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia.





Lemma di_CB_unjoin : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegsS m a [CB n1 l1; CB n2 l2] ->
  rw_cells psegsS m a [CB n1 l1] /\ rw_cells psegsS m (a + Z.of_nat n1) [CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF & B) & W).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF, B, W.
  rewrite app_nil_r in B. rewrite Nat.add_0_r in W. destruct WF as (L1 & L2 & _).
  apply (proj1 (bytes_at_app psegsS m a _ _)) in B. rewrite L1 in B. destruct B as (B1 & B2).
  pose proof W as (A0 & A1 & WA).
  split; (split; [split|]).
  - cbn [cells_wf cell_wf]. split; [exact L1 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B1.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi. apply WA. lia.
  - cbn [cells_wf cell_wf]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|]. intros i Hi.
    replace (a + Z.of_nat n1 + i) with (a + (Z.of_nat n1 + i)) by lia. apply WA. lia.
Qed.

 
Lemma di_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegsS m a [CB n1 l1] -> rw_cells psegsS m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegsS m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegsS m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma di_s1_size : forall b pv wr wb9 ml, Z.of_nat (cells_size (ZdInitRawP.di_s1 b pv wr wb9 ml)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s2_size : forall b pv wr wb9 ml W, Z.of_nat (cells_size (ZdInitRawP.di_s2 b pv wr wb9 ml W)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s3_size : forall b pv wr wb9 ml W P, Z.of_nat (cells_size (ZdInitRawP.di_s3 b pv wr wb9 ml W P)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma di_s4_size : forall b pv wr wb9 ml W P H, Z.of_nat (cells_size (ZdInitRawP.di_s4 b pv wr wb9 ml W P H)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.





Module NbP.
  Import ZdStmtDP.
  Section NbS.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

  Definition deflateInit2_stmtP_nb : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsS m -> ArmStmtS.prelro_cells0 m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsS m pv fresh_zstream_cells -> pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE ->
      

      ((exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE <= ab)) ->
       
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)    
                              
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                           
                          /\ exists ma, zmsgP (zs_msg (zr_strm zr)) = Some ma
                                        /\ rw_cells psegsS m' (pv + AddrPS.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                 (Z_to_bv 64 P_ZLIB_VERSION_STR) (Z_to_bv 64 ZSTRM_SIZE) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_DEFLATEINIT2_) fc None m (seg_rom psegsS)).
  End NbS.
End NbP.

Local Strategy expand [dd_tick].
Section Main.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc).
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAGE : HookRawPE.zalloc_hook_grantedE.
  Hypothesis ZFR : zfree_hook_raw.

   
   
  Lemma init2_after_b :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab pv level wb ml st0 : Z),
      forall (errv : word),
      forall (LBL0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (URO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 5 < 2 ^ 31),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (PV8 : pv mod 8 = 0),
      forall (PV0 : 0 < pv),
      forall (PVBC : id ((exists b : block, In b LB /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) \/ bv_unsigned sp <= pv /\ pv + 112 <= ab)),
      forall (SR : - 2 ^ 31 <= st0 < 2 ^ 31),
      let Q : () * DS -> PState -> machine_state -> Prop := fun (pr : () * DS) (s' : PState) (ms' : machine_state) => implM psegsS ((modify (fun d0 : DS => sd_alloc_n d0 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then ZdInitModelP.tk1 (d_alloc_n d) else ZdInitModelP.tk5 (d_alloc_n d)));;; ret (ZdInitModelP.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (Deflate.cs_init {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |}) (d_alloc_n d) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0)) pr.2) s' (fun (r : option deflate_state * ZRet * DS) (st' : PState) (ms'0 : machine_state) => let '(os, zr, d') := r in exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS) /\ frm0 fc' /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 5 /\ (forall b : N, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m' /\ - 2 ^ 31 <= zr_rc zr < 2 ^ 31 /\ match os with | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds) /\ (forall HA : Z -> option Z, ZdRepP.srep_def m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds) /\ ds_gzhead ds = 0 | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ exists ma : Z, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)] end) ms' in
      forall (PVA : id (pv + 112 <= ATOP \/ bv_unsigned sp <= pv)),
      forall (PVI : pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv),
      forall (PVAB : pv + 112 <= ab),
      forall (MLR : 1 <= ml <= 9),
      forall (STR : 0 <= st0 <= 4),
      forall (DLR : 0 <= Deflate.di_level level <= 9),
      forall (DWR : 8 <= Deflate.di_wb wb <= 15),
      forall (WB9 : 9 <= Deflate.di_wb9 wb <= 15),
      forall (m1 : mem),
      forall (t1' a3' a7' : word),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80),
      forall (B0 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (q0 : bptr),
      forall (st2 : PState),
      forall (t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a : word),
      forall (FRa : bvmap 5 word),
      forall (fca : bv 32),
      forall (m2 : mem),
      forall (A0 : Z),
      forall (b0 b1 b2 b3 b4 b5 b6 b7 : byte),
      forall (bodyT : list byte),
      forall (S : Z),
      forall (ES : S = A0 + 32),
      forall (RA1 : 0 < A0),
      forall (RA2 : A0 mod 16 = 0),
      forall (RA4 : A0 + (32 + 1 * 5968) <= ATOP),
      forall (RA5 : id (A0 + (32 + 1 * 5968) <= AddrPS.img_lo \/ AddrPS.img_hi <= A0)),
      forall (PVS0 : id (pv + 112 <= S \/ S + 5968 <= pv)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (mz : mem),
      forall (body0 : list byte),
      forall (LEN0 : length body0 = 5968%nat),
      forall (HZ56 : init_u64 (ZdInitCellP.bor body0) 56 0 = 0),
      forall (SS0 : init_u32 (ZdInitCellP.bor body0) 172 0 = 0),
      forall (m3 : mem),
      forall (a4z' a5z' : word),
      let n : Z := d_alloc_n d in
      let BIT : Z -> bool := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) in
      let WS : Z := Z.shiftl 1 (Deflate.di_wb9 wb) in
      let HS : Z := Z.shiftl 1 (ml + 7) in
      let LBS : Z := Z.shiftl 1 (ml + 6) in
      let d1 : DS := ZdInitHookP.d_grant d n q0 (req_fa 1 5968) in
      let TL : list zev := if ZdInitModelP.anyd BIT n then ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)) ++ ZdEndWalkU.oZF (ZdInitModelP.ob (BIT (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)] else [] in
      forall (WS0 : 0 < WS),
      forall (HS0 : 0 < HS),
      forall (LBS0 : 0 < LBS),
      forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ob (req_fa LBS 4) ++ ZdInitLibP.oblkI oh (req_fa HS 2) ++ ZdInitLibP.oblkI op (req_fa WS 2)
                    ++ ZdInitLibP.oblkI ow (req_fa WS 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawP.zs_st S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibP.oval ow)
                                (ZdInitLibP.oval op) (ZdInitLibP.oval oh)) ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibP.obody m5 ob (Z.to_nat (LBS * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free TL
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))
                           (ZdInitModelP.tk2 n) op (req_fa WS 2)) (ZdInitModelP.tk3 n) oh (req_fa HS 2))
                           (ZdInitModelP.tk4 n) ob (req_fa LBS 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegsS)).
  Proof using CK ZAD ZAGE ZFR.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab
      pv level wb ml st0 errv LBL0 URO ATL LOSP SPAB AB SP16 TP RAE SCH
      AN0 AN1 IDS PV8 PV0 PVBC SR Q PVA PVI PVAB MLR STR DLR DWR WB9
      m1 t1' a3' a7' USP B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a
      a6a a7a t3a t4a t5a t6a FRa fca m2 A0 b0 b1 b2 b3 b4
      b5 b6 b7 bodyT S ES RA1 RA2 RA4 RA5 PVS0 t0z t1z t2z a1z a2z
      a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0 LEN0 HZ56 SS0 m3 a4z'
      a5z' n BIT WS HS LBS d1 TL WS0 HS0 LBS0.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.    
        intros ow op oh ob st5 m5 FR5 fc5 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH BB FRM5 HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 FRa5 ZS5 DS5 OBW5 OBP5 OBH5 OBB5 RP5.
         
        assert (B0n : BIT n = false) by exact B0.
        assert (TK1 : ZdInitModelP.tk1 n = n + 1) by (unfold ZdInitModelP.tk1; apply m32_small; lia).
        assert (TK2 : ZdInitModelP.tk2 n = n + 2) by (unfold ZdInitModelP.tk2; rewrite TK1, m32_small by lia; try lia).
        assert (TK3 : ZdInitModelP.tk3 n = n + 3) by (unfold ZdInitModelP.tk3; rewrite TK2, m32_small by lia; try lia).
        assert (TK4 : ZdInitModelP.tk4 n = n + 4) by (unfold ZdInitModelP.tk4; rewrite TK3, m32_small by lia; try lia).
        assert (TK5 : ZdInitModelP.tk5 n = n + 5) by (unfold ZdInitModelP.tk5; rewrite TK4, m32_small by lia; try lia).
        set (NB := ZdInitFailP.nb5 ow op oh ob n q0 (req_fa WS 2) (req_fa HS 2) (req_fa LBS 4) (req_fa 1 5968)).
        set (NL := ZdInitFailP.nl5 ow op oh ob q0 A0 (req_fa WS 2) (req_fa HS 2) (req_fa LBS 4) (req_fa 1 5968)).
        assert (ED5 : ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))
                        (ZdInitModelP.tk2 n) op (req_fa WS 2)) (ZdInitModelP.tk3 n) oh (req_fa HS 2))
                        (ZdInitModelP.tk4 n) ob (req_fa LBS 4) = sd_blocks d (NB ++ d_blocks d)).
        { unfold d1, ZdInitHookP.d_grant. rewrite !ZdInitFailP.dgo_sd, TK1, TK2, TK3, TK4.
          unfold NB, ZdInitFailP.nb5. rewrite <- !app_assoc. reflexivity. }
        rewrite ED5.
        assert (HP5' : RHEAP st5 (NL ++ LB ++ LBL) m5) by (unfold NL, ZdInitFailP.nl5; rewrite <- !app_assoc; exact HP5).
        assert (INS : In (q0, A0, req_fa 1 5968) (NL ++ LB ++ LBL))
          by (apply in_or_app; left; unfold NL; apply ZdInitFailP.nl5_in_s).
         
        assert (COW : (ZdInitLibP.isnone ow = true /\ ZdInitLibP.oval ow = 0)
                     \/ (ZdInitLibP.isnone ow = false /\ HOOK_HDR < ZdInitLibP.oval ow
                         /\ ZdInitLibP.oval ow - HOOK_HDR + req_fa WS 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_w; exact E. }
        assert (COP : (ZdInitLibP.isnone op = true /\ ZdInitLibP.oval op = 0)
                     \/ (ZdInitLibP.isnone op = false /\ HOOK_HDR < ZdInitLibP.oval op
                         /\ ZdInitLibP.oval op - HOOK_HDR + req_fa WS 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_p; exact E. }
        assert (COH : (ZdInitLibP.isnone oh = true /\ ZdInitLibP.oval oh = 0)
                     \/ (ZdInitLibP.isnone oh = false /\ HOOK_HDR < ZdInitLibP.oval oh
                         /\ ZdInitLibP.oval oh - HOOK_HDR + req_fa HS 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_h; exact E. }
        assert (COB : (ZdInitLibP.isnone ob = true /\ ZdInitLibP.oval ob = 0)
                     \/ (ZdInitLibP.isnone ob = false /\ HOOK_HDR < ZdInitLibP.oval ob
                         /\ ZdInitLibP.oval ob - HOOK_HDR + req_fa LBS 4 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5'|]. intros q A b E. apply in_or_app; left. unfold NL.
          eapply ZdInitFailP.nl5_in_b; exact E. }
        assert (OVB : 0 <= ZdInitLibP.oval ow < 2^47 /\ 0 <= ZdInitLibP.oval op < 2^47 /\ 0 <= ZdInitLibP.oval oh < 2^47
                      /\ 0 <= ZdInitLibP.oval ob < 2^47).
        {  
          clear - COW COP COH COB AH WS0 HS0 LBS0. unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
          refine (conj _ (conj _ (conj _ _)));
            [destruct COW as [(_ & W0)|(_ & W1 & W2)]| destruct COP as [(_ & P0)|(_ & P1 & P2)]
            | destruct COH as [(_ & H0)|(_ & H1 & H2)]| destruct COB as [(_ & B0')|(_ & B1 & B2)]]; lia. }
         
        assert (ZNW : ZdInitLibP.oval ow = 0 -> ZdInitLibP.isnone ow = true)
          by (destruct COW as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold HOOK_HDR, ZRepP.HOOK_HDR in X; lia]).
        assert (ZNP : ZdInitLibP.oval op = 0 -> ZdInitLibP.isnone op = true)
          by (destruct COP as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold HOOK_HDR, ZRepP.HOOK_HDR in X; lia]).
        assert (ZNH : ZdInitLibP.oval oh = 0 -> ZdInitLibP.isnone oh = true)
          by (destruct COH as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold HOOK_HDR, ZRepP.HOOK_HDR in X; lia]).
        assert (ZNB : ZdInitLibP.oval ob = 0 -> ZdInitLibP.isnone ob = true)
          by (destruct COB as [(E & _)|(_ & X & _)]; intros Z; [exact E| unfold HOOK_HDR, ZRepP.HOOK_HDR in X; lia]).
        assert (NZW : ZdInitLibP.oval ow <> 0 -> ZdInitLibP.isnone ow = false)
          by (destruct COW as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZP : ZdInitLibP.oval op <> 0 -> ZdInitLibP.isnone op = false)
          by (destruct COP as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZH : ZdInitLibP.oval oh <> 0 -> ZdInitLibP.isnone oh = false)
          by (destruct COH as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        assert (NZB : ZdInitLibP.oval ob <> 0 -> ZdInitLibP.isnone ob = false)
          by (destruct COB as [(_ & E)|(E & _)]; intros Z; [contradiction| exact E]).
        clear COW COP COH COB.
         
        assert (ZE5 : ro_cells psegsS m5 AddrPS.a_deflateInit2__1 [C8 (Z_to_bv 64 AddrPS.d_z_errmsg)]).
        { eapply ZdInitLibP.rpres_ro_cells; [exact RP5| | |].
          - apply ZdInitLibP.ro_C8_pristine'; [exact URO| vm_compute; reflexivity| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_LO; lia
                                             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_HI; lia].
          - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - cbn. unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE. intros a Ha [X|X]; [try unfold id in PVI; lia| unfold ZdStmtDP.hook_XP, PAEF_BLOCK in X; lia]. }
        assert (ZM5 : ro_cells psegsS m5 (addr! (AddrPS.d_z_errmsg + 48)) [C8 (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory)]).
        { eapply ZdInitLibP.rpres_ro_cells; [exact RP5| | |].
          - apply ZdInitLibP.ro_C8_pristine'; [exact URO| vm_compute; reflexivity| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_LO; lia
                                             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.PRELRO_HI; lia].
          - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. cbn. lia.
          - cbn. unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE. intros a Ha [X|X]; [try unfold id in PVI; lia| unfold ZdStmtDP.hook_XP, PAEF_BLOCK in X; lia]. }
         
        apply implM_prefix'.
        eapply (ZdInitRaw2P.init2_seg5 _ m5 FR5 fc5) with (sp := sp) (lo := lo) (pv := pv) (S := S)
          (W := ZdInitLibP.oval ow) (P := ZdInitLibP.oval op) (H := ZdInitLibP.oval oh) (B := ZdInitLibP.oval ob);
          [exact MI5| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST5| lia| exact FRa5
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
          | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
          | clear - ES RA4 ATL; lia| exact ZS5| exact DS5
          | exact MLR| exact WB9| lia| lia| lia| lia| lia| exact PVI| unfold id in RA5; lia| exact ZE5| exact ZM5| | ].
        -  
          intros mF MIF STF FRF ZSF DSF MUF WMF NUL a2x a3x.
          apply evt_done.
          assert (ANY : (ZdInitLibP.isnone ow || ZdInitLibP.isnone op || ZdInitLibP.isnone oh || ZdInitLibP.isnone ob)%bool = true).
          { destruct NUL as [E|[E|[E|E]]]; [rewrite (ZNW E)| rewrite (ZNP E)| rewrite (ZNH E)| rewrite (ZNB E)];
              rewrite ?orb_true_r; reflexivity. }
          clear NUL.
           
          destruct (ZdInitFailP.dsF_fields G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as (DSTAT & DSELF & DWIN & DPRV & DHD & DPB).
          rewrite BW, TK1 in DWIN. rewrite BP, TK2 in DPRV. rewrite BH, TK3 in DHD. rewrite BB, TK4 in DPB.
          pose proof (ZdInitFailP.dsF_check G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as DCHK.
          pose proof (ZdInitFailP.de_frees_dsF G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml)
            as EF.
          rewrite BW, BP, BH, BB, TK1, TK2, TK3, TK4 in EF.
          set (DF := ZdInitFailP.dsF G0 BIT (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) in *.
          assert (EF' : ZdEndWalk1U.de_frees DF = map fst NB) by (rewrite EF; unfold NB; rewrite ZdInitFailP.nb5_keys; reflexivity).
          unfold TL, ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY.
          match goal with |- implM _ (replayD _ _ ?LOG _) _ _ _ => replace LOG with (map ZF (ZdEndWalk1U.de_frees DF)) end.
          2: { rewrite EF'. unfold NB. rewrite ZdInitFailP.nb5_keys, !map_app, !ZdEndWalk1U.map_ZF_oblk, TK1, TK2, TK3, TK4.
               reflexivity. }
           
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) m5 mF _ errv ab _ HP5' AEF5 ERR5 AUX5 MUF WMF)
            as (AEFF & ERRF & AUXF & HPF).
          { constructor; [|constructor; [|constructor]].
            - right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa. split; [exact INS| lia].
            - destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
                split; [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]| left; cbn [fst snd]; lia]. }
          assert (RPF : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m5 mF).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) m5 mF (bv_unsigned sp) lo);
              [exact HP5'| exact MUF| exact WMF| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                          split; [unfold NL; apply ZdInitFailP.nl5_in_s| lia]|].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
          destruct (ZdInitLibP.zs_fail_parts mF pv S ZSF) as (MSGF & ZS4F).
          pose proof (ZdInitLibP.di_s5_size body0 pv 666 (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibP.oval ow)
                        (ZdInitLibP.oval op) (ZdInitLibP.oval oh) (ZdInitLibP.oval ob)) as SZ5.
          assert (SN : 0 <= S) by lia.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 0 pv DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C00.
          rewrite Z.add_0_r in C00.
          pose proof (ZdInitLibP.sub_C4 mF S 5968 _ 8 666 DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C08.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 16 (ZdInitLibP.oval ob) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C16.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 96 (ZdInitLibP.oval ow) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C96.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 112 (ZdInitLibP.oval op) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C112.
          pose proof (ZdInitLibP.sub_C8 mF S 5968 _ 120 (ZdInitLibP.oval oh) DSF SZ5 eq_refl SN ltac:(lia) ltac:(lia)) as C120.
           
          eapply (ZdInitEndP.dend_replay ZFR) with (LB := LB) (LBL := NL ++ LBL) (lo := lo) (ab := ab) (errv := errv)
            (ds := DF) (pv := pv) (S := S) (opq := 0) (PB := ZdInitLibP.oval ob) (HD := ZdInitLibP.oval oh)
            (PR := ZdInitLibP.oval op) (WN := ZdInitLibP.oval ow).
          + eapply RHEAP_perm; [exact HPF| apply Permutation_app_swap_app].
          + rewrite d_blocks_sd. apply lbl_rel_app; [unfold NB, NL; apply ZdInitFailP.nb5_rel| exact LBL0].
          + rewrite d_blocks_sd. unfold NB. apply ZdInitFailP.nb5_nodup_app; [exact AN0| exact IDS].
          + exact ERRF.
          + exact AUXF.
          + exact MIF.
          + rewrite USP. replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia. exact STF.
          + exact ATL.
          + rewrite USP. unfold ZdEndWalk1P.DE_STACK_P. lia.
          + rewrite USP. lia.
          + exact AB.
          + exact TP.
          + exact ZS4F.
          + exact PV0.
          + lia.
          + exact PV8.
          + rewrite USP. destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; split; [exact Hb| lia]| left; lia].
          + exact PVAB.
          + clear - PVA ATL LOSP USP. unfold id in PVA. try rewrite USP. lia.
          + exact C00.
          + rewrite DSTAT. exact C08.
          + exact C16.
          + exact C96.
          + exact C112.
          + exact C120.
          + lia.
          + lia.
          + rewrite ES. Z.div_mod_to_equations. lia.
          + exact DCHK.
          + rewrite DSTAT. unfold FINISH_STATE. lia.
          + exists (q0, A0, req_fa 1 5968). rewrite d_blocks_sd, DSELF.
            split; [unfold NB, NL; apply ZdInitFailP.nb5_self; exact AN0|].
            cbn [blk_addr blk_size fst snd]. unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa. split; lia.
          + rewrite d_blocks_sd, DPB. unfold NB, NL. apply ZdInitFailP.nb5_dptr_b; try exact AN0.
          + rewrite d_blocks_sd, DHD. unfold NB, NL. apply ZdInitFailP.nb5_dptr_h; try exact AN0.
          + rewrite d_blocks_sd, DPRV. unfold NB, NL. apply ZdInitFailP.nb5_dptr_p; try exact AN0.
          + rewrite d_blocks_sd, DWIN. unfold NB, NL. apply ZdInitFailP.nb5_dptr_w; try exact AN0.
          + rewrite EF'. unfold NB. apply ZdInitFailP.nb5_nodup; try exact AN0.
          +  
            intros stk mk t0k t1k t2k a1k a2k a3k a4k a5k a6k a7k t3k t4k t5k t6k HPk SOk MIk STk ERRk AUXk ZSk RPk.
            rewrite d_blocks_sd, EF' in HPk, RPk |- *.
            destruct (ZdInitFailP.front_rems NB NL (d_blocks d) LBL ltac:(unfold NB, NL; apply ZdInitFailP.nb5_rel))
              as (EBR & ELR).
            rewrite ELR in HPk, RPk. rewrite EBR. rewrite USP in STk, RPk.
            replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x304))))
              with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x304))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
            assert (FRk : rw_cells psegsS mk (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
            { eapply rpres_rw_cells; [exact RPk| exact FRF| left; lia|].
              unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. unfold id in PVA. lia. }
            eapply evt_cut.
            { eapply (ZdInitRaw2P.init2_seg6 mk FR5 fc5) with (sp := sp) (lo := lo);
                [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact STk| lia| exact FRk]. }
            intros ms6 (E6 & ST6). subst ms6. apply evt_done.
            unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
            apply implM_modify_ret'. apply evt_done.
            unfold ZdInitModelP.di_res. rewrite B0n. cbv beta iota zeta.
            unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY. cbv beta iota zeta.
             
            destruct AEFF as (ARF & NCF & ELF & (restF & RL1 & EXTF)). unfold dd_tick in *.
            unfold PAEF_BLOCK, PAEF_EXT in ARF, NCF, ELF, EXTF.
            assert (AR6 : rw_cells psegsS mk (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
              by (eapply rpres_rw_cells; [exact RPk| exact ARF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; lia]).
            match type of NCF with rw_cells _ _ ?X ?cs => assert (NC6 : rw_cells psegsS mk X cs)
              by (eapply rpres_rw_cells; [exact RPk| exact NCF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; lia]) end.
            match type of ELF with rw_cells _ _ ?X ?cs => assert (EL6 : rw_cells psegsS mk X cs)
              by (eapply rpres_rw_cells; [exact RPk| exact ELF| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                  | cbn; intros a Ha HX; lia]) end.
            match type of EXTF with rw_cells _ _ ?X ?cs => assert (EXT6 : rw_cells psegsS mk X cs)
              by (eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RPk| exact EXTF
                  | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros a Ha HX; cbv beta in HX; lia]) end.
            clear ARF NCF ELF EXTF.
            do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
            split; [reflexivity|]. split; [exact FRM5|].
            split; [rewrite ?sd_blocks_sd_blocks, ?d_alloc_n_sd; cbn [app]; reflexivity|].
            split; [rewrite d_alloc_n_sd, TK5; lia|].
            split; [intros b []|]. split; [constructor|].
            split; [exact I|].
            split; [cbn [app]; exact HPk|].
            split; [rewrite SOk; exact SO5|].
            split.
            { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks].
              split; [exact AR6|]. split; [exact NC6|]. split; [exact EL6|]. exists restF. split; [exact RL1| exact EXT6]. }
            split; [exact MIk|]. split; [exact ST6|]. split; [exact ERRk|]. split; [exact AUXk|].
            split.
            { eapply rpres_trans; [exact RP5|]. eapply rpres_trans; [exact RPF|].
              eapply rpres_weaken; [exact RPk| first [ (clear - sp; lia) | lia ]| intros b Hb; exact Hb
                                   | intros a Xa; cbv beta in Xa; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; first [ (clear - Xa; lia) | lia ]]. }
            split; [cbn [zr_rc zret_of_cs]; unfold Z_MEM_ERROR; lia|].
            split; [cbn [zr_rc zret_of_cs]; unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
            exists AddrPS.d_lit_zerr_insufficient_memory. rewrite ZdInitFailP.sfail_msg.
            split; [reflexivity|].
            eapply rpres_rw_cells; [exact RPk| exact MSGF| |].
            * destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; simpl_sizes; split; [apply in_or_app; left; exact Hb| first [ (clear - B1 B2; lia) | lia ]]
                | left; simpl_sizes; try rewrite USP; first [ (clear - PF1 PF2; lia) | lia ]].
            * simpl_sizes. intros a Ha HX. first [ (clear - Ha HX; lia) | lia ].
        -  
          intros mO a1o a2o a3o MIO STO ZSO DSO MUO WMO NW NP NH NBz.
          pose proof (NZW NW) as IW. pose proof (NZP NP) as IP. pose proof (NZH NH) as IH. pose proof (NZB NBz) as IB.
          clear ZNW ZNP ZNH ZNB NZW NZP NZH NZB.
          destruct ow as [[[qW Aw] bW]|]; [|discriminate IW].
          destruct op as [[[qP Ap] bP]|]; [|discriminate IP].
          destruct oh as [[[qH Ah] bH]|]; [|discriminate IH].
          destruct ob as [[[qB Ab] bB]|]; [|discriminate IB].
          clear IW IP IH IB NW NP NH NBz.
          cbn [ZdInitLibP.isnone ZdInitLibP.oval ZdInitLibP.obody ZdInitLibP.oblkI] in BW, BP, BH, BB, OBW5, OBP5, OBH5, OBB5,
            OVB, HP5 |- *.
          assert (NLE : NL = [(qB, Ab, req_fa LBS 4); (qH, Ah, req_fa HS 2); (qP, Ap, req_fa WS 2); (qW, Aw, req_fa WS 2);
                              (q0, A0, req_fa 1 5968)]) by (unfold NL; apply ZdInitFailP.nl5_all).
          pose proof (ZdInitFailP.nb5_all qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 (req_fa WS 2) (req_fa HS 2)
                        (req_fa LBS 4) (req_fa 1 5968) (d_blocks d) LBL AN0) as LK.
          cbv zeta in LK. fold NB NL in LK. destruct LK as (LKS & LKW & LKP & LKH & LKB).
          assert (WRR : 0 <= Deflate.di_wrap wb <= 2)
            by (unfold Deflate.di_wrap; destruct (wb <? 0); [|destruct (15 <? wb)]; lia).
           
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qW, Aw, req_fa WS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; right; left; reflexivity)) as (RW1 & RW2 & RW3 & RW4 & RW5).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qP, Ap, req_fa WS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; left; reflexivity)) as (RP1' & RP2'' & RP3' & RP4' & RP5').
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qH, Ah, req_fa HS 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; left; reflexivity)) as (RH1 & RH2 & RH3 & RH4 & RH5).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (qB, Ab, req_fa LBS 4) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; left; reflexivity)) as (RB1 & RB2 & RB3 & RB4 & RB5).
          cbn [blk_addr blk_size fst snd] in RW1, RW2, RW3, RW4, RW5, RP1', RP2'', RP3', RP4', RP5', RH1, RH2, RH3, RH4, RH5,
            RB1, RB2, RB3, RB4, RB5.
          unfold req_fa in RW3, RW4, RW5, RP3', RP4', RP5', RH3, RH4, RH5, RB3, RB4, RB5.
           
          assert (IMG : id (((0 < S /\ S + 5968 <= AddrPS.img_lo) \/ AddrPS.img_hi <= S)
                        /\ ((0 < Aw + HOOK_HDR /\ Aw + HOOK_HDR + 2 * Z.shiftl 1 (Deflate.di_wb9 wb) <= AddrPS.img_lo)
                            \/ AddrPS.img_hi <= Aw + HOOK_HDR)
                        /\ ((0 < Ap + HOOK_HDR /\ Ap + HOOK_HDR + 2 * Z.shiftl 1 (Deflate.di_wb9 wb) <= AddrPS.img_lo)
                            \/ AddrPS.img_hi <= Ap + HOOK_HDR)
                        /\ ((0 < Ah + HOOK_HDR /\ Ah + HOOK_HDR + 2 * Z.shiftl 1 (ml + 7) <= AddrPS.img_lo)
                            \/ AddrPS.img_hi <= Ah + HOOK_HDR)
                        /\ ((0 < Ab + HOOK_HDR /\ Ab + HOOK_HDR + Z.shiftl 1 (ml + 6) * 4 <= AddrPS.img_lo)
                            \/ AddrPS.img_hi <= Ab + HOOK_HDR))).
          { unfold id, HOOK_HDR, ZRepP.HOOK_HDR, WS, HS, LBS in *.
            refine (conj _ (conj _ (conj _ (conj _ _))));
              [clear - ES RA1 RA5; lia| clear - RW1 RW5; lia| clear - RP1' RP5'; lia| clear - RH1 RH5; lia
              | clear - RB1 RB5; lia]. }
           
          assert (BO5 : id (ZdRepP.blk_out (q0, A0, req_fa 1 5968) /\ ZdRepP.blk_out (qW, Aw, req_fa WS 2)
                            /\ ZdRepP.blk_out (qP, Ap, req_fa WS 2) /\ ZdRepP.blk_out (qH, Ah, req_fa HS 2)
                            /\ ZdRepP.blk_out (qB, Ab, req_fa LBS 4))).
          { unfold id, ZdRepP.blk_out. cbn [blk_addr blk_size fst snd]. unfold req_fa.
            refine (conj _ (conj _ (conj _ (conj _ _))));
              [clear - RA1 RA5; unfold id in RA5; lia| clear - RW1 RW5; lia| clear - RP1' RP5'; lia| clear - RH1 RH5; lia
              | clear - RB1 RB5; lia]. }
          clear RW5 RP5' RH5 RB5.
           
          assert (FWO : Forall (fun iv : Z * Z => (exists b, In b ((q0, A0, req_fa 1 5968) :: LB ++ LBL) /\ blk_addr b <= fst iv
                                                   /\ snd iv <= blk_addr b + blk_size b) \/ ATOP <= fst iv)
                          [(S, S + 5968); (pv + 48, pv + 56)]).
          { constructor; [left; exists (q0, A0, req_fa 1 5968); cbn [blk_addr blk_size fst snd]; unfold req_fa;
                          split; [left; reflexivity| clear - ES; lia]|].
            constructor; [destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                          [left; exists b; cbn [fst snd]; split; [right; apply in_or_app; left; exact Hb| first [ (clear - B1 B2; lia) | lia ]]
                          | right; cbn [fst snd]; first [ (clear - PF1 PF2; lia) | lia ]]| constructor]. }
          assert (HP5s : RHEAP st5 ([(qB, Ab, req_fa LBS 4); (qH, Ah, req_fa HS 2); (qP, Ap, req_fa WS 2); (qW, Aw, req_fa WS 2)]
                                   ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5) by exact HP5.
          assert (OBWO : ZdInitLibP.obody mO (Some (qW, Aw, bW)) (Z.to_nat (WS * 2))).
          { eapply (ZdInitLibP.obody_tr_split' st5); [exact HP5s| exact OBW5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; right; right; left; reflexivity| unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR; rewrite Z2Nat.id by lia; lia]. }
          assert (OBPO : ZdInitLibP.obody mO (Some (qP, Ap, bP)) (Z.to_nat (WS * 2))).
          { eapply (ZdInitLibP.obody_tr_split' st5); [exact HP5s| exact OBP5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; right; left; reflexivity| unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR; rewrite Z2Nat.id by lia; lia]. }
          assert (OBHO : ZdInitLibP.obody mO (Some (qH, Ah, bH)) (Z.to_nat (HS * 2))).
          { eapply (ZdInitLibP.obody_tr_split' st5); [exact HP5s| exact OBH5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [right; left; reflexivity| unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR; rewrite Z2Nat.id by lia; lia]. }
          assert (OBBO : ZdInitLibP.obody mO (Some (qB, Ab, bB)) (Z.to_nat (LBS * 4))).
          { eapply (ZdInitLibP.obody_tr_split' st5); [exact HP5s| exact OBB5| exact MUO| exact WMO| | exact FWO].
            intros q A bb E. injection E as -> -> ->.
            split; [left; reflexivity| unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR; rewrite Z2Nat.id by lia; lia]. }
          cbn [ZdInitLibP.obody] in OBWO, OBPO, OBHO, OBBO.
          destruct OBWO as (CWO & LWO), OBPO as (CPO & LPO), OBHO as (CHO & LHO), OBBO as (CBO & LBO).
          clear OBW5 OBP5 OBH5 OBB5 FWO HP5s.
           
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) m5 mO _ errv ab _ HP5' AEF5 ERR5 AUX5 MUO WMO)
            as (AEFO & ERRO & AUXO & HPO).
          { constructor; [|constructor; [|constructor]].
            - right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
              split; [exact INS| clear - ES; lia].
            - destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
                split; [apply in_or_app; right; apply in_or_app; left; exact Hb| first [ (clear - B1 B2; lia) | lia ]]| left; cbn [fst snd]; first [ (clear - PF1 PF2; lia) | lia ]]. }
          assert (RPO : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m5 mO).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) m5 mO (bv_unsigned sp) lo);
              [exact HP5'| exact MUO| exact WMO| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                          split; [exact (ZdInitFailP.nl5_in_s _ _ _ _ _ _ _ _ _ _)| clear - ES; lia]|].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left;
                          clear - Ha; lia| constructor]. }
          assert (CTO : ro_cells psegsS mO AddrPS.d_configuration_table [CB 160 ZdReset2RawP.cfg_tab_bytes]).
          { assert (RCT : rclient_range (LB ++ LBL) (bv_unsigned sp) AddrPS.d_configuration_table 160)
              by (right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia).
            assert (XCT : forall a, AddrPS.d_configuration_table <= a < AddrPS.d_configuration_table + 160 -> ~ ZdStmtDP.zdiX pv a)
              by (unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; intros a Ha [X|X]; [try unfold id in PVI; first [ (clear - Ha X PVI; lia) | lia ]| unfold ZdStmtDP.hook_XP, PAEF_BLOCK in X; first [ (clear - Ha X; lia) | lia ]]).
            eapply ZdInitLibP.rpres_ro_cells; [exact RPO| | exact RCT| exact XCT].
            eapply ZdInitLibP.rpres_ro_cells; [exact RP5| exact (ZdReset2P.cfg_tab_cells m URO)| exact RCT| exact XCT]. }
           
          set (L5 := bmap (NB ++ d_blocks d) (NL ++ LBL)).
          set (TW := ZdInitRepP.twinI body0 bW bP bH bB (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                       (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (Deflate.cs_init ZdInitOkP.zc0)
                       (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0 (Ab + HOOK_HDR)).
          assert (SR0 : ZdInitRstP.srep_atI0 mO L5 (fun _ => None) pv zstrm0 TW S (DSLayout.DSP pv (Aw + HOOK_HDR) (Ap + HOOK_HDR)
                                                                      (Ah + HOOK_HDR) (Ab + HOOK_HDR)) 0).
          { unfold WS, HS, LBS in *.
            eapply (ZdInitRepP.init_srepI0 mO L5 (fun _ => None) S body0 bW bP bH bB);
              [exact ZSO| exact DSO| exact LEN0| exact HZ56| exact CWO| exact LWO| clear - WS0; rewrite Z2Nat.id by lia; lia
              | exact CPO| exact LPO| clear - WS0; rewrite Z2Nat.id by lia; lia
              | exact CHO| exact LHO| clear - HS0; rewrite Z2Nat.id by lia; lia
              | exact CBO| exact LBO| clear - LBS0; rewrite Z2Nat.id by lia; lia
              | exact WRR| exact WB9| exact MLR| exact DLR| exact PV0| exact PV8| clear - PVAB AB; lia| clear - ES RA1; lia
              | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia
               
              | exact (proj1 IMG)| clear - ES RA4 AH; lia
              | exact (proj1 (proj2 IMG))| clear - RW4 AH; unfold HOOK_HDR, ZRepP.HOOK_HDR; lia
              | exact (proj1 (proj2 (proj2 IMG)))| clear - RP4' AH; unfold HOOK_HDR, ZRepP.HOOK_HDR; lia
              | exact (proj1 (proj2 (proj2 (proj2 IMG))))| clear - RH4 AH; unfold HOOK_HDR, ZRepP.HOOK_HDR; lia
              | exact (proj2 (proj2 (proj2 (proj2 IMG))))| clear - RB4 AH; unfold HOOK_HDR, ZRepP.HOOK_HDR; lia
              | clear - RP2''; unfold HOOK_HDR, ZRepP.HOOK_HDR; Z.div_mod_to_equations; lia| clear - RH2; unfold HOOK_HDR, ZRepP.HOOK_HDR; Z.div_mod_to_equations; lia| |].
            -  
              fold TW. unfold ZdRepP.dsk_blocks, ZdRepP.dsk_blocks_hz, ZdRepP.sgrant_at, ZdRepP.sgrant_at_hz.
              change (ds_self_blk TW) with (Z.to_N n).
              change (ds_window_blk TW) with (Some (Z.to_N (ZdInitModelP.tk1 n))).
              change (ds_prev_blk TW) with (Some (Z.to_N (ZdInitModelP.tk2 n))).
              change (ds_head_blk TW) with (Some (Z.to_N (ZdInitModelP.tk3 n))).
              change (ds_pending_buf_blk TW) with (Some (Z.to_N (ZdInitModelP.tk4 n))).
              change (arr_len (ds_window TW)) with (2 * Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_prev TW)) with (Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_head TW)) with (Z.shiftl 1 (ml + 7)).
              change (arr_len (ds_pending_buf TW)) with (Z.shiftl 1 (ml + 6) * 4).
              cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
              split.
              { exists (q0, A0, req_fa 1 5968). split; [exact LKS|]. cbn [blk_addr blk_size fst snd].
                unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa, DS6p.ds6p_SIZE. clear - ES. split; lia. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk1 n)). split; [reflexivity|]. exists (qW, Aw, req_fa WS 2).
                rewrite TK1. split; [exact LKW|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk2 n)). split; [reflexivity|]. exists (qP, Ap, req_fa WS 2).
                rewrite TK2. split; [exact LKP|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk3 n)). split; [reflexivity|]. exists (qH, Ah, req_fa HS 2).
                rewrite TK3. split; [exact LKH|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - WS0 HS0 LBS0; lia]. }
              split.
              { exists (Z.to_N (ZdInitModelP.tk4 n)). split; [reflexivity|]. exists (qB, Ab, req_fa LBS 4).
                rewrite TK4. split; [exact LKB|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - WS0 HS0 LBS0; lia]. }
              {  
                intros b blk Hb Lb.
                change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                                   Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)] in Hb.
                unfold id in BO5. destruct BO5 as (BOs & BOw & BOp & BOh & BOb).
                unfold L5 in Lb.    
                destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
                - rewrite LKS in Lb. injection Lb as <-. exact BOs.
                - rewrite TK1, LKW in Lb. injection Lb as <-. exact BOw.
                - rewrite TK2, LKP in Lb. injection Lb as <-. exact BOp.
                - rewrite TK3, LKH in Lb. injection Lb as <-. exact BOh.
                - rewrite TK4, LKB in Lb. injection Lb as <-. exact BOb. }
            -  
              fold TW. unfold ZdRepP.dsk_apart.
              change (arr_len (ds_window TW)) with (2 * Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_prev TW)) with (Z.shiftl 1 (Deflate.di_wb9 wb)).
              change (arr_len (ds_head TW)) with (Z.shiftl 1 (ml + 7)).
              change (arr_len (ds_pending_buf TW)) with (Z.shiftl 1 (ml + 6) * 4).
              cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
              destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)].
              2:{  
                match goal with |- ZdRepP.all_apart ((?a, ?n) :: ?r) =>
                  change (Forall (fun bk : Z * Z => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ ZdRepP.all_apart r) end.
                split.
                - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
                    clear - ES RA4 RW4 RP4' RH4 RB4 PF1 ATL LOSP; unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa, DS6p.ds6p_SIZE in *; lia.
                - assert (NDq : List.NoDup (map blk_id NL)).
                  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5') as ND. rewrite map_app in ND.
                    exact (NoDup_app_remove_r _ _ ND). }
                  apply NoDup_rev in NDq. rewrite NLE in NDq. cbn [map app rev blk_id fst] in NDq.
                  eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                            [(q0, A0, req_fa 1 5968); (qW, Aw, req_fa WS 2); (qP, Ap, req_fa WS 2); (qH, Ah, req_fa HS 2);
                             (qB, Ab, req_fa LBS 4)]); [exact HP5'| | exact NDq|].
                  + intros b Hb. apply in_or_app. left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity| right]).
                  + clear - ES.    
                    unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa, WS, HS, LBS, DS6p.ds6p_SIZE in *.
                    repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
              assert (NDp : List.NoDup (map blk_id (NL ++ [bz]))).
              { rewrite map_app. apply (ZdInitLibP.nodup_prefix_pick _ (map blk_id (LB ++ LBL))).
                - rewrite <- map_app. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5').
                - apply in_map. apply in_or_app. left. exact Hbz. }
              apply NoDup_rev in NDp. rewrite NLE in NDp. cbn [map app rev blk_id fst] in NDp.
              eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                        [bz; (q0, A0, req_fa 1 5968); (qW, Aw, req_fa WS 2); (qP, Ap, req_fa WS 2); (qH, Ah, req_fa HS 2);
                         (qB, Ab, req_fa LBS 4)]); [exact HP5'| | exact NDp|].
              + intros b Hb. apply in_or_app. destruct Hb as [<-|Hb]; [right; apply in_or_app; left; exact Hbz|].
                left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity| right]).
              + clear - ES Bz1 Bz2.    
                unfold HOOK_HDR, ZRepP.HOOK_HDR, req_fa, WS, HS, LBS, DS6p.ds6p_SIZE in *.
                repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
          clear IMG.
           
          assert (EIV : ZdStmt2DP.strm_ivls L5 pv TW
                        = [(pv, pv + 112); (A0, A0 + req_fa 1 5968); (Aw, Aw + req_fa WS 2); (Ap, Ap + req_fa WS 2);
                           (Ah, Ah + req_fa HS 2); (Ab, Ab + req_fa LBS 4)]).
          { unfold ZdStmt2DP.strm_ivls, ZdStmt2DP.blk_ivls, ZdStmtDP.ZSTRM_SIZE.
            change (def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                       Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)].
            rewrite TK1, TK2, TK3, TK4. cbn [flat_map]. unfold L5. rewrite LKS, LKW, LKP, LKH, LKB. reflexivity. }
           
          assert (SSTW : 0 <= ds_strstart TW < 2^31)
            by (change (ds_strstart TW) with (ZIface.init_u32 (ZdInitCellP.bor body0) 172 0); rewrite SS0; lia).
          eapply evt_cut.
          { eapply (ZdInitRsP.resetI CK L5 (fun _ => None) mO FR5 fc5) with (lo := lo) (pv := pv) (z := zstrm0) (ds := TW)
              (S := S) (p := DSLayout.DSP pv (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)) (gh := 0);
              [exact SR0| apply ZdInitOkP.twin_check| exact SSTW| | | exact CTO| exact ATL| exact PVI].
            - unfold ZdStmt2DP.zd_pre. split; [exact MIO|]. split; [exact STO|].
              split; [unfold ZdStmtDP.ZD_STACK_P; lia|]. split; [exact SP16|]. split; [exact RAE| exact FRM5].
            - unfold ZdStmt2DP.stk_apart. rewrite EIV. unfold req_fa, WS, HS, LBS in *.
              repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
                clear - PVA ATL LOSP RA4 RW4 RP4' RH4 RB4; unfold id in PVA; lia. }    
          intros msR HR.
          

          rewrite (ZdReset2P.dr14_eq TW zstrm0 eq_refl) in HR.
          change (mkZCall [] 0 zstrm0) with ZdInitOkP.zc0 in HR. unfold TW in HR.
          rewrite (ZdInitOkP.reset_twin body0 bW bP bH bB _ _ _ _ _ _ _ _ _ _ _ WRR) in HR. cbv beta iota in HR.
          destruct HR as (t0r & t1r & t2r & a1r & a2r & a3r & a4r & a5r & a6r & a7r & t3r & t4r & t5r & t6r & fcr & mR
                          & EMS & FRMR & RCR & MUR & WMR & MIR & STR' & SRR).
          subst msR. apply evt_done.
           
          unfold TL, ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb replayD].
          apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdInitModelP.di_res. rewrite B0n. unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb].
          rewrite (ZdInitOkP.di_s5_ok G0 BIT _ n _ _ ml _ st0 BW BP BH BB WRR). cbv beta iota zeta.
           
          fold TW in MUR. rewrite EIV in MUR. cbn [app] in MUR.
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) mO mR _ errv ab _ HPO AEFO ERRO AUXO MUR WMR)
            as (AEFR & ERRR & AUXR & HPR).
          { rewrite NLE. unfold req_fa, WS, HS, LBS in *.
            repeat apply Forall_cons; try apply Forall_nil.
            - destruct PVBC as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)];
                [right; exists bz; cbn [fst snd]; split; [apply in_or_app; right; apply in_or_app; left; exact Hbz| first [ (clear - Bz1 Bz2; lia) | lia ]]
                | left; cbn [fst snd]; first [ (clear - PF1 PF2; lia) | lia ]].
            - right. exists (q0, A0, 32 + 1 * 5968). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; right; right; left; reflexivity| lia].
            - right. exists (qW, Aw, 32 + Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; right; left; reflexivity| lia].
            - right. exists (qP, Ap, 32 + Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; right; left; reflexivity| lia].
            - right. exists (qH, Ah, 32 + Z.shiftl 1 (ml + 7) * 2). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; right; left; reflexivity| lia].
            - right. exists (qB, Ab, 32 + Z.shiftl 1 (ml + 6) * 4). cbn [fst snd blk_addr blk_size].
              split; [apply in_or_app; left; left; reflexivity| lia].
            - left. cbn [fst snd]. split; [exact ATL| exact SPAB]. }
          assert (RPR : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) mO mR).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) mO mR (bv_unsigned sp) lo);
              [exact HPO| exact MUR| exact WMR| exact ATL| lia|].
            rewrite NLE. unfold req_fa, WS, HS, LBS in *.
            repeat apply Forall_cons; try apply Forall_nil.
            - left. intros a Ha. cbn [fst snd] in Ha. unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE. left. lia.
            - right; right. exists (q0, A0, 32 + 1 * 5968). cbn [fst snd blk_addr blk_size].
              split; [right; right; right; right; left; reflexivity| lia].
            - right; right. exists (qW, Aw, 32 + Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; right; right; left; reflexivity| lia].
            - right; right. exists (qP, Ap, 32 + Z.shiftl 1 (Deflate.di_wb9 wb) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; right; left; reflexivity| lia].
            - right; right. exists (qH, Ah, 32 + Z.shiftl 1 (ml + 7) * 2). cbn [fst snd blk_addr blk_size].
              split; [right; left; reflexivity| lia].
            - right; right. exists (qB, Ab, 32 + Z.shiftl 1 (ml + 6) * 4). cbn [fst snd blk_addr blk_size].
              split; [left; reflexivity| lia].
            - right; left. cbn [fst snd]. lia. }
           
          

          assert (RCE : forall c r, zr_rc (zret_of_cs c r) = r) by reflexivity.
          do 17 eexists. exists NB, NL.
          split; [rewrite !RCE; reflexivity|]. split; [exact FRMR|].
          split; [rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd, TK5; lia|].
          split; [intros b Hb; rewrite d_alloc_n_sd, TK5; unfold NB in Hb; apply ZdInitFailP.nb5_ids in Hb; [lia| exact AN0]|].
          split; [unfold NB; apply ZdInitFailP.nb5_nodup; try exact AN0|].
          split; [unfold NB, NL; apply ZdInitFailP.nb5_rel|].
          split; [eapply RHEAP_perm; [exact HPR| apply Permutation_app_swap_app]|].
          split; [exact SO5|].
          split; [exact AEFR|].
          split; [exact MIR|]. split; [exact STR'|]. split; [exact ERRR|]. split; [exact AUXR|].
          split; [eapply rpres_trans; [exact RP5|]; eapply rpres_trans; [exact RPO| exact RPR]|].
          split; [cbn [zr_rc zret_of_cs]; unfold Z_OK; lia|].
          split; [cbn [zr_rc zret_of_cs]; reflexivity|].
          destruct (ZdInitOkP.sLM_facts (G0 n) (G0 (ZdInitModelP.tk1 n)) (G0 (ZdInitModelP.tk2 n)) (G0 (ZdInitModelP.tk3 n))
                      (G0 (ZdInitModelP.tk4 n)) (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                      (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (Deflate.cs_init (mkZCall [] 0 zstrm0))
                      (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) st0 _ eq_refl WRR MLR DLR
                      ltac:(lia)) as (R4 & LG & SY & GZ & DBK).
          destruct (ZdInitOkP.sLM_facts (ZdInitCellP.bor body0) (ZdInitCellP.bor bW) (ZdInitCellP.bor bP) (ZdInitCellP.bor bH) (ZdInitCellP.bor bB) (Z.to_N n)
                      (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n)) (Z.to_N (ZdInitModelP.tk3 n))
                      (Z.to_N (ZdInitModelP.tk4 n)) (Deflate.cs_init ZdInitOkP.zc0) (Deflate.di_wrap wb) (Deflate.di_wb9 wb)
                      ml (Deflate.di_level level) st0 _ eq_refl WRR MLR DLR ltac:(lia)) as (_ & _ & _ & GZt & _).
          split.
          { rewrite DBK. unfold NB. rewrite ZdInitFailP.nb5_all_keys, TK1, TK2, TK3, TK4.
            change [Z.to_N n; Z.to_N (n + 1); Z.to_N (n + 2); Z.to_N (n + 3); Z.to_N (n + 4)]
              with (rev [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n]).
            apply Permutation_rev. }
          split; [|exact GZ].
          intros HA.
          exists (DeflInitLib.sLM (ZdInitCellP.bor body0) (ZdInitCellP.bor bW) (ZdInitCellP.bor bP) (ZdInitCellP.bor bH) (ZdInitCellP.bor bB) (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n))
                    (Z.to_N (ZdInitModelP.tk2 n)) (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n))
                    (Deflate.cs_init ZdInitOkP.zc0) (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level)
                    st0 Z_DEFLATED).
          split; [apply ZdDeqInitU.sLM_deqs; exact WRR|].
          split; [|split; [exact R4| split; [exact LG| split; [exact SY|]]]].
          2: {  
               apply ZdRdiPostU.rdi_init; [exact WB9| exact MLR| exact DLR| exact STR| reflexivity| exact WRR|].
               rewrite DeflInitLib.strm_LM. reflexivity. }
          exists S, (DSLayout.DSP pv (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)), 0.
          rewrite !DeflInitLib.strm_LM in SRR |- *.
          eapply ZdInitOkP.srep_at_HA; [exact GZt| exact SRR].
  Qed.

  Theorem init2_ok_nb : NbP.deflateInit2_stmtP_nb ZdRepP.srep_def.
  Proof using CK ZAD ZAGE ZFR.
    unfold NbP.deflateInit2_stmtP_nb.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
      errv HP LBL0 AEF ERR BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0 PVR PVBC LR WR MR SR.
    unfold ZdStmtDP.ZD_STACK_P, ZdStmtDP.ZD_TICKS, ZdStmtDP.ZSTRM_SIZE in *.
     
    assert (PVB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pv /\ pv + 112 <= ab))
      by (destruct PVBC as [(b & Hb & B1 & B2)|(F1 & F2)];
          [left; exists b; split; [apply in_or_app; left; exact Hb| lia]| right; lia]).
    match type of PVBC with ?T => change (id T) in PVBC end. match type of PVB with ?T => change (id T) in PVB end.
    destruct (Deflate.di_bad level Z_DEFLATED wb ml st0) eqn:DB.
    {  
      unfold zliftD. apply implM_getD'.
      assert (RUN : Deflate.deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      rewrite RUN. cbn [zg_log zg_tick rev]. apply implMD_bind_cps.
      destruct (ZdInitLibP.pv_place st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
        as (NHX & PVA & PVI & PVAB).
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
      cbn [replayD].
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitBadP.init2_bad m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
                  level wb ml st0); [exact MI| exact ST| lia| exact ZS| exact PV0| lia| exact PV8| | exact LR| exact WR
                                    | exact MR| exact SR| exact DB].
        lia. }    
      intros ms1 (m1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & E1 & MI1 & ST1 & ZS1 & MU1 & WM1).
      subst ms1. apply evt_done. apply implMD_ret. apply evt_done.
      unfold Q. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta iota zeta.
      destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
      { constructor; [left; cbn [fst snd]; lia|]. constructor; [|constructor].
        destruct PVBC as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; exists b; cbn [fst snd];
          split; [apply in_or_app; left; exact Hb| lia]| left; cbn [fst snd]; lia]. }
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM|].
      split; [apply ZiCopyWalkPLem.sd_alloc_n_self0|].
      split; [rewrite d_alloc_n_sd; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP1|].
      split; [reflexivity|].
      split; [exact AEF1|].
      split; [exact MI1|]. split; [exact ST1|]. split; [exact ERR1|]. split; [exact AUX1|].
      split.
      { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
        constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR; lia|].
      split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      exists 0. split; [vm_compute; reflexivity|].
      apply ZdInitLibP.zs_msg0_msg; [exact ZS1| lia]. }
    unfold zliftD. apply implM_getD'.
    rewrite (ZdInitModelP.dinit_run G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitLibP.di_log_cons.
    apply implMD_bind_cps.
    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    destruct (ZdInitLibP.pv_place st (LB ++ LBL) m pv 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PVB)
      as (NHX & PVA & PVI & PVAB).
    match type of PVA with ?T => change (id T) in PVA end.    
    destruct (ZdInitRawU.di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15) by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
     
    apply implM_prefix'.
    eapply (ZdInitRawP.init2_seg0 _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv level
              wb ml st0 MI ST ltac:(lia) ZS PV0 ltac:(lia) PV8 ltac:(unfold id in PVA; lia) LR WR MR SR DB).
    intros m1 t1' a3' a7' MI1 ST1 FR1 ZS1 MU1 WM1.    
    zstep.
    apply evt_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; lia).
    destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP AEF ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
    { constructor; [left; cbn [fst snd]; lia|]. constructor; [|constructor].
      destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
        [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]. }
    assert (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m1).
    { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
      constructor; [right; cbn [fst snd]; split; lia|].
      constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia| constructor]. }
    assert (MSG1 : rw_cells psegsS m1 (pv + 48) [C8 (Z_to_bv 64 0)]) by (apply ZdInitLibP.zs_msg0_msg; [exact ZS1| lia]).
     
    eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with (d := d) (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv).
    { unfold hook_preR. rewrite USP.
      split; [exact HP1|]. split; [exact AEF1|]. split; [exact ERR1|]. split; [exact AUX1|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    { reflexivity. }
    { lia. }
    { lia. }
    { unfold HOOK_HDR, ZRepP.HOOK_HDR. lia. }
    { exact BRK0. }
    -  
      intros B0 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 FRM2 HP2 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbn [replayD]. rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))))
        with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia. }
      assert (MSG2 : rw_cells psegsS m2 (pv + 48) [C8 (Z_to_bv 64 0)]).
      { eapply rpres_rw_cells; [exact RP2| exact MSG1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; simpl_sizes; split; [exact Hb| lia]| left; lia].
        - simpl_sizes. intros a Ha. apply NHX. lia. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdInitRawP.init2_seg1_null m2 FRa fca) with (sp := sp) (lo := lo); [| lia| exact FR2].
        replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST2 by lia. exact ST2. }
      intros ms3 (E3 & ST3). subst ms3. apply evt_done.
      apply implMD_ret. apply evt_done. unfold Q. cbv beta. cbn [fst snd].
      apply implM_modify_ret'. apply evt_done.
      unfold ZdInitModelP.di_res. rewrite B0. cbv beta iota zeta.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM2|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; unfold ZdInitModelP.tk1; rewrite m32_small by lia; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP2|].
      split; [reflexivity|].
      split; [exact AEF2|].
      split; [exact MI2|]. split; [exact ST3|]. split; [exact ERR2|]. split; [exact AUX2|].
      split.
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      split; [vm_compute; split; congruence|].
      split; [intros Ezr; vm_compute in Ezr; discriminate Ezr|]. split; [reflexivity|]. split; [reflexivity|].
      exists 0. split; [reflexivity| exact MSG2].
    -  
      intros B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 bodyG
        BRK2 FRM2 HP2 SO2 HDR0 BODY0 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbv iota. unfold ZdInitLibP.di_rest. cbn [app].
      rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))))
        with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      unfold HOOK_HDR, ZRepP.HOOK_HDR in *.
      remember (A0 + 32) as S eqn:ES.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q0, A0, req_fa 1 5968) HP2 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA3, RA4, RA5.
       
      match type of RA5 with ?T => change (id T) in RA5 end.
      assert (PVS0 : pv + 112 <= S \/ S + 5968 <= pv).
      { destruct PVB as [(bv & Hbv & B1 & B2)|(PF1 & PF2)];
          [| right; clear - ES RA4 PF1 ATL LOSP; unfold req_fa in *; lia].    
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND2. cbn [map] in ND2.
        inversion ND2 as [|? ? NIN ND2']; subst.
        assert (NE : blk_id (q0, A0, req_fa 1 5968) <> blk_id bv).
        { intros E. apply NIN. cbn [blk_id fst] in E |- *. rewrite E. apply in_map. exact Hbv. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP2 (or_introl eq_refl) (or_intror Hbv) NE) as [D|D];
          cbn [blk_addr blk_size fst snd] in D; unfold req_fa in D; lia. }
      match type of PVS0 with ?T => change (id T) in PVS0 end.
      assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia. }
      assert (ZS2 : rw_cells psegsS m2 pv ZdInitRawP.zs_msg0).
      { eapply rpres_rw_cells; [exact RP2| exact ZS1| |].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; unfold ZdInitRawP.zs_msg0; simpl_sizes; split; [exact Hb| lia]| left; lia].
        - unfold ZdInitRawP.zs_msg0. simpl_sizes. intros a Ha. apply NHX. lia. }
      assert (RP2' : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m2).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      

      assert (LENG : length bodyG = 5968%nat) by (destruct BODY0 as [[[L0 _] _] _]; exact L0).
      destruct bodyG as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 bodyT]]]]]]]];
        try (exfalso; apply (f_equal (fun n => Nat.leb 100 n)) in LENG; vm_compute in LENG; discriminate LENG).
      assert (LENT : length bodyT = 5960%nat)
        by (apply (proj1 (Nat.add_cancel_l (length bodyT) 5960 8)); exact LENG).
      assert (B2 : rw_cells psegsS m2 S [CB 8 [b0; b1; b2; b3; b4; b5; b6; b7]; CB 5960 bodyT]).
      { eapply InitMem.rw_cells_recast; [exact BODY0| | |].
        - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [exact LENT | exact I].
        - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
        - reflexivity. }
      destruct (di_CB_unjoin m2 S _ _ _ _ B2) as (BH & BT).
      apply implM_prefix'.
      eapply (ZdInitRawP.init2_seg1a _ m2 FRa fca) with (pv := pv) (S := S) (w := Deflate.di_wb wb)
        (wb9 := Deflate.di_wb9 wb); [lia| lia| lia| reflexivity|].
      assert (HCB : rw_cells psegsS m2 (bv_unsigned (Z_to_bv 64 (S + 8))) [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 5960))) bodyT])
        by (rewrite !unsigned_lit by lia; exact BT).
      eapply evt_cut; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_memset.memset_spec; [exact HCB | exact MI2] |].
      intros msz (t0z & t1z & t2z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & mz
                  & Ez & MUz & WMz & MIz & CBz).
      subst msz. rewrite !unsigned_lit in MUz, CBz by lia. change (0 mod 256) with 0 in CBz.
      rewrite ret_pc_even by (first [lia | reflexivity]).
       
      pose proof (rw_cells_transport psegsS _ m2 mz _ _ BH MUz WMz
                    ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as BHz.
      assert (BZ : rw_cells psegsS mz S [CB 5968 ([b0; b1; b2; b3; b4; b5; b6; b7] ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960))]).
      { eapply InitMem.rw_cells_recast; [exact (di_CB_join mz S 8 (Z.to_nat 5960) _ _ BHz CBz)| | |].
        - cbn [cells_wf cell_wf]. split; [rewrite length_app, repeat_length; reflexivity | exact I].
        - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
        - reflexivity. }
      remember ([b0; b1; b2; b3; b4; b5; b6; b7] ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960)) as body0 eqn:EB0 in *.
      assert (LEN0 : length body0 = 5968%nat) by (rewrite EB0, length_app, repeat_length; reflexivity).
      assert (HZ56 : ZIface.init_u64 (ZdInitCellP.bor body0) 56 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (SS0 : ZIface.init_u32 (ZdInitCellP.bor body0) 172 0 = 0) by (rewrite EB0; vm_compute; reflexivity).
      assert (DSz : rw_cells psegsS mz S (ZdInitRawP.di_pieces body0))
        by (apply ZdInitRawP.di_pieces_split; [exact LEN0| exact BZ]).
      pose proof (rw_cells_transport psegsS _ m2 mz _ _ FR2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawP.di_frame; simpl_sizes; repeat split; lia)) as FRz.
      pose proof (rw_cells_transport psegsS _ m2 mz _ _ ZS2 MUz WMz
                    ltac:(cbn [disjoint_from]; unfold ZdInitRawP.zs_msg0; simpl_sizes; unfold id in PVS0;
                          repeat split; lia)) as ZSz.
      assert (STz : stk psegsS mz lo (bv_unsigned sp + -80)).
      { eapply stk_transport_disjoint;
          [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST2 | exact MUz | exact WMz |].
        cbn [disjoint_from]. repeat split; lia. }
       
      eapply (ZdInitRawP.init2_seg1b _ mz FRa fca) with (sp := sp) (lo := lo) (pv := pv) (S := S);
        [exact MIz| exact STz| clear - LOSP; lia| exact FRz
        | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
        | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
        | clear - ES RA4 ATL; lia| exact ZSz| exact DSz
        | clear - MLR; lia| exact WB9| ].    
      intros m3 a4z' a5z' MI3 ST3 FR3 ZS3 DS3 MU3' WM3'.
      zstep.
      apply evt_done.
       
      assert (MU3 : munch [(pv + 56, pv + 64); (S, S + 5968)] m2 m3).
      { apply (munch_trans _ m2 mz m3); [| exact MU3'].
        eapply munch_weaken; [|exact MUz]. intros x Hx. cbn [outside] in Hx |- *. repeat split; lia. }
      pose proof (wmono_trans psegsS m2 mz m3 WMz WM3') as WM3.
      clear EB0 MU3' WM3' MUz WMz MIz STz FRz ZSz DSz CBz HCB BZ BHz BH BT B2 LENG LENT.
      clear FR1 ZS1 MSG1 RP2 BODY0.
       
      destruct (ZdInitLibP.keep_lib st2 ((q0, A0, req_fa 1 5968) :: LB ++ LBL) m2 m3 (dd_tick d) errv ab _ HP2 AEF2 ERR2 AUX2
                  MU3 WM3) as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [|constructor; [|constructor]].
        - destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; exists b; cbn [fst snd]; split; [right; exact Hb| lia]| left; cbn [fst snd]; lia].
        - right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [left; reflexivity| lia]. }
      assert (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m3).
      { eapply rpres_trans; [exact RP2'|].
        eapply (ZdInitLibP.rpres_fresh st2 [(q0, A0, req_fa 1 5968)] (LB ++ LBL) m2 m3 (bv_unsigned sp) lo);
          [exact HP2| exact MU3| exact WM3| exact ATL| lia|].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia|].
        constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                      split; [left; reflexivity| lia]| constructor]. }
      clear MU3 WM3 HP2 AEF2 ERR2 AUX2 RP2' FR2 ZS2.
      set (n := d_alloc_n d).
      set (BIT := aef_bit (d_sched32 d) (sched_ext (d_cfg d))).
      set (WS := Z.shiftl 1 (Deflate.di_wb9 wb)). set (HS := Z.shiftl 1 (ml + 7)). set (LBS := Z.shiftl 1 (ml + 6)).
      set (d1 := ZdInitHookP.d_grant d n q0 (req_fa 1 5968)).
      match goal with |- context [replayD raw_malloc raw_free (_ :: _ :: _ :: _ :: ?T) _] => set (TL := T) end.
      assert (WS0 : 0 < WS) by (unfold WS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (WS15 : WS <= 2^15) by (unfold WS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      assert (HS0 : 0 < HS) by (unfold HS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (HS16 : HS <= 2^16) by (unfold HS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
      assert (LBS0 : 0 < LBS) by (unfold LBS; rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
      assert (LBS15 : LBS <= 2^15) by (unfold LBS; rewrite Z.shiftl_1_l; apply Z.pow_le_mono_r; lia).
       
      assert (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ob (req_fa LBS 4) ++ ZdInitLibP.oblkI oh (req_fa HS 2) ++ ZdInitLibP.oblkI op (req_fa WS 2)
                    ++ ZdInitLibP.oblkI ow (req_fa WS 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawP.zs_st S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s4 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibP.oval ow)
                                (ZdInitLibP.oval op) (ZdInitLibP.oval oh)) ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HS * 2)) -> ZdInitLibP.obody m5 ob (Z.to_nat (LBS * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free TL
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))
                           (ZdInitModelP.tk2 n) op (req_fa WS 2)) (ZdInitModelP.tk3 n) oh (req_fa HS 2))
                           (ZdInitModelP.tk4 n) ob (req_fa LBS 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) fc5 None m5 (seg_rom psegsS))).
      {  
        exact (init2_after_b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
            level wb ml st0 errv LBL0 URO ATL LOSP SPAB AB SP16 TP RAE SCH AN0 AN1 IDS PV8 PV0 PVBC SR PVA PVI PVAB MLR STR DLR
            DWR WB9 m1 t1' a3' a7' USP B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 A0 b0 b1
            b2 b3 b4 b5 b6 b7 bodyT S ES RA1 RA2 RA4 RA5 PVS0 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z mz body0
            LEN0 HZ56 SS0 m3 a4z' a5z' WS0 HS0 LBS0). }
       
      assert (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI oh (req_fa HS 2) ++ ZdInitLibP.oblkI op (req_fa WS 2) ++ ZdInitLibP.oblkI ow (req_fa WS 2)
                    ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawP.zs_st S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s3 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibP.oval ow)
                                (ZdInitLibP.oval op)) ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WS * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))
                           (ZdInitModelP.tk2 n) op (req_fa WS 2)) (ZdInitModelP.tk3 n) oh (req_fa HS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval oh))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) fc5 None m5 (seg_rom psegsS))).
      { intros ow op oh st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2P.init2_seg4 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibP.oval ow)
          (P := ZdInitLibP.oval op) (H := ZdInitLibP.oval oh);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST4| lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
          | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
          | clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        set (PRE := ZdInitLibP.oblkI oh (req_fa HS 2) ++ ZdInitLibP.oblkI op (req_fa WS 2) ++ ZdInitLibP.oblkI ow (req_fa WS 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- !app_assoc; exact HP4).
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(S, S + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (INQ : In (q0, A0, req_fa 1 5968) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
          by (apply in_or_app; right; left; reflexivity).
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [exact INQ| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OBW5 : ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
          unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibP.obody m5 op (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBH5 : ZdInitLibP.obody m5 oh (Z.to_nat (HS * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBH4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OBW4 OBP4 OBH4.
         
        eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with
          (d := ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2)) (ZdInitModelP.tk2 n) op
                  (req_fa WS 2)) (ZdInitModelP.tk3 n) oh (req_fa HS 2))
          (dd := dd_tick (dd_tick (dd_tick (dd_tick d)))) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        { exact BRK4. }
        - intros BB t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_B ow op oh None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| lia]| left; lia].
            * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s4_size.
              cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [exact INQ| lia].
            * rewrite di_s4_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBH5|].
            intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BB q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            BRK6 FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x25c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_B ow op oh (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| lia]| left; lia].
            * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s4_size.
              cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [exact INQ| lia].
            * rewrite di_s4_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBH5|].
            intros q' A' b' E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
       
      assert (AFTER_P : forall (ow op : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI op (req_fa WS 2) ++ ZdInitLibP.oblkI ow (req_fa WS 2)
                    ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st5)) <> Malloc.BrkUntried ->
         ps_so st5 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick d))) ->
         mem_inv psegsS m5 -> stk psegsS m5 lo (bv_unsigned sp - 80) -> rw_cells psegsS m5 RERRNO [C4 errv] -> rauxv_ok m5 ab ->
         rw_cells psegsS m5 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m5 pv (ZdInitRawP.zs_st S) ->
         rw_cells psegsS m5 S (ZdInitRawP.di_s2 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibP.oval ow)) ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5 ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2
                         :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))
                           (ZdInitModelP.tk2 n) op (req_fa WS 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval op))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) fc5 None m5 (seg_rom psegsS))).
      { intros ow op st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OBW4 OBP4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2P.init2_seg3 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibP.oval ow)
          (P := ZdInitLibP.oval op);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST4| lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
          | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
          | clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        set (PRE := ZdInitLibP.oblkI op (req_fa WS 2) ++ ZdInitLibP.oblkI ow (req_fa WS 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- app_assoc; exact HP4).
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(S, S + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (INQ : In (q0, A0, req_fa 1 5968) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
          by (apply in_or_app; right; left; reflexivity).
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [exact INQ| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OBW5 : ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; left; reflexivity|].
          unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibP.obody m5 op (Z.to_nat (WS * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OBW4 OBP4.
         
        eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with
          (d := ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2)) (ZdInitModelP.tk2 n) op (req_fa WS 2))
          (dd := dd_tick (dd_tick (dd_tick d))) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        { exact BRK4. }
        - intros BH t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_H ow op None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- app_assoc in HP6. exact HP6.
          + exact BRK4.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| lia]| left; lia].
            * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s3_size.
              cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [exact INQ| lia].
            * rewrite di_s3_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BH q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            BRK6 FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x238))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_H ow op (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- app_assoc in HP6. exact HP6.
          + exact BRK6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| lia]| left; lia].
            * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s3_size.
              cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [exact INQ| lia].
            * rewrite di_s3_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow. split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
       
      assert (AFTER_W : forall (ow : option (bptr * Z * list byte)) (st4 : PState) (m4 : mem)
                 (FR4 : bvmap 5 word) (fc4 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow ->
         frm0 fc4 ->
         RHEAP st4 (ZdInitLibP.oblkI ow (req_fa WS 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4 ->
         Malloc.c_brk (Malloc.s_ctx (ps_m st4)) <> Malloc.BrkUntried ->
         ps_so st4 = ps_so st ->
         aef_cells psegsS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d)) ->
         mem_inv psegsS m4 -> stk psegsS m4 lo (bv_unsigned sp - 80) -> rw_cells psegsS m4 RERRNO [C4 errv] -> rauxv_ok m4 ab ->
         rw_cells psegsS m4 (bv_unsigned sp + -80) (ZdInitRawP.di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegsS m4 pv (ZdInitRawP.zs_st S) ->
         rw_cells psegsS m4 S (ZdInitRawP.di_s1 body0 pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml) ->
         ZdInitLibP.obody m4 ow (Z.to_nat (WS * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m4 ->
         implM psegsS (replayD raw_malloc raw_free
                        (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) WS 2
                         :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HS 2
                         :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBS 4 :: TL)
                        (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))) st4 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ow))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 st0) (Z_to_bv 64 (Deflate.di_level level)) (Z_to_bv 64 (S + 5888))
                    (Z_to_bv 64 (Deflate.di_wrap wb)) (Z_to_bv 64 (Deflate.di_wb9 wb)) (Z_to_bv 64 ml)
                    s8 s9 s10 s11 t3c t4c t5c t6c)
               FR4 (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) fc4 None m4 (seg_rom psegsS))).
      { intros ow st4 m4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW FRM4 HP4 BRK4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 ZS4 DS4 OB4 RP4.
        apply implM_prefix'.
        eapply (ZdInitRaw2P.init2_seg2 _ m4 FR4 fc4) with (sp := sp) (lo := lo) (pv := pv) (S := S) (W := ZdInitLibP.oval ow);
          [exact MI4| replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST4| lia| exact FRa4
          | clear - PV0; lia| clear - PVAB AB; lia| exact PV8| clear - ES RA1; lia| clear - ES RA4 AH; lia
          | clear - ES RA2; rewrite ES; Z.div_mod_to_equations; lia| exact PVS0| clear - PVA ATL; unfold id in PVA; lia
          | clear - ES RA4 ATL; lia| exact ZS4| exact DS4
          | lia| exact WB9| ].
        intros m5 MI5 ST5 FR5 ZS5 DS5 MU5 WM5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 (dd_tick (dd_tick d)) errv ab _ HP4 AEF4 ERR4 AUX4 MU5 WM5)
          as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pv) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (ZdInitLibP.oblkI ow (req_fa WS 2) ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL)
                    m4 m5 (bv_unsigned sp) lo); [rewrite <- app_assoc; exact HP4| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (OB5 : ZdInitLibP.obody m5 ow (Z.to_nat (WS * 2))).
        { eapply ZdInitLibP.obody_tr; [exact OB4| exact MU5| exact WM5|].
          intros q A b E. subst ow. cbn [ZdInitLibP.oblkI app] in HP4.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
          apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
          assert (NE : blk_id (q, A, req_fa WS 2) <> blk_id (q0, A0, req_fa 1 5968))
            by (intros E; apply NI; cbn [blk_id fst] in E |- *; rewrite E; left; reflexivity).
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE)
            as [D|D].    
          all: cbn [blk_addr blk_size fst snd] in D; unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR in *; cbn [disjoint_from].
          all: rewrite Z2Nat.id by lia; lia. }
        clear MU5 WM5 HP4 AEF4 ERR4 AUX4 RP4 FRa4 ZS4 DS4 OB4.
         
        eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with (d := ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WS 2))
          (dd := dd_tick (dd_tick d)) (LB := ZdInitLibP.oblkI ow (req_fa WS 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        { exact BRK4. }
        - intros BP t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_P ow None st4 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact FRM6.
          + exact HP6.
          + exact BRK4.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| lia]| left; lia].
            * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OB5|].
            intros q A b E. subst ow. split; [left; reflexivity| unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR; rewrite Z2Nat.id by lia; lia].
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BP q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 A body
            BRK6 FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))))
            with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x21c))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
          eapply (AFTER_P ow (Some (q, A, body)) st6 m6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact FRM6.
          + exact HP6.
          + exact BRK6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + eapply rpres_rw_cells; [exact RP6| exact FR5| left; lia|].
            unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply rpres_rw_cells; [exact RP6| exact ZS5| |].
            * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes;
                 split; [apply in_or_app; right; right; exact Hb| lia]| left; lia].
            * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
          + eapply rpres_rw_cells; [exact RP6| exact DS5| |].
            * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s2_size.
              cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [apply in_or_app; right; left; reflexivity| lia].
            * rewrite di_s2_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OB5|].
            intros q' A' b' E. subst ow. split; [left; reflexivity| unfold req_fa, HOOK_HDR, ZRepP.HOOK_HDR; rewrite Z2Nat.id by lia; lia].
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }
       
      eapply (ZdInitHookPE.di_zaE ZAD ZAGE) with (d := d1) (dd := dd_tick d) (LB := (q0, A0, req_fa 1 5968) :: LB ++ LBL)
        (lo := lo) (ab := ab) (errv := errv).
      { unfold hook_preR. rewrite USP.
        split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
        split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST3|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
        split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
        split; [exact FRM2|].
        unfold dd_tick. rewrite d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
        split; [exact SCH|]. split; [rewrite m32_small by lia; lia|]. split; [rewrite m32_small by lia; lia|]. exact CFG. }
      { reflexivity. }
      { unfold WS. pose proof (Z.shiftl_nonneg 1 (Deflate.di_wb9 wb)). rewrite Z.shiftl_1_l.
        split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]. }
      { lia. }
      { unfold WS, HOOK_HDR, ZRepP.HOOK_HDR. rewrite Z.shiftl_1_l. assert (2 ^ Deflate.di_wb9 wb <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). lia. }
      { exact BRK2. }
      -- intros BW t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))))
          with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        eapply (AFTER_W None st2 m4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact BRK2.
        + exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + eapply rpres_rw_cells; [exact RP4| exact FR3| left; lia|].
          unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes; split; [right; exact Hb| lia]| left; lia].
          * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
        + exact I.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
      -- intros BW q st4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 A body
           BRK4 FRM4 HP4 SO4 HDR BODY AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))))
          with (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x200))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        eapply (AFTER_W (Some (q, A, body)) st4 m4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact BRK4.
        + rewrite SO4. exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + eapply rpres_rw_cells; [exact RP4| exact FR3| left; lia|].
          unfold ZdInitRawP.di_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
        + eapply rpres_rw_cells; [exact RP4| exact ZS3| |].
          * destruct PVB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; unfold ZdInitRawP.zs_st; simpl_sizes; split; [right; exact Hb| lia]| left; lia].
          * unfold ZdInitRawP.zs_st. simpl_sizes. intros a Ha. apply NHX. lia.
        + eapply rpres_rw_cells; [exact RP4| exact DS3| |].
          * right; right. exists (q0, A0, req_fa 1 5968). rewrite di_s1_size.
            cbn [blk_addr blk_size fst snd]. unfold req_fa. split; [left; reflexivity| lia].
          * rewrite di_s1_size. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. try unfold id in RA5; lia.
        + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
  Qed.

  

  Section Chains.
    Hypothesis KM : forall n, BrkKeep.brk_keeps (raw_malloc n).
    Hypothesis KF : forall p, BrkKeep.brk_keeps (raw_free p).

    Theorem init2_okE : ZdStmtDPE.deflateInit2_stmtPE ZdRepP.srep_def.
    Proof using CK KF KM ZAD ZAGE ZFR.
      pose proof init2_ok_nb as HN. unfold NbP.deflateInit2_stmtP_nb in HN. unfold ZdStmtDPE.deflateInit2_stmtPE. intros.
      eapply implM_mono; [eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free KM KF); [eapply HN; eassumption | assumption] |].
      intros [[os zr] d'] st' ms' [HP HB]. cbv beta iota in HP |- *. unfold BrkKeep.rtried in HB.
      destruct HP as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL
                      & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16 & Q17).
      exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL.
      repeat (split; [assumption|]); assumption.
    Qed.
  End Chains.
End Main.
