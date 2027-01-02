(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.                                                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import BridgeKit RegsFull.                                     
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflRod6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICallS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEW ZiInflLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6Any.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6AnyW ICallS6W.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQWU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.                                 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
                                                                         
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
Local Ltac hidec H := let T := type of H in change (ZiInflProofHkUEW.hideP T) in H.
 
Local Ltac oa_cellP H := let O := fresh "OAx" in pose proof H as O; unfold ZiInflProofHkUEW.hideP in O;
  destruct O as (_ & OAa & OAb & _ & _); clear - OAa OAb; lia.



Lemma du_rclient_frame_rw {rc : runConstT} : forall lo sp a n,
  ATOP <= lo -> lo + 1024 <= sp -> 0 <= n -> a + n <= AddrUS.img_hi ->
  ExSmallIface.apart (sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA a n.
Proof.
  intros lo sp a n AL LS N0 OI. unfold ExSmallIface.apart, FlGen6u.FL_FRA.
  pose proof (@ATOP_lo rc) as AT. unfold ATOP_MIN in AT. right. lia.
Qed.



Lemma du_rclient_frame_W {rc : runConstT} : forall L lo sp a n (M : mem),
  (forall b, In b L -> blk_addr b + blk_size b <= ATOP) -> ATOP <= lo -> lo + 1024 <= sp -> 0 <= n ->
  RMalloc_iface.rclient_range L sp a n ->
  ((a + n <= AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (ZiStmtZcEQWU.zi_out_rw_ok a n /\ MemRel.mapped M a n)) ->
  ExSmallIface.apart (sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA a n.
Proof.
  intros L lo sp a n M HL AL LS N0 RC [OI|(RW & _)].
  - exact (ZiInflLiftU.du_rclient_frame L lo sp a n HL AL LS N0 RC OI).
  - unfold ZiStmtZcEQWU.zi_out_rw_ok in RW. apply (du_rclient_frame_rw lo sp a n AL LS N0). lia.
Qed.



Lemma out_place_apart : forall (M : mem) (outp out_cap : Z),
  ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp)
   \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped M outp out_cap)) ->
  (outp + out_cap <= AddrUS.img_lo \/ AddrUS.a___init_ssp_1 + 8 <= outp)
  /\ (outp + out_cap <= AddrUS.d_aef_ext \/ AddrUS.d_aef_ext_len + 8 <= outp)
  /\ (outp + out_cap <= AddrUS.d_builtin_tls + 36 \/ AddrUS.d_builtin_tls + 40 <= outp)
  /\ (outp + out_cap <= AddrUS.d___stack_chk_guard \/ AddrUS.d___stack_chk_guard + 8 <= outp)
  /\ (outp + out_cap <= AddrUS.d___libc \/ AddrUS.d___malloc_context + 928 <= outp).
Proof.
  intros M outp out_cap [OFF|(RW & _)]; [| unfold ZiStmtZcEQWU.zi_out_rw_ok in RW]; lia.
Qed.

Section ZiInflQ.
  Context {rc : runConstT}.
                                                                                                                      
                                                                                                                   
                                                  
  Context {hi : ZiStmtHkU.hook_inst} {HKOK : HookGU.HkOk hi}.
  Variable den_err : word -> word.                                                                   
  #[local] Abbreviation zaH := (ZRepU.hk_za (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation zfH := (ZRepU.hk_zf (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi)).
  Let HDR_lo : 0 <= hdrH <= 32 := proj1 HookGU.hk_hdr_ok.

  Lemma dp_rclient_frame_padQ : forall L lo sp a n,
    (forall b, In b L -> blk_addr b + blk_size b <= ATOP) -> ATOP <= lo -> lo + 1024 <= sp -> 0 <= n ->
    RMalloc_iface.rclient_range L sp a n -> (sp <= a -> sp + 4 <= a) ->
    ExSmallIface.apart (sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA (a - 4) (n + 4).
  Proof.
    intros L lo sp a n HL AL LS N0 RC HS. unfold ExSmallIface.apart, FlGen6u.FL_FRA.
    destruct RC as [R|[(R1 & R2 & _)|(b & Bin & B0 & B1)]].
    - left. specialize (HS R). lia.
    - pose proof (@ATOP_lo rc) as AT. try unfold ATOP_MIN in AT. right. lia.
    - right. pose proof (HL b Bin). lia.
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).
                                                                                                                             
                                                                  
    Hypothesis CBRK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
                      <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried.

                                                                                         
    Definition infl_goal : Prop :=
      implM psegsUS (zliftD raw_malloc raw_free (ZiStmtHkU.hi_req hi) G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           ZiInflProofHkUEW.zi_hook_postD den_err errv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog (ZiStmtHkU.hi_req hi) G0 (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> True)
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).

                                                                                                                    
                                                                                                                     
                                                                                                      
    Lemma infl_R_shape : forall (x : (inflate_state * ZRet) * GzHeader.gz_header) (R' : bvmap 5 word) (m' : mem),
      InflateHead.inflate_hm ivar_16 (hooksD (ZiStmtHkU.hi_req hi) G0) ist (mkZCall inb out_cap z) flush hd
        (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (x, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
      OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                   (@OP.mkst (OP.mkFP FR fc) R' (ret_pc ra) m' (seg_rom psegsUS)) ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         let '(ir, hd') := x in let '(ist', zr) := ir in
         ZiInflProofHkUEW.zi_hook_postD den_err errv [] (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
           (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
              /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m' L' HA pv (zr_strm zr) ist'
              /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                               (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
              /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                     CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
              /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
              /\ (0 <> 0 -> True)
              /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
           (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               FR (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
      infl_goal.
  Proof.
    intros x R' m' RUN MS' POST. unfold infl_goal, zliftD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. apply implM_getD'. cbv beta.
    rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
    apply implM_prefix'.
    eapply (evt_of_msteps_mkR psegsUS _ _ FR _ _ fc m m' (seg_rom psegsUS) R'); [apply rfull_mkR| exact MS'|].
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
    apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
    destruct x as [[ist' zr] hd']. exact (POST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER).
  Qed.

                                                                                    
  Section RPost.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).                                                                                      
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.                                                                   
    Hypothesis SAt : srep_inf_at_hz zaH zfH hdrH m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk].

    Local

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

                                                                                                    
    Lemma infl_regs_R : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                               x25 x26 x27 x28 x29 x30 x31 : word) (rcv : Z),
      let R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
      let R' := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                    x29 x30 x31 in
      getr R' 1 = ra -> getr R' 2 = sp -> getr R' 10 = Z_to_bv 64 rcv ->
      (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R' r = getr R0 r) ->
      x1 = ra /\ x2 = sp /\ x3 = gp /\ x4 = tp /\ x8 = s0 /\ x9 = s1 /\ x10 = Z_to_bv 64 rcv
      /\ x18 = s2 /\ x19 = s3 /\ x20 = s4 /\ x21 = s5 /\ x22 = s6 /\ x23 = s7 /\ x24 = s8 /\ x25 = s9 /\ x26 = s10 /\ x27 = s11.
    Proof.
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             rcv R0 R' E1 E2 E10 EK.
      split; [exact E1|]. split; [exact E2|].
      split; [exact (EK 3%bv ltac:(cbn; tauto))|]. split; [exact (EK 4%bv ltac:(cbn; tauto))|].
      split; [exact (EK 8%bv ltac:(cbn; tauto))|]. split; [exact (EK 9%bv ltac:(cbn; tauto))|]. split; [exact E10|].
      split; [exact (EK 18%bv ltac:(cbn; tauto))|]. split; [exact (EK 19%bv ltac:(cbn; tauto))|].
      split; [exact (EK 20%bv ltac:(cbn; tauto))|]. split; [exact (EK 21%bv ltac:(cbn; tauto))|].
      split; [exact (EK 22%bv ltac:(cbn; tauto))|]. split; [exact (EK 23%bv ltac:(cbn; tauto))|].
      split; [exact (EK 24%bv ltac:(cbn; tauto))|]. split; [exact (EK 25%bv ltac:(cbn; tauto))|].
      split; [exact (EK 26%bv ltac:(cbn; tauto))| exact (EK 27%bv ltac:(cbn; tauto))].
    Qed.

                                                                                            
    Lemma F_S : 0 < S /\ S mod 8 = 0 /\ (S + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= S) /\ S + 7176 <= 2^47.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE in *. lia.
    Qed.

                                                                                                                            
    Lemma infl_post_R_frame : forall (hdx : GzHeader.gz_header) (m' : mem) (WL : list (Z * Z)) (rcv : Z)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop),
      munch WL m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) -> -2^31 <= rcv < 2^31 ->
      RHEAP st (LB ++ LBL) m' ->
      (forall a, In a (map fst WL) -> True) ->
      aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) ->
      rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
      rpres (LB ++ LBL) (bv_unsigned sp) (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) m m' ->
      P m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [] ->
      ZiInflProofHkUEW.zi_hook_postD den_err errv [] (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegsUS)).
    Proof.
      intros hdx m' WL rcv t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' P MU WM MI' ST' RV HP' _ AEF' ERR' AUX' RP PP.
      open_pre.
      unfold ZiInflProofHkUEW.zi_hook_postD, ZiStmt2DUE.zi_hook_post_e.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact CBRK|]. split; [exact FRM|]. split; [exact RV|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split; [cbn [app]; exact HP'|]. split; [reflexivity|].
      split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split; [exact RP|].
      exact PP.
    Qed.

                                                                  
    Lemma rcr_write_ok : forall LB' A n k, rclient_range LB' (bv_unsigned sp) A n -> 0 <= k <= n -> ATOP <= bv_unsigned sp ->
      rclient_write_ok LB' (A, A + k).
    Proof.
      intros LB' A n k [H|[H|(b & Hb & H1 & H2)]] Hk AT; unfold rclient_write_ok; cbn [fst snd].
      - left. lia.
      - right; left. destruct H as (H1 & H2 & H3 & _ & H5 & H6). repeat split; lia.
      - right; right. exists b. split; [exact Hb| lia].
    Qed.

                                                                                                                             
    Lemma infl_heap_R : forall (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegsUS m m' ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' -> 0 <= nout <= out_cap ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      RHEAP st (LB ++ LBL) m'.
    Proof.
      intros m' nout MU WM PVR NO OUTR. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_app. split.
      - constructor; [left; cbn [fst]; lia|].
        constructor; [apply (rcr_write_ok (LB ++ LBL) pv ZSTRM_SIZE' 112); [| unfold ZSTRM_SIZE'; lia| lia]|].
        { exact PVR. }
        constructor; [apply (rcr_write_ok (LB ++ LBL) outp out_cap nout OUTR NO); lia|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd];
                      unfold IS_SIZE, ISLayout.isl_SIZE in *; lia]|].
        constructor.
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (bmap_In _ _ _ _ LBW) as INW.
        constructor; [| constructor].
        right; right. exists blkW. split; [apply in_or_app; right; exact INW| cbn [fst snd]; lia].
    Qed.

                                                                                                                       
                                                                                        
    Lemma infl_rpres_R : forall (hdx : GzHeader.gz_header) (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegsUS m m' -> 0 <= nout <= out_cap ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      rpres (LB ++ LBL) (bv_unsigned sp) (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) m m'.
    Proof.
      intros hdx m' nout MU WM NO ESB EWB. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_app. split.
      - constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; left; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; right; left; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left|]; [| constructor].
        exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE in *; lia].
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        constructor; [| constructor].
        left; cbn [fst snd]; intros a Ha; right; left. exists bw, blkW.
        split; [unfold inf_blks; rewrite <- EWB; cbn; tauto|]. split; [exact LBW| lia].
    Qed.

                                                                                                                    
                                                                                                                       
                                                         
    Lemma infl_image_R : forall (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegsUS m m' -> 0 <= nout <= out_cap ->
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv ->
      0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      pv + ZSTRM_SIZE' <= ab -> outp + out_cap <= ab ->                                                          
      aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegsUS m' RERRNO [C4 errv]
      /\ rauxv_ok m' ab /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp).
    Proof using HDR_lo PRE SAt.
      intros m' nout MU WM NO PVI PV0 (OP0 & OUI) PVAB OAB. open_pre. unfold ZSTRM_SIZE' in PVAB.
       
      pose proof (out_place_apart m outp out_cap OUI) as OAP. clear OUI. hidec OAP.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. unfold ZSTRM_SIZE' in PVI.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI.
       
      assert (DJ : forall A n, AddrUS.img_lo <= A -> A + n <= AddrUS.img_hi -> 0 <= n -> (A + n <= outp \/ outp + out_cap <= A) ->
                disjoint_from ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                               ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) A n).
      { intros A n H1 H2 H3 H4.
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app disjoint_from]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia. }
       
      assert (OFF : forall a, AddrUS.img_lo <= a < AddrUS.seg2_lo ->
                outside ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                         ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) a).
      { intros a Ha. pose proof OAP as OAx. unfold ZiInflProofHkUEW.hideP in OAx. destruct OAx as (OA_RO & _).
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia. }
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cellP OAP]]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cellP OAP]]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cellP OAP]]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| apply DJ; [lia| lia| lia| oa_cellP OAP]]. }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cellP OAP]]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]|].
      { assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBS))))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        unfold RAUXV_CELL, IS_SIZE, ISLayout.isl_SIZE in *.
        pose proof OAP as OAx. unfold ZiInflProofHkUEW.hideP in OAx. destruct OAx as (_ & _ & _ & _ & OA_LIBC).
        apply Forall_app. split.
        - repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - PVAB PVI OAB OA_LIBC NO ENS RS4 AA SI S47 AB SPAB OP0 PV0; lia]| lia]|]).
          apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
          destruct WBK as (blkW & LBW & EW & ENW). destruct (IWP W0) as (_ & _ & (WP0 & WI) & _).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBW))))
            as (RW1 & RW2 & RW3 & RW4 & RW5).
          constructor; [cbn [fst snd]; first [solve [clear - RW1 RW2 RW3 RW4 RW5 EW ENW WP0 WI AA AB; lia]| lia]| constructor]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI| exact MU|]; intros a Ha; apply OFF; lia|].
      apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM].
    Qed.

                                                                                                                 
    Lemma infl_out_cells : forall (m' : mem) (WL : list (Z * Z)) (out : list Z),
      munch WL m m' -> wmono psegsUS m m' -> (forall x, outp + zlength out <= x < outp + out_cap -> outside WL x) ->
      ExSmallIface.holds Segs6u.s6u_segs m' outp out -> 0 <= zlength out <= out_cap ->
      exists junk', rw_cells psegsUS m' outp [CB (length out) (to_bytes out); CB (Z.to_nat (out_cap - zlength out)) junk'].
    Proof.
      intros m' WL out MU WM DJ HO OL. unfold zlength in OL, DJ |- *.
      assert (EN : Z.to_nat out_cap = (length out + Z.to_nat (out_cap - Z.of_nat (length out)))%nat) by lia.
      pose proof OUT as OUT'. rewrite EN in OUT'.
      destruct (ZiInflProofHkUEW.rw_CB_split m outp _ _ junk OUT') as [R1 R2].
      exists (skipn (length out) junk).
      apply ZiInflProofHkUEW.rw_CB_join.
      - pose proof R1 as [_ W1]. cbn [cells_size csize Nat.add] in W1. rewrite Nat.add_0_r in W1.
        split; [split|].
        + cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
        + cbn [cells_bytes cbytes]. rewrite app_nil_r. pose proof W1 as (W0 & W2 & _).
          apply CellBridge.ov_bytes_at; [exact W0| unfold to_bytes; rewrite length_map; lia|].
          unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.ov_rdn. exact HO.
        + cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact (wr_at_transport psegsUS m m' outp _ W1 WM).
      - eapply ZiInflProofHkUEW.rw_cells_transport_out; [exact R2| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r.
        rewrite Z2Nat.id by lia. intros x Hx. apply DJ. lia.
    Qed.

                                                                                                                                                       
                                                                                                       
    Lemma infl_post_R_P : forall (hdx : GzHeader.gz_header) (m' : mem) (sJ ist' : inflate_state) (zr : ZRet),
      StoreOk.mem_grows m m' -> wmono psegsUS m m' ->
      FL_IREP m' (IP pv S W) sJ -> is_head sJ = 0 ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S zaH zfH ->
      MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 ->
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']) ->
      -4 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= out_cap -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (fun (m' : mem) (L' : N -> option block) (nb : list (N * (bptr * Z))) (fr : list N) =>
          fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
          /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m' L' HA pv (zr_strm zr) ist'
          /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
          /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                 CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
          /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
          /\ (0 <> 0 -> True)
          /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [].
    Proof.
      intros hdx m' sJ ist' zr MG WM IR H0 IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL SQ' RQJ EBL OUTC CR OL FB. cbv beta.
      destruct (ZiInflLiftU.du_srep_exit _ _ _ m m' _ HA pv z (zr_strm zr) sT sJ S W inp (zlength inb) outp out_cap
                  _ _ _ _ SAt CUR MG WM IR H0 IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL) as [SAt' CUR'].
      split; [reflexivity|]. split; [cbn [map app]; rewrite EBL; apply Permutation_refl|].
      split; [exists sJ; split; [exact (conj SQ' RQJ)| exists S, W, 0; exact SAt']|].
      split; [exact CUR'|]. split; [exact OUTC|]. split; [exact CR|]. split; [exact OL|].
      split; [intros N; exfalso; exact (N eq_refl)| exact FB].
    Qed.

                                                                                                                         
    Lemma infl_fm_R : forall (m' : mem) (nout : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m'
        ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ->
      0 < pv -> pv + 112 <= 2^64 -> 0 < outp -> 0 <= nout -> outp + nout < 2^64 ->
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' /\ wmono psegsUS m m'
      /\ StoreOk.mem_grows m m'.
    Proof.
      intros m' nout FM P0 P1 O0 N0 O1. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM) as [MU WM]. destruct FM as [_ MG].
      split; [| split; [exact WM| exact MG]].
      revert MU. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks. cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w].
      destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [map fst snd app].
      - rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU.
      - destruct (IWP W0) as (_ & ALW & (WP0 & WI) & W47). rewrite ALW in W47, WI |- *.
        pose proof (Z.pow_nonneg 2 (is_wbits sT) ltac:(lia)) as P2.
        rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU.
    Qed.

                                                                                                                        
                                                      
    Lemma infl_post_R : forall (hdx : GzHeader.gz_header) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                x25 x26 x27 x28 x29 x30 x31 : word) (m' : mem) (nout : Z) (sJ ist' : inflate_state) (zr : ZRet),
                                            
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m'
        ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 1 = ra ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 2 = sp ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 10 = Z_to_bv 64 (zr_rc zr) ->
      (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
         getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                   x29 x30 x31) r
         = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r) ->
      nout = zlength (zr_output zr) ->
      FL_IREP m' (IP pv S W) sJ -> is_head sJ = 0 ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + nout) (out_cap - nout)
                (zr_strm zr) S zaH zfH ->
      ExSmallIface.holds Segs6u.s6u_segs m' outp (zr_output zr) ->
      MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
                                                             
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
                     
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> -2^31 <= zr_rc zr < 2^31 ->
      -4 <= zr_consumed zr <= zlength inb -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
                                                                        
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      ZiInflProofHkUEW.zi_hook_postD den_err errv [] (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
           /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m' L' HA pv (zr_strm zr) ist'
           /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                            (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
           /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                  CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
           /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
           /\ (0 <> 0 -> True)
           /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (ret_pc ra) fc None m' (seg_rom psegsUS)).
    Proof.
      intros hdx x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             m' nout sJ ist' zr NO FM E1 E2 E10 EK EN IR H0 IZ HO DT RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL ESB EWB MSG Q1 Q2 Q3 Q4 RCV CR FB
             PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB.
      destruct (infl_regs_R x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  x28 x29 x30 x31 (zr_rc zr) E1 E2 E10 EK)
        as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
      pose proof OPL as (OP0 & OUI).
      pose proof PRE as (HP & _ & _ & _ & AUX & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      destruct (infl_fm_R m' nout FM PV0 ltac:(unfold ZSTRM_SIZE' in PVAB; lia) OP0 ltac:(lia) ltac:(lia)) as (MU & WM & MG).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IVT).
      destruct IVT as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
                                                        
      assert (OT : forall x, outp + zlength (zr_output zr) <= x < outp + out_cap ->
                outside ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                         ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) x).
      { intros x Hx. destruct (ODJ x ltac:(lia)) as [NS NB].
        assert (XS : ~ (S <= x < S + 7176)).
        { intros HS. apply NB. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE in *; lia]. }
        assert (XP : ~ (pv <= x < pv + 112)).
        { intros HX. apply NS. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
                                                                                                                          
                                           
        assert (XK : bv_unsigned sp <= x \/ x < bv_unsigned sp - 464).
        { destruct OUTR as [H|[H|(b & Hb & H1 & H2)]];
            [left; first [solve [clear - H Hx NO EN; lia]| lia]
            | right; first [solve [clear - H Hx ATL LOSP AL; try unfold ATOP_MIN in AL; lia]| lia]|].
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1 & B2 & B3 & B4 & B5).
          right; first [solve [clear - Hx H2 B3 B4 ATL LOSP AL; try unfold ATOP_MIN in AL; lia]| lia]. }
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside];
          [repeat split; first [solve [clear - Hx XS XP XK NO EN; lia]| lia]|].
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        assert (XW : ~ (W <= x < W + arr_len (is_window sT))).
        { intros HW. apply NB. exists bw, blkW.
          split; [unfold inf_blks; rewrite <- EWB; cbn; first [solve [clear - EBW; tauto]| tauto]|].
          split; [exact LBW| first [solve [clear - HW EW ENW HDR_lo; lia]| lia]]. }
        repeat split; first [solve [clear - Hx XS XP XK XW NO EN; lia]| lia]. }
      subst nout.
      destruct (infl_image_R m' (zlength (zr_output zr)) MU WM NO PVI PV0 OPL PVAB OAB) as (AEF' & ERR' & AUX' & MI' & ST').
      eapply (infl_post_R_frame hdx m' _ (zr_rc zr)); [exact MU| exact WM| exact MI'| exact ST'| exact RCV| | intros; exact I
             | exact AEF'| exact ERR'| exact AUX'| |].
      - exact (infl_heap_R m' (zlength (zr_output zr)) MU WM PVR NO OUTR).
      - exact (infl_rpres_R hdx m' (zlength (zr_output zr)) MU WM NO ESB EWB).
      - eapply (infl_post_R_P hdx m' sJ ist' zr MG WM IR H0 IZ DT MSG Q1 Q2 Q3 Q4 RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL); [| exact CR| lia| exact FB].
        eapply infl_out_cells; [exact MU| exact WM| exact OT| exact HO| exact NO].
    Qed.

                                                                                                        
                                                                                     
    Definition infl_JR (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      exists (regs' : bvmap 5 word) (m' : mem) (nout : Z),
         0 <= nout <= out_cap
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m'
              ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
         /\ OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                            (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegsUS))
         /\ getr regs' 10 = Z_to_bv 64 (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
         /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
         /\ FlGen6u.rkeep (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' FlGen6u.FL_KEEP
         /\ nout = zlength (zr_output (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ -4 <= zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))) <= zlength inb
         /\ FL_IREP m' (FlGen6u.IP pv S W) (fst (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush)))
         /\ izs_cells FL_MSGA m' pv
              (inp + zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              (zlength inb - zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              (outp + nout) (out_cap - nout)
              (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              S zaH zfH
         /\ ExSmallIface.holds Segs6u.s6u_segs m' outp
              (zr_output (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ (W = 0 <-> is_window_blk (fst (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))) = None)
         /\ MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4
              (zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))).

                                                                                                                     
                                                                                                                      
    Definition infl_JW (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m1
             ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
        /\ W = 0
        /\ OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrUS.f_updatewindow + 0x6c))) m1 (seg_rom psegsUS))
        /\ getr regs' 13 = Z_to_bv 64 zaH /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
        /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
        /\ getr regs' 3 = gp /\ getr regs' 4 = tp
        /\ ICall6.TWF (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
             zaH zfH sz m1.

                                                                                                      
    Definition infl_APX : Prop :=
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)).

                                                                                                                  
                                                                                                                     
                                                                                                               
    Lemma infl_R_core : forall (ans : option (Prog.blk * (Z -> Z))),
      (forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
         InflateIeq.SEQ s1 s2 ->
         snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
         /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
         /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
            = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl))))) ->
      InflateCarDef.CAR ist ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_JR ans ->
                              
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
                                                                           
      Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      infl_goal.
    Proof.
      intros ans SEQ16 CARi ASK JR MR INB N4 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB.
      unfold infl_JR in JR.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & _ & _ & _ & IVT).
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
      { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
        unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
        repeat split; try exact INB; lia. }
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      destruct (SEQ16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
      assert (ASKi : snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = None)
        by (rewrite <- EASK; exact ASK).
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmU.hm_noask_brel (ZiStmtHkU.hi_req hi) G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans G ASKi) as (x & RUN & BR & HT).
      destruct JR as (regs' & m' & nout & NO & FM & MS & E10 & E2 & E1 & EK & EN & CRJ & IR & IZ & HO & WIFF & DT).
                                                               
      pose proof (InflateCarInflate.car_p ivar_16 eq_refl ans sT (mkZCall inb out_cap z) flush CART ZC N4') as CARJ.
      pose proof (ZiInflHmU.inflate_p_ibw ivar_16 ans sT (mkZCall inb out_cap z) flush ASK) as IBJ.
      pose proof (ZiInflHmU.head0_p ivar_16 ans sT (mkZCall inb out_cap z) flush H0T) as H0J.
      set (pJ := HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) in *.
      set (pM := HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) in *.
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ EWBJ EWLJ.
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      eapply (infl_R_shape x regs' m' RUN).
      { replace (ret_pc ra) with (Z_to_bv 64 (bv_unsigned ra)); [exact MS|].
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAE & _).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        rewrite ERP. apply Z_to_bv_bv_unsigned. }
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
             x31 ER. subst regs'.
      destruct x as [[ist' zr] hd']. cbn [fst snd] in BR |- *.
      pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
      assert (EZ : snd (fst pJ) = zr).
      { rewrite (ZiInflHmU.zret_eq (snd (fst pM)) (snd (fst pJ)) ZEQ EDT). symmetry. exact BR4. }
      assert (H0M : is_head (fst (fst pM)) = 0).                           
      { apply ZiInflHmU.head0_p. rewrite <- H0T. destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
      pose proof (ZiInflHmU.brel_SEQ (ist', zr) (fst pM) (fst (fst pJ)) BR (HT H0M) SQR) as SQJ. cbn [fst] in SQJ.
      rewrite EZ in E10, EN, CRJ, IZ, HO, DT.
      cbv zeta in MR. rewrite <- BR4 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
      pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
      destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
      assert (E1' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 1 = ra) by (rewrite Z_to_bv_bv_unsigned in E1; exact E1).
      assert (E2' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 2 = sp) by (rewrite Z_to_bv_bv_unsigned in E2; exact E2).
      assert (EBL : inf_blks ist' = inf_blks ist).
      { unfold inf_blks. rewrite <- ESBq, <- EWBq, ESBJ, EWBJ, ESB0, EWB0. reflexivity. }
      assert (CRZ : -4 <= zr_consumed zr <= zlength inb) by lia.
                                                                                                                   
      assert (EK' : forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
                getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31) r
                = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r).
                                                                                              
      { intros r Hr. apply EK. unfold FL_KEEP. cbn [In] in Hr |- *. clear - Hr. tauto. }
                                                                                           
      pose proof (ZiKeepRq.noask_rqp ivar_16 ans (ist', zr) ist sT (mkZCall inb out_cap z) flush BR RQ) as RQJ.
      cbn [fst] in RQJ.
      exact (infl_post_R hd' x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
               x26 x27 x28 x29 x30 x31 m' nout (fst (fst pJ)) ist' zr NO FM E1' E2' E10 EK' EN IR H0J IZ HO DT
               (ZiInflCarU.isk_ranges_of_car _ CARJ) (ZiInflCarU.isk_inv_of_car _ sT S W CARJ IVT EWBJ EWLJ)
               ESBJ EWBJ EWLJ SQJ RQJ EBL ESB0 EWB0 MSG Q1 Q2 Q3 Q4 RCV CRZ FB PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB).
    Qed.

    Definition infl_JWQ (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m1
             ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
        /\ W = 0
        /\ OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrUS.f_updatewindow + 0x6c))) m1 (seg_rom psegsUS))
        /\ getr regs' 13 = Z_to_bv 64 zaH /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
        /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
        /\ getr regs' 3 = gp /\ getr regs' 4 = tp
        /\ ICall6Any.TWFQ (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
             zaH zfH sz m1.

                                                                                                                  
                                                                                                                      
                                                                                                                      
                                                                                          
    Lemma infl_L1Q :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
                 
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      (forall ans : option (Prog.blk * (Z -> Z)),
         snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None -> infl_JR ans)
      /\ (InflWb0.askwb_stmt -> forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
            snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some sz -> infl_JWQ sz)
      /\ infl_APX.
    Proof using CUR HDR_lo OUT PRE SAt SQ.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI.
      hidec HS.
      open_pre. unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as ATLO. try unfold ATOP_MIN in ATLO.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVAB.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & BK & WR & AP & IVT).
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      pose proof ZS as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13 & Z14 & Z15 & Z16 & Z17).
      assert (HLB : forall b, In b (LB ++ LBL) -> blk_addr b + blk_size b <= ATOP).
      { intros b Hb. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (_ & _ & _ & B4 & _). exact B4. }
      assert (HLB0 : forall b, In b LB -> blk_addr b + blk_size b <= ATOP) by (intros b Hb; apply HLB, in_or_app; left; exact Hb).
      assert (HL : forall b blk, bmap (d_blocks d) LBL b = Some blk -> RMalloc_iface.rblock_range (blk_addr blk) (blk_size blk)).
      { intros b blk Hb. exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Hb)))). }
                             
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      pose proof IVT as (S8 & (S0 & SI) & S47 & WIF & WP & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct BK as ((blkS & LBS & ES & ENS) & WBK).
      pose proof (HL _ _ LBS) as (RS1 & _ & RS3 & RS4 & _).
      assert (FBS : forall x, S <= x < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) x).
      { intros x Hx. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
                                                                                                                       
                            
        split; [rewrite <- ESB0; exact LBS| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in *;
                                             first [solve [clear - Hx ES ENS HDR_lo; lia]| lia]]. }
      assert (WIN : W <> 0 -> (forall x, W <= x < W + arr_len (is_window sT) -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) x)
                       /\ W + arr_len (is_window sT) <= ATOP /\ arr_len (is_window sT) = 2 ^ is_wbits sT /\ 0 < W).
      { intros W0. destruct (WP W0) as (Wb & WL & (Wp & WOI) & W47).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; apply W0; apply (proj2 WIF); first [reflexivity | exact EBW]].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (HL _ _ LBW) as (_ & _ & _ & RW4 & _).
        split; [| split; [first [solve [clear - RW4 EW ENW WL HDR_lo; lia]| lia]| split; [exact WL| exact Wp]]].
        intros x Hx. exists bw, blkW. split; [unfold inf_blks; rewrite <- EWB0; try rewrite EBW; cbn; right; left; reflexivity|].
        split; [exact LBW| first [solve [clear - Hx EW ENW HDR_lo; lia]| lia]]. }
                                                                                                                     
      assert (IMG : forall a k, In (a, k) [(bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA); (pv, 112);
                                           (inp - 4, zlength inb + 4)] ->
                                a + k <= FlGen6u.FL_RO_LO \/ FlGen6u.FL_IMG_TOP <= a).
      { intros a k Hin. unfold FlGen6u.FL_RO_LO, FlGen6u.FL_IMG_TOP, FlGen6u.FL_FRA in *. cbn [In] in Hin.
        destruct Hin as [Hk|[Hk|[Hk|[]]]]; injection Hk as <- <-;
          first [solve [clear - PVI INI LOSP ATLO SPAB AB ATL; lia]| lia]. }
       
      assert (IMGO : outp + out_cap <= FlGen6u.FL_RO_LO \/ FlGen6u.FL_IMG_TOP <= outp
                \/ ((AddrUS.a___init_ssp_1 + 8 <= outp /\ outp + out_cap <= AddrUS.img_hi
                  /\ (outp + out_cap <= AddrUS.d_aef_ext \/ AddrUS.d_aef_ext_len + 8 <= outp)
                  /\ (outp + out_cap <= AddrUS.d_builtin_tls + 36 \/ AddrUS.d_builtin_tls + 40 <= outp)
                  /\ (outp + out_cap <= AddrUS.d___stack_chk_guard \/ AddrUS.d___stack_chk_guard + 8 <= outp)
                  /\ (outp + out_cap <= AddrUS.d___libc \/ AddrUS.d___malloc_context + 928 <= outp))
                    /\ forall x : word, outp <= bv_unsigned x < outp + out_cap -> m x <> None)).
      { unfold FlGen6u.FL_RO_LO, FlGen6u.FL_IMG_TOP.
        destruct OUI as [[OFF|OFF]|(RW & MAPO)]; [left; exact OFF| right; left; exact OFF| right; right].
        split; [exact RW| exact MAPO]. }
      assert (INI' : inp - 4 + (zlength inb + 4) <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) by lia.
      pose proof AP as (AP1 & AP2). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in AP1, AP2.
      assert (AZS : ExSmallIface.apart pv 112 S 7176) by (unfold ExSmallIface.apart; lia).
      hidec PVI. hidec INI. hidec INI'. hidec OPL. hidec OUI. hidec IMGO. hidec SI. hidec AP1. hidec WIF. hidec WP. hidec E0.
                                                      
      assert (NB : 0 <= zlength inb) by (unfold zlength; lia).
      assert (AZI : ExSmallIface.apart pv 112 (inp - 4) (zlength inb + 4)).
      { apply ZiInflLiftU.apart_of_pt; [lia| lia|]. intros x Hx Hy. apply (proj1 (INDJ x ltac:(lia))). unfold fp_strm.
        change (Z.of_N SIZEOF_z_stream) with 112. lia. }
      assert (AIS : ExSmallIface.apart (inp - 4) (zlength inb + 4) S 7176).
      { apply ZiInflLiftU.apart_of_pt; [lia| lia|]. intros x Hx Hy. exact (proj2 (INDJ x ltac:(lia)) (FBS x Hy)). }
      assert (AIW : W <> 0 -> ExSmallIface.apart (inp - 4) (zlength inb + 4) W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (FW & _ & WL & _). rewrite <- WL.
        apply ZiInflLiftU.apart_of_pt; [lia| destruct (WP W0) as (Wb & _); pose proof (Z.pow_pos_nonneg 2 (is_wbits sT) ltac:(lia) ltac:(lia)); lia|].
        intros x Hx Hy. exact (proj2 (INDJ x ltac:(lia)) (FW x Hy)). }
      assert (AZO : ExSmallIface.apart pv 112 outp out_cap).
      { destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (X1 & _). unfold ZSTRM_SIZE' in X1. unfold ExSmallIface.apart. lia.
        - apply ZiInflLiftU.apart_of_pt; [lia| lia|]. intros x Hx Hy. apply (proj1 (ODJ x Hy)). unfold fp_strm.
          change (Z.of_N SIZEOF_z_stream) with 112. lia. }
      assert (AOI : ExSmallIface.apart outp out_cap (inp - 4) (zlength inb + 4)).
      { destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (_ & X2 & _). unfold ExSmallIface.apart. lia.
        - apply ZiInflLiftU.apart_of_pt; [lia| lia|]. intros x Hx Hy. exact (proj2 (proj2 (ODJ x Hx)) ltac:(lia)). }
      assert (AOS : ExSmallIface.apart outp out_cap S 7176).
      { destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (_ & _ & X3). unfold ExSmallIface.apart.
          destruct (Z_le_gt_dec outp S) as [L|L]; [left; lia|]. destruct (Z_le_gt_dec (S + 7176) outp) as [R|R]; [right; lia|].
          exfalso. apply X3. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in *; lia].
        - apply ZiInflLiftU.apart_of_pt; [lia| lia|]. intros x Hx Hy. exact (proj1 (proj2 (ODJ x Hx)) (FBS x Hy)). }
      assert (AOW : W <> 0 -> ExSmallIface.apart outp out_cap W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (FW & WT & WL & WP0). rewrite <- WL.
        destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (_ & _ & X3). unfold ExSmallIface.apart.
          destruct (Z_le_gt_dec outp W) as [L|L]; [left; lia|].
          destruct (Z_le_gt_dec (W + arr_len (is_window sT)) outp) as [R|R]; [right; lia|].
          exfalso. destruct (is_window_blk sT) as [bw|] eqn:EBW;
            [| apply W0; apply (proj2 WIF); first [reflexivity | exact EBW]].
          destruct WBK as (blkW & LBW & EW & ENW). apply X3. exists bw, blkW.
          split; [unfold inf_blks; rewrite <- EWB0; try rewrite EBW; cbn; right; left; reflexivity|].
          split; [exact LBW| lia].
        - apply ZiInflLiftU.apart_of_pt; [lia| destruct (WP W0) as (Wb & _); pose proof (Z.pow_pos_nonneg 2 (is_wbits sT) ltac:(lia) ltac:(lia)); lia|].
          intros x Hx Hy. exact (proj1 (proj2 (ODJ x Hx)) (FW x Hy)). }
                                                                                   
      assert (AFZ : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA pv 112)
        by exact (ZiInflLiftU.du_rclient_frame (LB ++ LBL) lo (bv_unsigned sp) pv 112 HLB ATL ltac:(lia) ltac:(lia) PVR PVI).
      assert (AFO : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA outp out_cap)
        by exact (du_rclient_frame_W (LB ++ LBL) lo (bv_unsigned sp) outp out_cap m HLB ATL ltac:(lia) ltac:(lia)
                    OUTR OUI).
      assert (AFI : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA (inp - 4) (zlength inb + 4))
        by exact (dp_rclient_frame_padQ (LB ++ LBL) lo (bv_unsigned sp)inp (zlength inb) HLB ATL ltac:(lia)
                    ltac:(lia) INR HS).
      assert (AFS : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA S 7176)
        by (unfold ExSmallIface.apart, FlGen6u.FL_FRA; unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in *; lia).
      assert (AFW : W <> 0 -> ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (_ & WT & WL & _). rewrite <- WL. unfold ExSmallIface.apart, FlGen6u.FL_FRA. lia. }
      assert (AZW : W <> 0 -> ExSmallIface.apart pv 112 W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (_ & _ & WL & _). rewrite <- WL. destruct (AP2 W0) as (X & _). exact X. }
      assert (ASW : W <> 0 -> ExSmallIface.apart S 7176 W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (_ & _ & WL & _). rewrite <- WL. destruct (AP2 W0) as (_ & X). exact X. }
      assert (APX : ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                       :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))).
      { unfold FlGen6u.iblocks, FlGen6u.FL_ISTATE_N. cbn [FlGen6u.ip_p FlGen6u.ip_w].
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [ExSmallIface.all_apart ExSmallIface.apart_from_all app].
        - repeat split; assumption.
        - pose proof (AFW W0). pose proof (AZW W0). pose proof (AOW W0). pose proof (AIW W0). pose proof (ASW W0).
          repeat split; assumption. }
                                      
      set (R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
      assert (G10 : getr R0 10 = Z_to_bv 64 (FlGen6u.ip_strm (FlGen6u.IP pv S W))) by reflexivity.
      assert (G11 : getr R0 11 = Z_to_bv 64 flush) by reflexivity.
      assert (G2 : getr R0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr R0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr R0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr R0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (RAk : FlGen6u.ra_ok (bv_unsigned ra)).
      { split; [pose proof (bv_unsigned_in_range 64 ra) as RR; change (bv_modulus 64) with (2 ^ 64) in RR; lia| exact RAE]. }
      assert (HZC : ATOP + FlGen6u.FL_FRA <= bv_unsigned sp) by (unfold FlGen6u.FL_FRA; lia).
      assert (HTOP : FlGen6u.FL_IMG_TOP <= ATOP) by (unfold FlGen6u.FL_IMG_TOP; lia).
      assert (BOK : FlGen6u.blocks_ok m ATOP (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))).
      { exact (ZiInflLiftU.du_blocks_ok hdrH _ sT m pv S W HL (proj2 HookGU.hk_hdr_ok)
                 (proj1 HDR_lo) (conj (ex_intro _ blkS (conj LBS (conj ES ENS))) WBK) WR IVT). }
      assert (IC : InflRod6.rod6_clear m) by exact (ZiInflLiftU.du_rod6 m MI URO).
      assert (STRM47 : FlGen6u.ip_strm (FlGen6u.IP pv S W) + 112 <= 2 ^ 47) by (cbn [FlGen6u.ip_strm]; lia).
      assert (INP0 : 4 < inp).
      { destruct INR as [H|[(H & _)|(b & Hb & H1 & H2)]]; [lia| lia|].
        destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B0 & B16 & _).
        apply Z.mod_divide in B16; [|lia]. destruct B16 as (k & Hk). lia. }
      assert (SOKf := ZiInflLiftU.du_sok_frame m lo (bv_unsigned sp) ST ltac:(lia)).
      assert (SOKz : store_ok Segs6u.s6u_segs m (Z_to_bv 64 pv) (Z.to_nat 112) = true).
      { destruct WR as (_ & _ & WRZ). exact (ZiInflLiftU.du_store_ok m pv 112 WRZ ltac:(lia)). }
      assert (SOKo := ZiInflLiftU.du_sok_out m outp out_cap junk OUT ltac:(lia)).
      assert (IR := ZiInflLiftU.du_fl_irep_at _ _ _ m _ HA pv z sT S W SAt H0T).
      assert (HLD := ZiInflLiftU.du_holds m inp inb INB).
                                                                                      
      destruct PAD as (pd & PADB & PADM).
      assert (HPAD := ZiInflLiftU.du_holds m (inp - 4) pd PADM).
      assert (ZSC := ZiInflLiftU.du_izs _ _ m pv S z inp (zlength inb) outp out_cap ZS CUR MSGC).
      assert (ZDT := ZiInflLiftU.zil_rw4 m _ _ Z7).
      assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
      { unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
        repeat split; try exact INBB; lia. }
      assert (MR : -1 <= zs_msg z <= 27).
      { destruct Z9 as (ma & ZM & _). revert ZM. unfold ZRepU.zmsgU.
        repeat (match goal with
                | |- (if (zs_msg z =? ?k) then _ else _) = _ -> _ =>
                    let Ek := fresh "Ek" in
                    destruct (Z.eqb_spec (zs_msg z) k) as [Ek|Ek]; [intros _; rewrite Ek; split; vm_compute; discriminate|];
                    cbv beta iota
                end).
                                                                          
        try (destruct ((10 <=? zs_msg z) && (zs_msg z <=? 27)) eqn:EL;
             [intros _; apply andb_prop in EL; destruct EL as [L1 L2]; apply Z.leb_le in L1, L2; clear - L1 L2; lia| cbv beta iota]).
        intros ZM; discriminate ZM. }
      pose proof (proj1 (InflateCarrier.CAR_UIc sT) CART) as (UT & _).
      assert (E : iset_head sT 0 = sT) by (rewrite <- H0T; apply InflateCarrier.iset_head_eta).
      rewrite E in UT.
      pose proof SQ as SQ1. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ1. destruct SQ1 as (EC1 & _).
      destruct LXi as [SYi|LXi].
      {                                                                  
        assert (SYT : is_mode sT = SYNC).
        { pose proof EC1 as EC2. unfold InflateIeq.icoreq in EC2.
          injection EC2 as EMD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _. rewrite EMD. exact SYi. }
        assert (SAFES : InflateInvC.UIc sT /\ InflateInvCall.zcall_ok (mkZCall inb out_cap z) /\ is_mode sT = SYNC
                        /\ - 1 <= zs_msg (zc_strm (mkZCall inb out_cap z)) <= 27 /\ 0 <= flush <= 6).
        { split; [exact UT|]. split; [exact ZC|]. split; [exact SYT|].
          split; [exact MR|]. unfold Z_NO_FLUSH, Z_TREES in FLR. lia. }
        split; [| split; [| exact APX]].
        - intros ans HASK. unfold infl_JR.
          exact (ICallS6W.inflate_fl_R_sync
                   R0 m (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                   zaH zfH
                   G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG IMGO
                   BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD pd HPAD PADB ZSC ZDT HookGU.hk_za_ok HookGU.hk_zf_ok SAFES
                   ans HASK).
        - intros _ ans sz HASK. exfalso.
          rewrite (ICallS6.inflate_p_sync ivar_16 ans sT (mkZCall inb out_cap z) flush SYT ltac:(cbn [zc_avail_out]; lia)) in HASK.
          cbn [snd] in HASK. discriminate HASK. }
      assert (SAFE : FL_ISAFE sT (mkZCall inb out_cap z) flush).
      { split; [exact UT|]. split; [exact ZC|]. split; [exact (ZiInflLiftU.LXS4_SEQ ist sT LXi EC1)|].
        split; [exact MR|]. unfold Z_NO_FLUSH, Z_TREES in FLR. lia. }
      split; [| split; [| exact APX]].
      - intros ans HASK. unfold infl_JR.
        pose proof (ICall6AnyW.inflate_fl_R (fx := OP.mkFP FR fc) FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                 R0 m (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                 zaH zfH
                 G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG IMGO
                 BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD pd HPAD PADB ZSC ZDT HookGU.hk_za_ok HookGU.hk_zf_ok SAFE
                 (proj1 (proj2 CART)) ans HASK) as X.
        cbv zeta in X. destruct X as (regs' & m' & nout & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
        exists regs', m', nout.
        split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|].
        split; [exact X6|]. split; [exact X7|]. split; [exact X8|].

        split; [split; [destruct X9 as (X9a & _); lia| exact (proj2 X9)]| exact X10].
      - intros ASKWB ans sz HASK. unfold infl_JWQ.
        exact (ICall6AnyW.inflate_fl_WQ (fx := OP.mkFP FR fc) FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC ASKWB
                 R0 m (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                 zaH zfH
                 G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG IMGO
                 BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD pd HPAD PADB ZSC ZDT HookGU.hk_za_ok HookGU.hk_zf_ok SAFE
                 (proj1 (proj2 CART)) ans sz HASK).
    Qed.

                                                          
    Lemma infl_L1_RQ :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      forall (ans : option (Prog.blk * (Z -> Z))),
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_JR ans.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ans CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK.
      exact (proj1 (infl_L1Q FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR
                      PVAB INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI) ans HASK).
    Qed.

                                                                                                                   
                                                                                                        
    Lemma infl_L1_WQ :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      LXS4 ist ->
      rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some sz ->
      infl_JWQ sz /\ infl_APX.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ans sz CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK.
      destruct (infl_L1Q FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR
                  PVAB INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB (or_intror LXi) MSGC E0 BI) as (_ & LW & APX).
      exact (conj (LW ASKWB ans sz HASK) APX).
    Qed.

                                                                                                                        
                                                                                                                         
                                   
                                                                               
    Lemma infl_RQ :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      (forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
         InflateIeq.SEQ s1 s2 ->
         snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
         /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
         /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
            = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl))))) ->
      forall (ans : option (Prog.blk * (Z -> Z))),
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      @ZiInflProofHkUEW.infl_goal rc hi den_err d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC SEQ16 ans CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI MR HASK.
      exact (infl_R_core ans SEQ16 CARi HASK
               (infl_L1_RQ FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ans CARi URO PV0 PVI PVR
                  PVAB INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK)
               MR INBB N4 PVI PV0 PVR PVAB OPL OUTR OCAP
               (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB).
    Qed.
  End RPost.
  End Case.
End ZiInflQ.
