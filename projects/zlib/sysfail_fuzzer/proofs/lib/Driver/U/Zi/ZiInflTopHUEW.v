(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.                                                                
                                                                                                            
                                                                                                                       
                                                                                                                   
                                                                                                               
                                                                                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateCarDef InflateInvCall InflateIeqApi InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflMsgU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflRU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq16 InflateResultOk InflateIeqH InflateIeqHW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHUEW ZiInflRHUEW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGUE.                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6Bh.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

                                                                                        
Lemma ranges_apart_tail : forall x t, ZtRepU.ranges_apart (x :: t) -> ZtRepU.ranges_apart t.
Proof. intros x t H i j a b Hij Ha Hb. exact (H (S i) (S j) a b ltac:(congruence) Ha Hb). Qed.

Lemma apart_from_all_of : forall a na t,
  (forall j b, nth_error t j = Some b -> ExSmallIface.apart a na (fst b) (snd b)) -> ExSmallIface.apart_from_all a na t.
Proof.
  intros a na t. induction t as [|[b nb] t IH]; intros H; cbn [ExSmallIface.apart_from_all]; [exact I|].
  split; [exact (H 0%nat (b, nb) eq_refl)|]. apply IH. intros j c Hc. exact (H (S j) c Hc).
Qed.

Lemma all_apart_of_ranges : forall l, ZtRepU.ranges_apart l -> ExSmallIface.all_apart l.
Proof.
  induction l as [|[a na] t IH]; intros H; cbn [ExSmallIface.all_apart]; [exact I|]. split.
  - apply apart_from_all_of. intros j b Hb. exact (H 0%nat (S j) (a, na) b ltac:(discriminate) eq_refl Hb).
  - apply IH. exact (ranges_apart_tail _ _ H).
Qed.

                                                   
Lemma ask_head : forall ans s zc flush h,
  snd (HarnessFacts.inflate_p ivar_16 ans (iset_head s h) zc flush) = snd (HarnessFacts.inflate_p ivar_16 ans s zc flush).
Proof.
  intros ans s zc flush h. rewrite InflatePHead.inflate_p_head.
  destruct (HarnessFacts.inflate_p ivar_16 ans s zc flush) as [[s' z'] a]. reflexivity.
Qed.

Section ZiInflTopH.
  Context {rc : runConstT}.

                                                                                                   
  Lemma head_witness_h : forall (HA : Z -> option Z) ist sT hp h,
    hp <> 0 -> head_at HA ist hp -> is_head sT = is_head ist -> ZRepU.gzh_addr HA (is_head sT) h ->
    is_head ist <> 0 /\ HA (is_head ist) = Some hp /\ h = hp.
  Proof.
    intros HA ist sT hp h HP0 HAT EH GA. unfold head_at in HAT. unfold ZRepU.gzh_addr in GA. rewrite EH in GA.
    destruct (Z.eqb_spec (is_head ist) 0) as [E0|E0]; [exfalso; exact (HP0 HAT)|].
    destruct GA as (_ & GA1 & _). rewrite HAT in GA1. injection GA1 as E1.
    split; [exact E0|]. split; [exact HAT| exact (eq_sym E1)].
  Qed.

                                                                                  
  Lemma infl_R_hpUEW :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (hp : Z),
                                                         
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
                                                                                                           
      (forall s', InflateIeq.SEQ ist s' -> InflateIeqH.hlenq ist s') -> InflateIeqHW.IDISP_HL ivar_16 flush ->
                                               
      hp <> 0 ->
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
                                                                                                                             
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepU.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepU.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegsUS m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepU.hfp HA (is_head ist) hd a) /\ ~ HookU.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
                                                                                                   
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = None ->
      ZiInflRHUEW.infl_goal_hUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk hp
           FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC HLQ IDH HP0
           PRE CBRK SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0 LXi ASKi.
                                                
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
                                                            
    unfold ZiRepU.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    destruct (head_witness_h HA ist sT hp h HP0 HAT EHD (proj1 (proj2 SAt))) as (HI0 & HAH & Eh).
    subst h.
                                          
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgU.zmsgU_msg6 (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
                                                                                 
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = None)
      by (rewrite ask_head, EASK; exact ASKi).
                                                                                                    
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok None ist (mkZCall inb out_cap z) flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgU.zmsgU_msg6. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRU.zmsgU_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5 | exact FB]. }
                                                        
    pose proof (HR HP0) as HRh. pose proof (HF1 HI0) as HF. pose proof (HF2 HI0) as HH2.
    pose proof (all_apart_of_ranges _ (HF3 HI0)) as AA. pose proof (HF4 HI0) as HH3.
    assert (OHF : forall a, outp <= a < outp + out_cap -> ~ ZtHrepU.hfp HA (is_head ist) hd a)
      by (intros a Ha; exact (proj1 (proj2 (proj2 (proj2 (ODJ a Ha)))) HP0)).
    assert (ODJ3 : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact X3]]. }
                                                                                                   
    destruct (ZiInflProofHUEW.infl_L1h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ hp HP0 SAt
                CUR OUT FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ3 OAB LXi MSGC E0 BI
                HRh HAH HF HH2 AA HH3 OHF) as (LR & _ & _).
    pose proof (LR None HASK) as JR. unfold ZiInflProofHUEW.infl_JRh in JR. cbv zeta in JR.
    destruct JR as (hb & PX & PN & PC & regs' & m' & nout & sh & J).
    assert (JRN : ZiInflRHUEW.infl_JRhN m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    FR fc pv flush inp outp out_cap inb z hd hp sT S W hb None).
    { unfold ZiInflRHUEW.infl_JRhN. cbv zeta. exists regs', m', nout, sh.
      exact J. }                                                   
    exact (ZiInflRHUEW.infl_R_core_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp sT S W junk hb PRE CBRK SQ RQ HP0 SAt CUR OUT
             HRh HAH PX PN PC HH2 None IDH CARi (HLQ sT SQ) HI0 HASK JRN MR INBB N4 PVI PV0 PVR PVAB OPL OUTR OCAP
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB OHF).
  Qed.

                                                                                                                      
                           
  Lemma infl_D_hpUEW :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (hp sz : Z),
                                                                                                                       
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookGUE.zalloc_hook_denied_gE ZiStmtHkU.HI_FA (fun e => e) ->
                                                                                                           
      (forall s', InflateIeq.SEQ ist s' -> InflateIeqH.hlenq ist s') -> InflateIeqHW.IDISP_HL ivar_16 flush ->
                                               
      hp <> 0 ->
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
                                                                                                                             
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepU.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepU.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegsUS m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepU.hfp HA (is_head ist) hd a) /\ ~ HookU.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
                                                                                                          
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflRHUEW.infl_goal_hUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
           FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD HLQ IDH HP0
           PRE CBRK SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0 LXi ASKi AEB.
                                                
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
                                                            
    unfold ZiRepU.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    destruct (head_witness_h HA ist sT hp h HP0 HAT EHD (proj1 (proj2 SAt))) as (HI0 & HAH & Eh).
    subst h.
                                          
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgU.zmsgU_msg6 (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
                                                               
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite ask_head, EASK; exact ASKi).
                                                                                                                         
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgU.zmsgU_msg6. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRU.zmsgU_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4 | exact FB]. }
                                                        
    pose proof (HR HP0) as HRh. pose proof (HF1 HI0) as HF. pose proof (HF2 HI0) as HH2.
    pose proof (all_apart_of_ranges _ (HF3 HI0)) as AA. pose proof (HF4 HI0) as HH3.
    assert (OHF : forall a, outp <= a < outp + out_cap -> ~ ZtHrepU.hfp HA (is_head ist) hd a)
      by (intros a Ha; exact (proj1 (proj2 (proj2 (proj2 (ODJ a Ha)))) HP0)).
    assert (ODJ3 : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact X3]]. }
                                                                                                                      
    destruct (ZiInflProofHUEW.infl_L1h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ hp HP0 SAt
                CUR OUT FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ3 OAB LXi MSGC E0 BI
                HRh HAH HF HH2 AA HH3 OHF) as (_ & LW & _).
    pose proof (LW ASKWB None sz HASK) as JW. unfold ZiInflProofHUEW.infl_JWh in JW.
    destruct JW as (hb & PX & PN & PC & JWN).
    exact (ZiInflRHUEW.infl_D_core_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp sT S W junk hb PRE CBRK SQ RQ HP0 SAt OUT
             HRh HAH PX PN PC HH2 None sz ZAD IDH CARi (HLQ sT SQ) HI0 ZC N4G ASKi AEB JWN URO PVI PV0 PVR PVAB OPL OUTR OCAP
             INI INR (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.

                                                                                                                     
  Lemma inbh_narrow_ok : ZiInflRHUEW.inbh_narrow_stmt.
  Proof. exact (@ICall6Bh.inflate_fl_inbh). Qed.

                                                                                                                    
                                                                                                                 
  Lemma infl_G_hpUEW :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (hp sz : Z),
                                                                                                                      
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookGUE.zalloc_hook_granted_gE ZiStmtHkU.HI_FA ->
                                                                                                           
      (forall s', InflateIeq.SEQ ist s' -> InflateIeqH.hlenq ist s') -> InflateIeqHW.IDISP_HL ivar_16 flush ->
                                               
      hp <> 0 ->
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
                                                                                                                             
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepU.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepU.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegsUS m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepU.hfp HA (is_head ist) hd a) /\ ~ HookU.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
                                                                                                          
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      ZiInflRHUEW.infl_goal_hUEW d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
           FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG HLQ IDH HP0
           PRE CBRK SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0 LXi ASKi AEB.
                                                
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
                                                            
    unfold ZiRepU.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    destruct (head_witness_h HA ist sT hp h HP0 HAT EHD (proj1 (proj2 SAt))) as (HI0 & HAH & Eh).
    subst h.
                                          
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgU.zmsgU_msg6 (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
                                                               
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite ask_head, EASK; exact ASKi).
                                                                       
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgU.zmsgU_msg6. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRU.zmsgU_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5 | exact FB]. }
                                                        
    pose proof (HR HP0) as HRh. pose proof (HF1 HI0) as HF. pose proof (HF2 HI0) as HH2.
    pose proof (all_apart_of_ranges _ (HF3 HI0)) as AA. pose proof (HF4 HI0) as HH3.
    assert (OHF : forall a, outp <= a < outp + out_cap -> ~ ZtHrepU.hfp HA (is_head ist) hd a)
      by (intros a Ha; exact (proj1 (proj2 (proj2 (proj2 (ODJ a Ha)))) HP0)).
    assert (ODJ3 : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact X3]]. }
                                                                                                                      
    destruct (ZiInflProofHUEW.infl_L1h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ hp HP0 SAt
                CUR OUT FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ3 OAB LXi MSGC E0 BI
                HRh HAH HF HH2 AA HH3 OHF) as (_ & LW & APX).
    pose proof (LW ASKWB None sz HASK) as JW. unfold ZiInflProofHUEW.infl_JWh in JW.
    destruct JW as (hb & PX & PN & PC & JWN).
    exact (ZiInflRHUEW.infl_G_core_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp sT S W junk hb PRE CBRK SQ RQ HP0 SAt OUT
             HRh HAH PX PN PC HH2 None sz inbh_narrow_ok POSTC ZAG IDH CARi (HLQ sT SQ) HI0 ZC N4G ASKi AEB JWN APX URO PVI PV0 PVR PVAB OPL
             OUTR OCAP
             INI INR (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.
End ZiInflTopH.
