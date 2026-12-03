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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflLiftU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi Require ZiInflHmU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflCarU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflRod6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePHead InflateInvC InflateInvApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6h InflHdS InflCtx6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflHdU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICallS6 ICallS6h.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
                                                                         
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.

                                                                          
Definition hideP (P : Prop) : Prop := P.
Local Ltac hidec H := let T := type of H in change (hideP T) in H.

                                                                                                                      
Lemma inf_loop_h_sync : forall iv fl w hd, is_mode (w_s w) = SYNC ->
  0 <= ic_avail_in (w_c w) -> 0 <= ic_avail_out (w_c w) ->
  snd (InflateHead.inf_loop_h iv fl (w, hd)) = (w, hd).
Proof.
  intros iv fl w hd HS H1 H2.
  assert (E : exists rc, InflateHead.dispatch_h iv fl (w, hd) = InflateHead.HRet rc (w, hd)).
  { eexists. unfold InflateHead.dispatch_h, InflateHead.hbind, InflateHead.hgs, InflateHead.hlift. cbv beta iota zeta.
    cbn [fst]. rewrite HS. cbv [SYNC HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC Z.eqb Pos.eqb].
    rewrite (ICallS6.dispatch_sync iv fl w HS). reflexivity. }
  destruct E as (rc & E).
  unfold InflateHead.inf_loop_h. rewrite iterZ_step by (cbn [fst]; lia). cbv beta. rewrite E. reflexivity.
Qed.

Section ZiInflH.
  Context {rc : runConstT}.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).

  Section RPostH.
    Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).                                                      
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Variables (hp : Z).                                                      
    Hypothesis HP0 : hp <> 0.
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W hp.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk].

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

    #[local] Abbreviation R0 := (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
    #[local] Abbreviation sJ0 := (iset_head sT 0).                                           
    #[local] Abbreviation zcI := (mkZCall inb out_cap z).

                                                          
    Definition hdout : GzHeader.gz_header :=
      snd (snd (InflateHead.inf_loop_h ivar_16 flush
                  (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp, hd))).

                                                                                                                       
                                                 
    Definition infl_JRh (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      let r := snd (fst (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush)) in
      exists hb : InflHdS.hbufs,
        ZtRepU.obuf_ptr HA (ZtRepU.hkey(is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdS.hb_x hb)
        /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey(is_head ist) 2) (GzHeader.gzh_name hd) (InflHdS.hb_n hb)
        /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey(is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdS.hb_c hb)
        /\ exists (regs' : bvmap 5 word) (m' : mem) (nout : Z) (sh : inflate_state),
           InflateHmBridge.brel (sh, r) (fst (fst (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush)), r)
           /\ 0 <= nout <= out_cap
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m'
                (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                    :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sJ0))) ++ ICall6h.hregs6 hp hb hdout)                              
           /\ OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) R0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                              (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegsUS))
           /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
           /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
           /\ FlGen6u.rkeep R0 regs' FlGen6u.FL_KEEP
           /\ (nout = zlength (zr_output r) /\ -4 <= zr_consumed r <= zlength inb
               /\ FL_IREP m' (FlGen6u.IP pv S W) (iset_head sh hp)
               /\ izs_cells FL_MSGA m' pv (inp + zr_consumed r) (zlength inb - zr_consumed r) (outp + nout) (out_cap - nout)
                    (zr_strm r) S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook
               /\ ExSmallIface.holds Segs6u.s6u_segs m' outp (zr_output r)
               /\ (W = 0 <-> is_window_blk sh = None)
               /\ MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm r)))
           /\ InflHdS.hrep6 m' hp hb hdout /\ ZiHdKept.hrel hd hdout
                                                                                              
           /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
                (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp, hd))))).

                                                                                                  
    Definition infl_JWh (sz : Z) : Prop :=
      exists hb : InflHdS.hbufs,
        ZtRepU.obuf_ptr HA (ZtRepU.hkey(is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdS.hb_x hb)
        /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey(is_head ist) 2) (GzHeader.gzh_name hd) (InflHdS.hb_n hb)
        /\ ZtRepU.obuf_ptr HA (ZtRepU.hkey(is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdS.hb_c hb)
        /\ exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
           0 <= nout <= out_cap
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m1
                (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                    :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sJ0))) ++ ICall6h.hregs6 hp hb hdout)                              
           /\ (W = 0
               /\ OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) R0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                                  (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrUS.f_updatewindow + 0x6c))) m1 (seg_rom psegsUS))
               /\ getr regs' 13 = Z_to_bv 64 AddrUS.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
               /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
               /\ getr regs' 3 = gp /\ getr regs' 4 = tp
               /\ ICall6h.TWFH R0 regs' (FlGen6u.IP pv S W) inp outp sJ0 zcI flush
                    AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook sz m1 hp hb hd).

    Lemma infl_L1h :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegsUS m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) ->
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
                                                                                                                
      ZtHrepU.hrep m HA (is_head ist) hd -> HA (is_head ist) = Some hp -> ZiHdKept.hfit hd ->
      (forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
         rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r)
         /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      ExSmallIface.all_apart (ZtRepU.head_ranges HA (is_head ist, hd)) ->
      (forall a, ZtHrepU.hfp HA (is_head ist) hd a ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepU.hfp HA (is_head ist) hd a) ->
      (forall ans : option (Prog.blk * (Z -> Z)),
         snd (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush) = None -> infl_JRh ans)
      /\ (InflWb0.askwb_stmt -> forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
            snd (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush) = Some sz -> infl_JWh sz)
      /\ ZiInflProofU.infl_APX sp pv inp outp out_cap inb sT S W.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HR HAH HF HH2 AA HH3 OHF.
      open_pre. unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as ATLO. try unfold ATOP_MIN in ATLO.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVAB.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & BK & WR & AP & IVT).
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      pose proof ZS as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13 & Z14 & Z15 & Z16 & Z17).
      assert (HLB : forall b, In b (LB ++ LBL) -> blk_addr b + blk_size b <= ATOP).
      { intros b Hb. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (_ & _ & _ & B4 & _). exact B4. }
      assert (HLB0 : forall b, In b LB -> blk_addr b + blk_size b <= ATOP) by (intros b Hb; apply HLB, in_or_app; left; exact Hb).
      assert (HL : forall b blk, bmap (d_blocks d) LBL b = Some blk -> RMalloc_iface.rblock_range (blk_addr blk) (blk_size blk)).
      { intros b blk Hb. exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Hb)))). }
                             
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
                                                                                                                          
                   
      pose proof IVT as (_ & (S0 & SI) & S47 & WIF & WP & _). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct BK as ((blkS & LBS & ES & ENS) & WBK).
      pose proof (HL _ _ LBS) as (RS1 & _ & RS3 & RS4 & _).
                                                                                                                      
                          
      assert (FBS : forall x, S <= x < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) x).
      { intros x Hx. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB0; exact LBS| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *;
                                             first [solve [clear - Hx ES ENS; lia]| lia]]. }
      assert (WIN : W <> 0 -> (forall x, W <= x < W + arr_len (is_window sT) -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) x)
                       /\ W + arr_len (is_window sT) <= ATOP /\ arr_len (is_window sT) = 2 ^ is_wbits sT /\ 0 < W).
      { intros W0. destruct (WP W0) as (Wb & WL & (Wp & WOI) & W47).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; apply W0; apply (proj2 WIF); first [reflexivity | exact EBW]].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (HL _ _ LBW) as (_ & _ & _ & RW4 & _).
        split; [| unfold HookU.HOOK_HDR in *; split; [first [solve [clear - RW4 EW ENW WL; lia]| lia]| split; [exact WL| exact Wp]]].
        intros x Hx. exists bw, blkW. split; [unfold inf_blks; rewrite <- EWB0; try rewrite EBW; cbn; right; left; reflexivity|].
        split; [exact LBW| unfold HookU.HOOK_HDR in *; first [solve [clear - Hx EW ENW; lia]| lia]]. }
                                                                                                                     
      assert (IMG : forall a k, In (a, k) [(bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA); (pv, 112); (outp, out_cap);
                                           (inp - 4, zlength inb + 4)] ->
                                a + k <= FlGen6u.FL_RO_LO \/ FlGen6u.FL_IMG_TOP <= a).
      { intros a k Hin. unfold FlGen6u.FL_RO_LO, FlGen6u.FL_IMG_TOP, FlGen6u.FL_FRA in *. cbn [In] in Hin.
                                                                                                            
        destruct Hin as [Hk|[Hk|[Hk|[Hk|[]]]]]; injection Hk as <- <-;
          first [solve [clear - PVI OUI INI LOSP ATLO ATL SPAB AB; lia]| lia]. }
      assert (INI' : inp - 4 + (zlength inb + 4) <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) by lia.
      pose proof AP as (AP1 & AP2). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in AP1, AP2.
      assert (AZS : ExSmallIface.apart pv 112 S 7176) by (unfold ExSmallIface.apart; lia).
      hidec PVI. hidec INI. hidec INI'. hidec OPL. hidec OUI. hidec SI. hidec AP1. hidec WIF. hidec WP. hidec E0.
                                                      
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
          split; [rewrite <- ESB0; exact LBS| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *; lia].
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
          split; [exact LBW| unfold HookU.HOOK_HDR in *; lia].
        - apply ZiInflLiftU.apart_of_pt; [lia| destruct (WP W0) as (Wb & _); pose proof (Z.pow_pos_nonneg 2 (is_wbits sT) ltac:(lia) ltac:(lia)); lia|].
          intros x Hx Hy. exact (proj1 (proj2 (ODJ x Hx)) (FW x Hy)). }
                                                                                   
      assert (AFZ : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA pv 112)
        by exact (ZiInflLiftU.du_rclient_frame (LB ++ LBL) lo (bv_unsigned sp) pv 112 HLB ATL ltac:(lia) ltac:(lia) PVR PVI).
      assert (AFO : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA outp out_cap)
        by exact (ZiInflLiftU.du_rclient_frame (LB ++ LBL) lo (bv_unsigned sp) outp out_cap HLB ATL ltac:(lia) ltac:(lia)
                    OUTR OUI).
      assert (AFI : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA (inp - 4) (zlength inb + 4))
        by exact (ZiInflLiftU.du_rclient_frame (LB ++ LBL) lo (bv_unsigned sp) (inp - 4) (zlength inb + 4) HLB ATL ltac:(lia)
                    ltac:(lia) INR INI').
      assert (AFS : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA S 7176)
        by (unfold ExSmallIface.apart, FlGen6u.FL_FRA; unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *; lia).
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
      { exact (ZiInflLiftU.du_blocks_ok HookU.HOOK_HDR _ sT m pv S W HL ltac:(unfold HookU.HOOK_HDR; reflexivity)
                 ltac:(unfold HookU.HOOK_HDR; lia) (conj (ex_intro _ blkS (conj LBS (conj ES ENS))) WBK) WR IVT). }
      assert (IC : InflRod6.rod6_clear m) by exact (ZiInflLiftU.du_rod6 m MI URO).
      assert (STRM47 : FlGen6u.ip_strm (FlGen6u.IP pv S W) + 112 <= 2 ^ 47) by (cbn [FlGen6u.ip_strm]; lia).
      assert (INP0 : 4 < inp).
      { destruct INR as [H|[(H & _)|(b & Hb & H1 & H2)]]; [lia| lia|].
        destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B0 & _). lia. }
      assert (SOKf := ZiInflLiftU.du_sok_frame m lo (bv_unsigned sp) ST ltac:(lia)).
      assert (SOKz : store_ok Segs6u.s6u_segs m (Z_to_bv 64 pv) (Z.to_nat 112) = true).
      { destruct WR as (_ & _ & WRZ). exact (ZiInflLiftU.du_store_ok m pv 112 WRZ ltac:(lia)). }
      assert (SOKo := ZiInflLiftU.du_sok_out m outp out_cap junk OUT ltac:(lia)).
      assert (IR : FL_IREP m (FlGen6u.IP pv S W) (iset_head sJ0 hp))
        by exact (ZiInflHdU.du_fl_irep_h _ _ _ m _ HA pv z sT S W hp SAt).
      assert (HLD := ZiInflLiftU.du_holds m inp inb INB).
      assert (HPAD := ZiInflLiftU.du_holds m (inp - 4) [0; 0; 0; 0] PAD).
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
      pose proof SQ as SQ1. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ1. destruct SQ1 as (EC1 & _).
      assert (WN0 : W = 0 -> arr_len (is_window sT) = 0).
      { intros W0. pose proof UT as ((_ & _ & WS) & _). unfold hideP in WIF.
        assert (WB0 : is_window_blk sJ0 = None) by exact (proj1 WIF W0). rewrite WB0 in WS. exact (proj1 WS). }
                                                                                          
      assert (H2' : forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
                wr_at psegsUS m (fst r) (snd r) /\ (fst r + snd r <= AddrUS.img_lo \/ AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab)
        by (intros r Hr; destruct (HH2 r Hr) as (_ & X1 & X2 & X3); exact (conj X1 (conj X2 X3))).
      destruct (ZiInflHdU.du_hrep6 m HA (is_head ist) hp hd ab HR HAH H2' AB) as (hb & HREP & FPI & PX & PN & PC).
      assert (HCTX : InflHdS.hctx6 (ICall6h.cvFh R0 (FlGen6u.IP pv S W) sJ0 zcI flush (bv_unsigned sp) inp outp
                                      AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook hp) hb hd).
      { apply (ZiInflHdU.du_hctx6 _ HA (is_head ist) hp hd hb);
          [reflexivity| exact HAH| exact PX| exact PN| exact PC| exact AA| exact HF|].
        intros x Hx. pose proof (FPI x Hx) as Hf. destruct (HH3 x Hf) as (HNS & HNB & HNI).
        pose proof Hf as (r & Hr & Hxr). destruct (HH2 r Hr) as (RC & _ & RO & _).
        assert (AFr : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA (fst r) (snd r))
          by exact (ZiInflLiftU.du_rclient_frame LB lo (bv_unsigned sp) (fst r) (snd r) HLB0 ATL ltac:(lia) ltac:(lia) RC RO).
        unfold ExSmallIface.apart, FlGen6u.FL_FRA in AFr.
        unfold ICall6h.cvFh.
        cbn [InflCtx6.cv_sp InflCtx6.cv_S InflCtx6.cv_ZP InflCtx6.cv_I0 InflCtx6.cv_NI InflCtx6.cv_P0 InflCtx6.cv_NO
             InflCtx6.cv_WB InflCtx6.cv_WN FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w zc_input zc_avail_out].
        change (is_window (iset_head sT 0)) with (is_window sT).
        unfold InflCtx6.INF_FRAME, InflCtx6.INF_SCRATCH.
                                                                                                                   
        split; [first [solve [clear - AFr Hxr; lia]| lia]|].
        split; [intros Hs; exact (HNB (FBS x Hs))|].
        split; [intros Hz; apply HNS; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        split; [try unfold ZIface.zlength in HNI |- *; try unfold Prelim.zlength in HNI |- *; lia|].
        split; [intros Ho; exact (OHF x Ho Hf)|].
        intros Hw. destruct (Z.eq_dec W 0) as [W0|W0].
        - rewrite (WN0 W0) in Hw. lia.
        - destruct (WIN W0) as (FW & _ & _ & _). exact (HNB (FW x Hw)). }
                                                                                                                        
                                               
      destruct LXi as [SYi|LXi].
      { assert (SYT : is_mode sJ0 = SYNC).
        { change (is_mode sJ0) with (is_mode sT). pose proof EC1 as EC2. unfold InflateIeq.icoreq in EC2.
          injection EC2 as EMD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _. rewrite EMD. exact SYi. }
        assert (SAFES : InflateInvC.UIc sJ0 /\ InflateInvCall.zcall_ok zcI /\ is_mode sJ0 = SYNC
                        /\ - 1 <= zs_msg (zc_strm zcI) <= 27 /\ 0 <= flush <= 6).
        { split; [exact UT|]. split; [exact ZC|]. split; [exact SYT|].
          split; [exact MR|]. unfold Z_NO_FLUSH, Z_TREES in FLR. lia. }
        assert (ESY : InflateInvApi.s_entryM sJ0 = sJ0) by (unfold InflateInvApi.s_entryM; rewrite SYT; reflexivity).
        assert (EH : hdout = hd /\ fst (snd (InflateHead.inf_loop_h ivar_16 flush
                       (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp, hd)))
                     = InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp).
        { unfold hdout. rewrite inf_loop_h_sync; [split; reflexivity| | |];
            unfold InflatePHead.whd, InflateInvC.wpad, InflateInvApi.W1M;
            cbn [w_s w_c ic_avail_in ic_avail_out icset_next_in icset_input icall_of_zcall zc_input zc_avail_out];
            [rewrite ESY; exact SYT| try unfold ZIface.zlength; try unfold Prelim.zlength; lia| lia]. }
        destruct EH as (EH1 & EH2).
        split; [| split; [| exact APX]].
        - intros ans HASK. unfold infl_JRh. cbv zeta. exists hb. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
          pose proof (@ICallS6h.inflate_fl_R_synch (OP.mkFP FR fc) R0 m (FlGen6u.IP pv S W) sJ0 zcI flush (bv_unsigned sp)
                        (bv_unsigned ra) inp outp ATOP AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook hp
                        G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG
                        BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT))))
                        HLD HPAD ZSC ZDT ltac:(lia) ltac:(lia) SAFES ans HASK) as X.
          cbv zeta in X. destruct X as (regs' & m' & nout & NO' & FM & MS & X10 & X2 & X1 & XK & XP & XH).
          exists regs', m', nout, (fst (fst (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush))).
          rewrite EH1, EH2.
          split; [apply InflateHmBridge.brel_refl|]. split; [exact NO'|].
          split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod_weaken; [| exact FM];
                  intros a Ha; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.outside_app in Ha; exact (proj1 Ha)|].
          split; [exact MS|]. split; [exact X10|]. split; [exact X2|]. split; [exact X1|]. split; [exact XK|].
          split; [exact XP|].
          split; [exact (XH hb hd HCTX HREP)|]. split; [apply ZiHdKept.hrel_refl|].
                                                                                                       
          rewrite (ICallS6.inflate_p_sync ivar_16 ans sJ0 zcI flush SYT ltac:(cbn [zc_avail_out]; lia)).
          unfold InflatePHead.whd, InflateInvC.wpad, InflateInvApi.W1M. cbn [fst w_s]. rewrite ESY. reflexivity.
        - intros _ ans sz HASK. exfalso.
          rewrite (ICallS6.inflate_p_sync ivar_16 ans sJ0 zcI flush SYT ltac:(cbn [zc_avail_out]; lia)) in HASK.
          cbn [snd] in HASK. discriminate HASK. }
                                                                                                                   
      assert (SAFE : FL_ISAFE sJ0 zcI flush).
      { split; [exact UT|]. split; [exact ZC|]. split; [exact (ZiInflLiftU.LXS4_SEQ ist sT LXi EC1)|].
        split; [exact MR|]. unfold Z_NO_FLUSH, Z_TREES in FLR. lia. }
      split; [| split; [| exact APX]].
      - intros ans HASK. unfold infl_JRh. exists hb. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
        exact (ICall6h.inflate_fl_Rh FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC POSTC
                 R0 m (FlGen6u.IP pv S W) sJ0 zcI flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                 AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook hp hb hd
                 G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG
                 BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD HPAD ZSC ZDT ltac:(lia) ltac:(lia) SAFE
                 HP0 HCTX HF HREP (proj1 (proj2 CART)) ans HASK).
      - intros ASKWB ans sz HASK. unfold infl_JWh. exists hb. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
        exact (ICall6h.inflate_fl_Wh FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC ASKWB
                 R0 m (FlGen6u.IP pv S W) sJ0 zcI flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                 AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook hp hb hd
                 G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG
                 BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD HPAD ZSC ZDT ltac:(lia) ltac:(lia) SAFE
                 HP0 HCTX HF HREP (proj1 (proj2 CART)) ans sz HASK).
    Qed.
  End RPostH.
  End Case.
End ZiInflH.
