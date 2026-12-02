(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS F_memset.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdModelU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU ZdResetRawU ZdReset2RawU ZdParamsRawU ZdReset2U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdRepP ZdFrameP ZdUpdP ZdCellsP ZdParamsRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdReset2P.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInvHash DeflateParams DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.   From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdZbTopU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p DeflEarly6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflTopP ZdDeflCallG0ZcPE ZdParamsNiHzP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefDeflatePost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiDeflStmtU.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

#[local] Abbreviation mem := (word -> option byte).

 
Definition TREP0 (m : mem) (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) : Prop :=
  DslZlibS.zt_heads t = [] /\ (forall k a, 0 < k -> HA k = Some a -> False).

Lemma gm_fst_b0 : forall gzh s zc f,
  fst (DeflateGz.deflate_gm gzh s zc f) = fst (DeflateGz.deflate_core_g gzh (set_strm s (DeflateState.cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold DeflateGz.deflate_gm. cbv zeta. destruct (DeflateGz.deflate_core_g gzh _ f); reflexivity. Qed.

Lemma za0_zc : bv_unsigned (Z_to_bv 64 AddrPS.f_zcalloc) <> 0.
Proof. intros H. vm_compute in H. discriminate H. Qed.
Lemma zf0_zc : bv_unsigned (Z_to_bv 64 AddrPS.f_zcfree) <> 0.
Proof. intros H. vm_compute in H. discriminate H. Qed.

 
Lemma tbyx0 : forall (m : mem) t LA HA g, TREP0 m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).
Proof. intros m t LA HA g (E & _). rewrite E. cbn. constructor. Qed.

Section BlockNi.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6pE.deflate_run6pge fx CalleeKits6p.ROM6p SAFEG.

 
Hypothesis DFACTS0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepP.srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds -> ZdDeqU.DEQs ds ds' ->
  ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds''
    /\ ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts SAFEG (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z)
         flush.

 
Hypothesis RDI_DEFL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiDeflStmtU.RDI_DEFLATE.

 
Theorem zd_block_niP : forall ni : Z,
  forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      (srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m L HA pv z ds -> TREP0 m t LA HA ->
      mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + (ZdStmtDP.ZD_STACK_P - 48) <= bv_unsigned sp ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      ZdStmt2DP.stk_apart L pv ds lo sp ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
      ZdStmt2DP.zs_cursors m pv ni 0 outp out_cap ->
      rw_cells psegsS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZdStmtDP.ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      

      DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, GzHeader.gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> Z.land (GzHeader.gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      

      (forall m' : mem, munch (ZdStmt2DP.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
                              m m' -> TREP0 m' t LA HA) ->
      evt psegsS
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                        (mkZCall [] out_cap z) Z_BLOCK in
           ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             (ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
             (fun m' => (srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m' L HA pv (zr_strm zr) ds'
                        /\ ZdStmt2DP.zs_cursors m' pv ni 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                                 CB (Z.to_nat (out_cap - Prelim.zlength (zr_output zr))) junk'])
                        /\ Prelim.zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ cs_avail_in (ds_strm ds') = 0
                        /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 Z_BLOCK) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZdStmt2DP.P_DEFLATE) fc None m (seg_rom psegsS)).
Proof using DFACTS0 DRG RDI_DEFL.
  intros ni L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv outp out_cap z ds junk
         SR TR MI ST STK SPA RA2 FRM SAP UR ATL PVI CUR OUT OC OIMG O0 OSP GB OAP SP63 PV63 OUT63 HD HNUL HF.
  assert (ZL0 : zlength (@nil Z) = 0) by reflexivity.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
   
  assert (G0 : ds_gzhead ds = 0).
  { pose proof SA0 as SAg. destruct SAg as (_ & _ & _ & _ & _ & GZ & _). unfold gzh_addr in GZ.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_f ds ds0 DQ0) as F0.
    destruct F0 as (_ & _ & _ & _ & _ & EG & _).
    destruct TR as (_ & HA0).
    destruct (ds_gzhead ds0 =? 0) eqn:Z0.
    - apply Z.eqb_eq in Z0. lia.
    - destruct GZ as (P & HS0 & _). exfalso. exact (HA0 _ _ P HS0). }
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z [] out_cap Z_BLOCK (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT (Forall_nil _) ltac:(reflexivity) OC
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) GB HD
              (fun NZ => False_ind _ (NZ G0)) (fun NZ => False_ind _ (NZ G0))) as RDQ.
  destruct (DFACTS0 m L HA t pv z ds ds0 S p gh [] out_cap Z_BLOCK SR DQ0 SA0 (Forall_nil _) ltac:(vm_compute; reflexivity) OC
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) GB HD G0)
    as (ds' & DQ & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
   
  assert (AV : cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                            (mkZCall [] out_cap z) Z_BLOCK))) = 0).
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_f _ _ EQD) as F2.
    do 44 (destruct F2 as (_ & F2)). rewrite <- F2.
    rewrite gm_fst_b0. destruct ZP as ((NI0 & AI0 & EIN) & _). cbn [zc_input] in EIN. lia. }
   
  set (inp := ni mod 2 ^ 64).
  assert (IB : 0 <= inp < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  assert (CUR' : ZdStmt2DP.zs_cursors m pv inp (zlength (@nil Z)) outp out_cap).
  { unfold ZdStmt2DP.zs_cursors in *. unfold inp. rewrite Z_to_bv_mod64. exact CUR. }
  assert (BI : bytes_at psegsS m inp (Stdio.to_bytes [])).
  { assert (IB' : 0 <= inp <= 2 ^ 64) by lia. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_nil _ _ _ IB'). }
  eapply evt_mono.
  { exact (ZdDeflCallG0ZcPE.deflate_call_ok0zcP SAFEG CalleeKits6p.ROM6p ZdDeflTopP.rom6xp_of_clear DRG L HA
             (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) m F fc
             ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo pv Z_BLOCK inp outp out_cap [] z ds junk ds' S p gh
             DQ SA MI ST ltac:(unfold ZdStmtDP.ZD_STACK_P in STK; lia) RA2 FRM SAP UR ATL PVI CUR' BI OUT ltac:(lia)
             OIMG O0 OSP ZL0 IB OAP SP63 PV63 OUT63 G0
             HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ). }
  intros ms' H. revert H AV HD'.
  destruct (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] out_cap z) Z_BLOCK)
    as [ds1 zr]. cbv beta iota. cbn [fst].
  unfold ZdStmt2DP.zd_ret.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m'
          & EMS & FRM' & RCR & MU & WM & MI' & ST' & SD & CUR2 & OUT' & CONS & NOUT & BYT) AV HD'.
  assert (C0' : zr_consumed zr = 0) by lia.
  rewrite C0', ZL0 in CUR2. rewrite Z.add_0_r, Z.sub_0_r in CUR2.
  assert (CUR3 : ZdStmt2DP.zs_cursors m' pv ni 0 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))).
  { unfold ZdStmt2DP.zs_cursors in *. unfold inp in CUR2. rewrite Z_to_bv_mod64 in CUR2. exact CUR2. }
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
  split; [exact EMS|]. split; [exact FRM'|]. split; [exact RCR|]. split; [exact MU|]. split; [exact WM|].
  split; [exact MI'|]. split; [exact ST'|].
  split; [exact SD|]. split; [exact CUR3|]. split; [exact OUT'|]. split; [exact NOUT|]. split; [exact BYT|].
  split; [exact AV| exact HD'].
Qed.

 
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.

 
Theorem dpt_ni_zc : forall ni : Z,
  @ZdParamsNiHzP.deflateParams_stmtP_ni rc (ZdRepP.srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) TREP0 ni.
Proof using DFACTS0 DRG RDI_DEFL RDI_PSW.
  intros ni.
  exact (@ZdParamsNiHzP.deflateParams_stmtP_ni_ok_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 za0_zc zf0_zc (Z.le_refl 0)
           rc TREP0 ni (zd_block_niP ni) RDI_PSW tbyx0).
Qed.
End BlockNi.
