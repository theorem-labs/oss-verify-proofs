(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p DeflEarly6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflTop0ZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtNiDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflTopP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflCallG0ZcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcRep0P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiDeflStmtU.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module SN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtNiDP.

#[local] Abbreviation mem := (word -> option byte).

Section DeflNi0ZcP.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6p.deflate_run6pge fx CalleeKits6p.ROM6p SAFEG.

 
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

Theorem deflate_stmtP_e_of0zc : SN.deflate_stmtP_e ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).
Proof.
  unfold SN.deflate_stmtP_e.
  intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv flush inp outp out_cap inb z ds junk
         INB SR TR PRE SAP UR ATL PVI CUR OUT OC OIMG O0 OSP FL GB I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD HNUL HF.
   
  assert (IB : 0 <= inp <= 2^64).
  { match type of IN63 with _ + ?l < _ => assert (ZL : l = 0) by (rewrite INB; reflexivity); rewrite ZL in IN63 end.
    lia. }
  assert (BYR : Forall (fun b => 0 <= b < 256) inb) by (rewrite INB; constructor).
  destruct SR as (SR & G0).
  change (ZdRepP.srep_def_h HK_ZC m L HA pv z ds) with (ZdRepP.srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds)
    in SR.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  destruct PRE as (MI & ST & STK & _ & RA2 & FRM).
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z inb out_cap flush (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT BYR
                ltac:(rewrite INB; vm_compute; reflexivity) OC FL GB HD
                (fun NZ => False_ind _ (NZ G0)) (fun NZ => False_ind _ (NZ G0))) as RDQ.
  destruct (DFACTS0 m L HA t pv z ds ds0 S p gh inb out_cap flush SR DQ0 SA0 BYR ltac:(rewrite INB; vm_compute; reflexivity) OC FL GB HD G0)
    as (ds' & DQ & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
  pose proof (ZdDeflCallG0ZcP.deflate_call_ok0zcP SAFEG CalleeKits6p.ROM6p ZdDeflTopP.rom6xp_of_clear DRG L HA
                (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) m F fc
                ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv flush inp outp out_cap inb z ds junk ds' S p gh
                DQ SA MI ST ltac:(unfold ZdStmtDP.ZD_STACK_P in STK; lia) RA2 FRM SAP UR ATL PVI CUR
                ltac:(rewrite INB; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_nil _ _ _ IB)) OUT ltac:(lia)
                OIMG O0 OSP ltac:(lia) ltac:(right; rewrite INB; reflexivity) ISP IAP OAP SP63 PV63 IN63 OUT63 G0
                HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ) as RUN.
  eapply evt_mono; [exact RUN|].
  assert (G1 : ds_gzhead (fst (deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                          (mkZCall inb out_cap z) flush)) = 0)
    by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflTop0ZcU.gzhead_deflate_gm; exact G0).
  revert HD' G1. destruct (deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall inb out_cap z) flush)
    as [ds1 zr]. cbn [fst]. intros HD' G1 ms'.
  apply ZdDeflTopP.zd_ret_mono. intros m' (A & B & C & D & E & G).
  exact (conj (conj A G1) (conj B (conj C (conj D (conj E (conj G HD')))))).
Qed.

End DeflNi0ZcP.
