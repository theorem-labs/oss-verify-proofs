(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CalleeKits6u DeflEarly6uE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef RefDeflatePost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdDeflTopU ZdDeflCallG0ZcUE ZdParamsNiHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU ZdRdiDeflStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module RU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.
Module TU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.
Module CE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflCallG0ZcUE.
Module PN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsNiHzU.
Module S1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.
Module S2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.
Module EE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflEarly6uE.
Module CK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.CalleeKits6u.
Module AD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.
Module TW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.
Module RDS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiDeflStmtU.
Module DQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.

#[local] Abbreviation mem := (word -> option byte).

Lemma gm_fst_b0U : forall gzh s zc f,
  fst (DeflateGz.deflate_gm gzh s zc f) = fst (DeflateGz.deflate_core_g gzh (set_strm s (DeflateState.cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold DeflateGz.deflate_gm. cbv zeta. destruct (DeflateGz.deflate_core_g gzh _ f); reflexivity. Qed.

Section BlockNi.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @EE.deflate_run6ugeE fx CK.ROM6u SAFEG.

 
Hypothesis DFACTS0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  RU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds -> DQ.DEQs ds ds' ->
  RU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  AD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
  exists ds'' : deflate_state, DQ.DEQs ds ds''
    /\ RU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds'' S p gh
    /\ TU.dfacts SAFEG (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.

 
Hypothesis RDI_DEFL : RDS.RDI_DEFLATE.

 
Theorem zd_block_niU : forall (trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop) (ni : Z),
  @PN.zd_block_ni_stmt rc AddrUS.f_zcalloc AddrUS.f_zcfree 0 trep ni (fun g => g = 0).
Proof using DFACTS0 DRG RDI_DEFL.
  intros trep ni. unfold PN.zd_block_ni_stmt.
  intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv outp out_cap z ds junk
         SR G0 TR MI ST STK SPA RA2 FRM SAP UR ATL PVI CUR OUT OC OIMG O0 OSP GB OAP SP63 PV63 OUT63 HD HNUL HF.
  cbv beta in G0.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z [] out_cap Z_BLOCK (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT (Forall_nil _) ltac:(reflexivity) OC
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) GB HD
              (fun NZ => False_ind _ (NZ G0)) (fun NZ => False_ind _ (NZ G0))) as RDQ.
  destruct (DFACTS0 m L HA t pv z ds ds0 S p gh [] out_cap Z_BLOCK SR DQ0 SA0 (Forall_nil _) ltac:(vm_compute; reflexivity) OC
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) GB HD G0)
    as (ds' & DQs & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
   
  assert (AV : cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
                                            (mkZCall [] out_cap z) Z_BLOCK))) = 0).
  { pose proof (TW.DEQs_f _ _ EQD) as F2.
    do 44 (destruct F2 as (_ & F2)). rewrite <- F2.
    rewrite gm_fst_b0U. destruct ZP as ((NI0 & AI0 & EIN) & _). cbn [zc_input] in EIN.
    rewrite RefDeflatePost.zlength_of_nat in EIN. cbn [length Z.of_nat] in EIN. lia. }
   
  set (inp := ni mod 2 ^ 64).
  assert (IB : 0 <= inp < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  assert (CUR' : S2.zs_cursors m pv inp 0 outp out_cap).
  { unfold S2.zs_cursors in *. unfold inp. rewrite Z_to_bv_mod64. exact CUR. }
  pose proof (CE.deflate_call_ok0zcE SAFEG CK.ROM6u TU.rom6x_of_clear DRG L HA
                (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) m F fc
                ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv Z_BLOCK inp outp out_cap z ds junk ds' S p gh
                DQs SA MI ST ltac:(unfold S1.ZD_STACK_U in STK; lia) RA2 FRM SAP UR ATL PVI CUR' OUT ltac:(lia)
                OIMG O0 OSP IB OAP SP63 PV63 OUT63 G0
                HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ) as RUN.
  eapply evt_mono; [exact RUN|].
  revert AV HD'.
  destruct (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] out_cap z) Z_BLOCK)
    as [ds1 zr]. cbn [fst]. intros AV HD' ms'.
  apply TU.zd_ret_mono. intros m' (A & B & C & D & E & G).
  assert (C0 : zr_consumed zr = 0) by lia.
  rewrite C0, Z.add_0_r, Z.sub_0_r in B.
  assert (B' : S2.zs_cursors m' pv ni 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))).
  { unfold S2.zs_cursors in *. unfold inp in B. rewrite Z_to_bv_mod64 in B. exact B. }
  exact (conj A (conj B' (conj C (conj E (conj G (conj AV HD')))))).
Qed.
End BlockNi.
