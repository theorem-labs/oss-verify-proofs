(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U6AdlerBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6xApi CalleeKits6u DeflEarly6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflCallGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiDeflStmtU.    
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

#[local] Abbreviation mem := (word -> option byte).



Definition dfacts (SAFEG : gz_header -> deflate_state -> Z -> Prop) (gzh : gz_header) (ds ds' : deflate_state) (gh : Z)
    (zc : ZCall) (flush : Z) : Prop :=
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call zc)) flush
  /\ snd (deflate_gm gzh ds zc flush) = snd (deflate_gm gzh ds' zc flush)
  /\ ZdDeqU.DEQs (fst (deflate_gm gzh ds zc flush)) (fst (deflate_gm gzh ds' zc flush))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)))
                                (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepU.dsk_ranges (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
   
  /\ (forall i, 0 <= i < ds_high_water (fst (deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_window (fst (deflate_gm gzh ds zc flush))) i < 256)
  /\ (forall i, ds_pending_out (fst (deflate_gm gzh ds zc flush)) <= i <
                ds_pending_out (fst (deflate_gm gzh ds zc flush)) + ds_pending (fst (deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc flush))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (deflate_gm gzh ds zc flush)) <= i <
                ds_lit_bufsize (fst (deflate_gm gzh ds zc flush)) + ds_sym_next (fst (deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc flush))) i < 256)
  /\ ZdDeflPostU.dinv_m (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepU.dsk_ranges4 (fst (deflate_gm gzh ds zc flush))
  /\ ZdRepU.dsk_legal (fst (deflate_gm gzh ds zc flush))
  /\ ZdRepU.dsk_sym (fst (deflate_gm gzh ds zc flush))
  /\ DeflateHdrpDef.HDRP gzh (fst (deflate_gm gzh ds zc flush)).

 
Lemma zd_ret_mono : forall (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (m : mem) (rcv : Z) (P Q : mem -> Prop) (ms' : machine_state),
  (forall m', P m' -> Q m') ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P ms' ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv Q ms'.
Proof.
  intros F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P Q ms' K H.
  unfold ZdStmt2DU.zd_ret in *.
  destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m'
                 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & HP).
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. exact (K m' HP).
Qed.



Lemma rom6x_of_clear : forall m : mem, RomRead.rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 -> CalleeKits6u.ROM6u m.
Proof.
  intros m IC i Hi. apply IC. rewrite unsigned_lit by lia. lia.
Qed.

Section DeflTop.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEG.



Hypothesis DFACTS : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh -> trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ dfacts SAFEG (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.

 
Hypothesis RDI_DEFL : ZdRdiDeflStmtU.RDI_DEFLATE.
 
Hypothesis BYXT : forall (m : word -> option byte) (t : DslZlibS.zt) (LA : list block) HA g, trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) (match gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).

Theorem deflate_stmtU_of : ZdStmt2DU.deflate_stmtU ZdRepU.srep_def trep.
Proof.
  unfold ZdStmt2DU.deflate_stmtU.
  intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv flush inp outp out_cap inb z ds junk
         SR TR PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP FL GB I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD HNUL HF.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  destruct PRE as (MI & ST & STK & _ & RA2 & FRM).
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).    
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).    
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z inb out_cap flush (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT BYR IL OC FL GB HD HNUL
                (fun _ => BYXT m t LA HA (ds_gzhead ds) TR)) as RDQ.
  destruct (DFACTS m L HA LA t pv z ds ds0 S p gh inb out_cap flush SR DQ0 SA0 TR BYR IL OC FL GB HD HNUL)
    as (ds' & DQ & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
  pose proof (ZdDeflCallGU.deflate_call_okg SAFEG CalleeKits6u.ROM6u rom6x_of_clear DRG L HA LA t (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) m F fc
                ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv flush inp outp out_cap inb z ds junk ds' S p gh
                DQ SA MI ST ltac:(unfold ZdStmtDU.ZD_STACK_U in STK; lia) RA2 FRM SAP UR ATL PVI CUR BI OUT ltac:(lia)
                OIMG O0 OSP ltac:(lia) (or_introl I0) ISP IAP OAP SP63 PV63 IN63 OUT63 eq_refl TR HF HNUL
                HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ) as RUN.
  eapply evt_mono; [exact RUN|].
  revert HD'. destruct (deflate_gm (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (mkZCall inb out_cap z) flush)
    as [ds1 zr]. cbn [fst]. intros HD' ms'.
  apply zd_ret_mono. intros m' (A & B & C & D & E & G).
  exact (conj A (conj B (conj C (conj D (conj E (conj G HD')))))).
Qed.

End DeflTop.
