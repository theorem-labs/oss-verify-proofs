(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p DeflEarly6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiDeflStmtU ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP GzRepsC GzDeflCallS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdDeflTopP ZdDeflTop0ZcP ZdDeflNi0ZcP ZdLiftP ZdLiftKHzP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcRep0P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtNiDP ZdStmtKDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef TreeModel.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzDeflCallPf.
  Context {rc : runConstT}.

   
  Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
  Hypothesis DRG : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflEarly6p.deflate_run6pge fx
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.CalleeKits6p.ROM6p SAFEG.
  Hypothesis DFACTS0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt)
      (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (gh : Z)
      (inb : list Z) (out_cap flush : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds' S p gh ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush
      = false ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
    exists ds'' : deflate_state, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds''
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0 m L HA pv z ds'' S p gh
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdDeflTopP.dfacts SAFEG
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh
           (mkZCall inb out_cap z) flush.
  Hypothesis RDI_DEFL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiDeflStmtU.RDI_DEFLATE.

   
  Hypothesis RDIS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_apisU.
  Hypothesis DEQ_RESET : forall ds1 ds2 zc,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.dsizesP ds2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tree_lens ds2 ->
    (exists S p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.dsk_inv ds2 S p) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds1 ds2 ->
    snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs (fst (Api14.deflateReset14_m ds1 zc))
         (fst (Api14.deflateReset14_m ds2 zc)).
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32),
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkStmtDP.ck_libDP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkFP F fc).

   
  Lemma gz_defrepC_zc0 : forall m L pv z ds, GzRepsC.gz_defrepC m L pv z ds -> ds_gzhead ds = 0 ->
    exists HA, ZcRep0P.srep_def_zc0P m L HA pv z ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
  Proof.
    intros m L pv z ds (HA & R) G0. exists HA. split; [split; [exact R| exact G0]|].
    unfold ZdRepP.srep_def_h, ZdRepP.srep_def_hz in R. destruct R as (ds' & _ & _ & _ & _ & _ & RD). exact RD.
  Qed.

  Theorem gz_deflate_stmtP_ok : GzDeflCallS.gz_deflate_stmtP GzRepsC.gz_defrepC.
  Proof.
    unfold GzDeflCallS.gz_deflate_stmtP.
    intros L m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo pv flush inp outp out_cap inb z ds junk
           GR DV G0 PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP FL NZ I0 ISP IAP OAP SP63 PV63 IN63 OUT63.
    destruct (gz_defrepC_zc0 m L pv z ds GR G0) as (HA & ZC & RD).
    assert (GB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad gz_header_zero ds (zlength inb)
                   out_cap flush = false)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false _ _ _ _ _ _ RD).
    assert (HD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP gz_header_zero ds)
      by exact (GzDinvFacts.HDRP_of_DI ds (proj1 DV)).
    assert (FL' : Z_NO_FLUSH <= flush <= Z_TREES) by (unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia).
    destruct inb as [|b inb'].
    - eapply evt_mono.
      { exact (@ZdDeflNi0ZcP.deflate_stmtP_e_of0zc rc SAFEG DRG DFACTS0 RDI_DEFL L HA [] DslZlibS.zt_init m F fc
                 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 lo pv flush inp outp out_cap [] z ds junk eq_refl ZC I PRE SAP UR ATL PVI CUR OUT OC OIMG O0 OSP FL' GB
                 I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD (fun NG => False_ind _ (NG G0)) (fun _ _ => I)). }
      intros ms' P.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (ds_gzhead ds))
        with gz_header_zero in P.
      revert P. destruct (deflate_gm gz_header_zero ds (mkZCall [] out_cap z) flush) as [ds' zr]. intros P.
      eapply ZdLiftP.zd_ret_mono; [exact P|].
      intros m' (ZC' & CU' & OB' & RNG' & OL' & FB' & _).
      exact (conj (ex_intro _ HA (proj1 ZC')) (conj CU' (conj OB' (conj RNG' (conj OL' FB'))))).
    - eapply evt_mono.
      { exact (@ZdDeflTop0ZcP.deflate_stmtP_of0zc rc SAFEG DRG DFACTS0 RDI_DEFL L HA [] DslZlibS.zt_init m F fc
                 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 lo pv flush inp outp out_cap (b :: inb') z ds junk ZC I PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP
                 FL' GB (NZ ltac:(discriminate)) ISP IAP OAP SP63 PV63 IN63 OUT63 HD (fun NG => False_ind _ (NG G0))
                 (fun _ _ => I)). }
      intros ms' P.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (ds_gzhead ds))
        with gz_header_zero in P.
      revert P. destruct (deflate_gm gz_header_zero ds (mkZCall (b :: inb') out_cap z) flush) as [ds' zr]. intros P.
      eapply ZdLiftP.zd_ret_mono; [exact P|].
      intros m' (ZC' & CU' & OB' & RNG' & OL' & FB' & _).
      exact (conj (ex_intro _ HA (proj1 ZC')) (conj CU' (conj OB' (conj RNG' (conj OL' FB'))))).
  Qed.

  Theorem gz_deflateReset_stmtP_ok : GzDeflCallS.gz_deflateReset_stmtP GzRepsC.gz_defrepC.
  Proof.
    unfold GzDeflCallS.gz_deflateReset_stmtP.
    intros L m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo pv ni ai no ao z ds (HA & R) PRE SAP UR ATL PVI CUR.
    eapply evt_mono.
    { exact (@ZdLiftKHzP.deflateReset_stmtP_k_zc rc RDIS DEQ_RESET CK L HA m F fc
               ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv z ds ni ai no ao R PRE SAP UR ATL PVI CUR). }
    intros ms' P. revert P. destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [d1 r1]. intros P.
    eapply ZdLiftP.zd_ret_mono; [exact P|].
    intros m' (S' & CU'). exact (conj (ex_intro _ HA S') CU').
  Qed.
End GzDeflCallPf.
