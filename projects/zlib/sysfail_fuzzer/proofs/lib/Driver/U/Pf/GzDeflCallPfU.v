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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CalleeKits6u DeflEarly6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiDeflStmtU ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzDeflCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdDeflTopU ZdDeflTop0ZcU ZdDeflNi0ZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtNiDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzDeflCallPfU.
  Context {rc : runConstT}.

   
  Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
  Hypothesis DRG : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState,
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflEarly6u.deflate_run6uge fx
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.CalleeKits6u.ROM6u SAFEG.
  Hypothesis DFACTS0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt)
      (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (gh : Z)
      (inb : list Z) (out_cap flush : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds' S p gh ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush
      = false ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
    exists ds'' : deflate_state, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds''
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds'' S p gh
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.dfacts SAFEG
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh
           (mkZCall inb out_cap z) flush.
  Hypothesis RDI_DEFL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiDeflStmtU.RDI_DEFLATE.

   
  Lemma gz_defrepC_zc0U : forall m L pv z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC m L pv z ds ->
    ds_gzhead ds = 0 ->
    exists HA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcRep0U.srep_def_zc0 m L HA pv z ds
               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
  Proof.
    intros m L pv z ds (HA & R) G0. exists HA. split; [split; [exact R| exact G0]|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_h,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz in R.
    destruct R as (ds' & _ & _ & _ & _ & _ & RD). exact RD.
  Qed.

  Theorem gz_deflate_stmtU_ok :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflCallSU.gz_deflate_stmtU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflCallSU.gz_deflate_stmtU.
    intros L m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo pv flush inp outp out_cap inb z ds junk
           GR DV G0 PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP FL NZ I0 ISP IAP OAP SP63 PV63 IN63 OUT63.
    destruct (gz_defrepC_zc0U m L pv z ds GR G0) as (HA & ZC & RD).
    assert (GB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad gz_header_zero ds (zlength inb)
                   out_cap flush = false)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false _ _ _ _ _ _ RD).
    assert (HD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP gz_header_zero ds)
      by exact (GzDinvFacts.HDRP_of_DI ds (proj1 DV)).
    assert (FL' : Z_NO_FLUSH <= flush <= Z_TREES) by (unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia).
    destruct inb as [|b inb'].
    - eapply evt_mono.
      { exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflNi0ZcU.deflate_stmtU_e_of0zc rc SAFEG DRG DFACTS0 RDI_DEFL
                 L HA [] DslZlibS.zt_init m F fc
                 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 lo pv flush inp outp out_cap [] z ds junk eq_refl ZC I PRE SAP UR ATL PVI CUR OUT OC OIMG O0 OSP FL' GB
                 I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD (fun NG => False_ind _ (NG G0)) (fun _ _ => I)). }
      intros ms'.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (ds_gzhead ds))
        with gz_header_zero.
      destruct (deflate_gm gz_header_zero ds (mkZCall [] out_cap z) flush) as [ds' zr].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.zd_ret_mono.
      intros m' (ZC' & CU' & OB' & RNG' & OL' & FB' & _).
      exact (conj (ex_intro _ HA (proj1 ZC')) (conj CU' (conj OB' (conj RNG' (conj OL' FB'))))).
    - eapply evt_mono.
      { exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTop0ZcU.deflate_stmtU_of0zc rc SAFEG DRG DFACTS0 RDI_DEFL
                 L HA [] DslZlibS.zt_init m F fc
                 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 lo pv flush inp outp out_cap (b :: inb') z ds junk ZC I PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP
                 FL' GB (NZ ltac:(discriminate)) ISP IAP OAP SP63 PV63 IN63 OUT63 HD (fun NG => False_ind _ (NG G0))
                 (fun _ _ => I)). }
      intros ms'.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (DslZlibS.zt_heads DslZlibS.zt_init) (ds_gzhead ds))
        with gz_header_zero.
      destruct (deflate_gm gz_header_zero ds (mkZCall (b :: inb') out_cap z) flush) as [ds' zr].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflTopU.zd_ret_mono.
      intros m' (ZC' & CU' & OB' & RNG' & OL' & FB' & _).
      exact (conj (ex_intro _ HA (proj1 ZC')) (conj CU' (conj OB' (conj RNG' (conj OL' FB'))))).
  Qed.
End GzDeflCallPfU.
