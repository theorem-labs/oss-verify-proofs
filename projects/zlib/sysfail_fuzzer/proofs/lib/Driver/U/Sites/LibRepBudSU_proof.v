(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader.
Import -(notations) GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require deflateSetDictionary_siteOSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepBud_r2.    

#[local] Abbreviation mem := (word -> option byte).

Section LibRepBudSU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Hypothesis SREP_DEF_R4Z_P : forall m L HA pv z ds, srep_def m L HA pv z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
    /\ -2^31 <= zs_data_type z < 2^31.
   
  Hypothesis SREP_DEF_RDI_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateSetDictionary_siteOSU.SREP_DEF_RDI_SU srep_def.
   
  Hypothesis BYX : forall (m : word -> option byte) (t : zt) (LA : list block) HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256) (match gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).

   
  Theorem LR_PSD_r2_proofSU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepBud_r2.LR_PSD_stmtSU
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf trep tfp)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP.
  Proof using SREP_DEF_R4Z_P SREP_DEF_RDI_P BYX.    
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepBud_r2.LR_PSD_stmtSU. intros F d s m [c MI].
    destruct MI as (LA & LBL & VA & REL & WF & ARC & SCR & RH & BRK & [HA LX] & _).
    intros i z ds Hs.
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|]. exfalso.
      rewrite nthN_nth, nth_overflow in Hs
        by (rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_h16 LX); exact H).
      discriminate Hs. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_rep LX (N.to_nat i) Hi) as SR.
    pose proof Hs as Hs'. rewrite nthN_nth in Hs'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.slot_rep in SR. rewrite Hs' in SR.
    destruct SR as (_ & _ & _ & SD).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA
                  (N.to_nat i) LX Hi) as ZOK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok in ZOK. rewrite Hs' in ZOK.
    destruct ZOK as (GZ & DH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_trep LX) as TR.
    pose proof (SREP_DEF_R4Z_P _ _ _ _ _ _ SD) as (R4Z & TI & TO & DT).
    pose proof (SREP_DEF_RDI_P _ _ _ _ _ _ SD) as RD.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.Pdef. split; [exact R4Z|].
    split; [exact RD|]. split; [exact TI|]. split; [exact TO|]. split; [exact DT|].
    split; [exact (proj1 DH)|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.hdrfacts. split.
    - intros NZ. destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction|]. exact (conj N1 (conj N2 XL)).
    - intros _. exact (BYX m (d_t d) LA HA (ds_gzhead ds) TR).
  Qed.
End LibRepBudSU.



Lemma hd_lookup_cases_SU : forall (l : list (Z * gz_header)) id, hd_lookup l id = gz_header_zero \/ In (id, hd_lookup l id) l.
Proof.
  induction l as [|[i h] r IH]; intros id; cbn; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|NE]; [right; left; reflexivity|].
  destruct (IH id) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Theorem BYX_trepSU : forall (m : word -> option byte) (t : zt) (LA : list block) HA g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) (match gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _).
  destruct (hd_lookup_cases_SU (zt_heads t) g) as [E|IN]; [rewrite E; cbn; constructor|].
  pose proof (proj1 (Forall_forall _ _) HR _ IN) as H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.head_rep in H. destruct H as (_ & _ & OB & _ & _).
  revert OB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.obuf_cells.
  destruct (gzh_extra (hd_lookup (zt_heads t) g)) as [l|]; [| intros _; constructor].
  intros (p & _ & _ & _ & _ & _ & _ & BY). exact BY.
Qed.

 
Theorem LR_PSD_r2_proofSU_zt {rc : runConstT} :
  forall srep_def srep_inf,
  (forall m L HA pv z ds, srep_def m L HA pv z ds ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
     /\ -2^31 <= zs_data_type z < 2^31) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateSetDictionary_siteOSU.SREP_DEF_RDI_SU srep_def ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepBud_r2.LR_PSD_stmtSU
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.tfp)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP.
Proof.
  intros srep_def srep_inf R4Z RDI.
  exact (LR_PSD_r2_proofSU srep_def srep_inf _ _ R4Z RDI BYX_trepSU).
Qed.



Theorem SREP_DEF_R4Z_zdSU : forall m L HA pv z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
    /\ -2^31 <= zs_data_type z < 2^31.
Proof.
  intros m L HA pv z ds SD.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz in SD.
  destruct SD as (ds' & _ & S0 & R4 & LEG & SYM & RD).
  destruct S0 as (S & p & gh & ZS & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  split; [| split; [exact TI| split; [exact TO| exact DT]]].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.dsk_ranges4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.dsk_legal,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.dsk_sym in *.
  tauto.
Qed.

 
Theorem SREP_DEF_RDI_zdSU :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.deflateSetDictionary_siteOSU.SREP_DEF_RDI_SU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def.
Proof.
  intros m L HA pv z ds SD.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def_hz in SD.
  destruct SD as (_ & _ & _ & _ & _ & _ & RD). exact RD.
Qed.

 
Theorem LR_PSD_okSU {rc : runConstT} : forall srep_inf,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepBud_r2.LR_PSD_stmtSU
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def srep_inf
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.tfp)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP.
Proof.
  intros srep_inf.
  exact (LR_PSD_r2_proofSU_zt _ srep_inf SREP_DEF_R4Z_zdSU SREP_DEF_RDI_zdSU).
Qed.
