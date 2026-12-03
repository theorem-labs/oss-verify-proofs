(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require deflateSetDictionary_siteOS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require LibRepNoWin13.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepBud_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section LibRepBudProofS.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Hypothesis SREP_DEF_R4Z_S : forall m L HA pv z ds, srep_def m L HA pv z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
    /\ -2^31 <= zs_data_type z < 2^31.
   
  Hypothesis SREP_DEF_RDI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateSetDictionary_siteOS.SREP_DEF_RDI_S srep_def.
   
  Hypothesis BYX : forall (m : word -> option byte) (t : zt) (LA : list block) HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256) (match gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP srep_def srep_inf trep tfp).

   
  Theorem LR_PSD_r2_proofS :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2.LR_PSD_stmtS LIBP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.hpP.
  Proof using rc srep_def srep_inf trep tfp SREP_DEF_R4Z_S SREP_DEF_RDI BYX.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2.LR_PSD_stmtS. intros F d s m [c MI].
    destruct MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & [HA LX] & _).
    intros i z ds Hs.
    assert (Hi : (N.to_nat i < 16)%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [H|H]; [exact H|]. exfalso.
      rewrite nthN_nth, nth_overflow in Hs by (rewrite (vw_h_len _ WF); exact H). discriminate Hs. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_slot_rep LX (N.to_nat i) Hi) as SR.
    pose proof Hs as Hs'. rewrite nthN_nth in Hs'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.slot_rep in SR. rewrite Hs' in SR.
    destruct SR as (_ & _ & _ & SD).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA
                  (N.to_nat i) LX Hi) as ZOK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.zt_slot_ok in ZOK. rewrite Hs' in ZOK.
    destruct ZOK as (GZ & DH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_trep LX) as TR.
    pose proof (SREP_DEF_R4Z_S _ _ _ _ _ _ SD) as (R4Z & TI & TO & DT).
    pose proof (SREP_DEF_RDI _ _ _ _ _ _ SD) as RD.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.Pdef. split; [exact R4Z|].
    split; [exact RD|]. split; [exact TI|]. split; [exact TO|]. split; [exact DT|].
    split; [exact (proj1 DH)|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BudKeepC.hdrfacts. split.
    - intros NZ. destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction|]. exact (conj N1 (conj N2 XL)).
    - intros _. exact (BYX m (d_t d) LA HA (ds_gzhead ds) TR).
  Qed.
End LibRepBudProofS.



Lemma hd_lookup_cases_S : forall (l : list (Z * gz_header)) id, hd_lookup l id = gz_header_zero \/ In (id, hd_lookup l id) l.
Proof.
  induction l as [|[i h] r IH]; intros id; cbn; [left; reflexivity|].
  destruct (Z.eqb_spec i id) as [->|NE]; [right; left; reflexivity|].
  destruct (IH id) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Theorem BYX_trepP : forall (m : word -> option byte) (t : zt) (LA : list block) HA g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) (match gzh_extra (hd_lookup (zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _).
  destruct (hd_lookup_cases_S (zt_heads t) g) as [E|IN]; [rewrite E; cbn; constructor|].
  pose proof (proj1 (Forall_forall _ _) HR _ IN) as H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.head_rep in H. destruct H as (_ & _ & OB & _ & _).
  revert OB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.obuf_cells.
  destruct (gzh_extra (hd_lookup (zt_heads t) g)) as [l|]; [| intros _; constructor].
  intros (p & _ & _ & _ & _ & _ & _ & BY). exact BY.
Qed.



Theorem LR_PSD_r2_proofS_zt {rc : runConstT} :
  forall srep_def srep_inf,
  (forall m L HA pv z ds, srep_def m L HA pv z ds ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
     /\ -2^31 <= zs_data_type z < 2^31) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.deflateSetDictionary_siteOS.SREP_DEF_RDI_S srep_def ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2.LR_PSD_stmtS
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP srep_def srep_inf
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.tfp)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.hpP.
Proof.
  intros srep_def srep_inf R4Z RDI.
  exact (LR_PSD_r2_proofS srep_def srep_inf _ _ R4Z RDI BYX_trepP).
Qed.



Theorem SREP_DEF_R4Z_zdP : forall m L HA pv z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def m L HA pv z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
    /\ -2^31 <= zs_data_type z < 2^31.
Proof.
  intros m L HA pv z ds SD.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def_hz in SD.
  destruct SD as (ds' & _ & S0 & R4 & LEG & SYM & RD).
  destruct S0 as (S & p & gh & ZS & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZRepP.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  split; [| split; [exact TI| split; [exact TO| exact DT]]].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiStmtU.rdi_r4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.dsk_ranges4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.dsk_legal,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.dsk_sym in *.
  tauto.
Qed.



Theorem LR_PSD_okP {rc : runConstT} : forall srep_inf,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepBud_r2.LR_PSD_stmtS
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def srep_inf
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.tfp)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.hpP.
Proof.
  intros srep_inf.
  exact (LR_PSD_r2_proofS_zt _ srep_inf SREP_DEF_R4Z_zdP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.LibRepNoWin13.srep_def_rdi_P).
Qed.
