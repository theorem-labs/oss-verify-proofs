(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a FrameA ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import Callee6iaF ItRec6a GzipOutputCtxA GzipOutputArmsA InflA_ItBra InflHdSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputEn6aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_infwHPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHpA GzipUserTableBridge.
#[local] Set Keyed Unification.    
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma itcall_ia_pack : forall (v : icvA) (RNG : footprint) (Q : Prop)
    (P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate -> (word -> option byte) -> Prop),
  (Q -> forall st, itcall_ia v (P st) RNG) -> itcall_ia v (fun M => Q /\ exists st, P st M) RNG.
Proof.
  intros v RNG Q P H. unfold itcall_ia in *.
  intros w M R ty lo codes nx bits pb ra HM [HQ [st HPs]].
  pose proof (H HQ st w M R ty lo codes nx bits pb ra HM HPs) as K. clear H.
  repeat match goal with |- forall _ : _, _ => let x := fresh "x" in intros x; specialize (K x) end.
  cbv zeta in K |- *.
  destruct K as (R' & M' & K1 & K2 & K3 & K4 & K5 & K6 & K7).
  exists R', M'. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|]. split; [exact K5|].
  split; [exact (conj HQ (ex_intro _ st K6)) | exact K7].
Qed.
Section HPZm.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis ITF : itable_run6aF AHEAPa.
  Hypothesis FFIX : forall L0 RNG0 RNG1 st0 st1 LB0 (m m' : word -> option byte),
    AHEAPa L0 RNG0 st0 LB0 m -> AHEAPa L0 RNG1 st1 LB0 m' ->
    (forall a, ABase.al_fake L0 + 88 <= a < ABase.al_fake L0 + 97 -> m' (Mem.wa a) = m (Mem.wa a))
    /\ (forall c pos, 0 <= c < AFake_iface.FK_NCLS -> 0 <= pos < AFake_iface.fk_nframes c ->
          m' (Mem.wa (AFake_iface.fk_flag L0 c pos)) = m (Mem.wa (AFake_iface.fk_flag L0 c pos))).

  Theorem ITCZ : forall v RNG, ictxA v -> IAFP v RNG -> itcall_ia v (ZcHpA.HPZ AI v RNG) RNG.
  Proof using ITF FFIX.
    intros v RNG C FP. apply itcall_ia_pack. intros (CST & FPK & SCR & DJF & NFB & _ & _) st.
    exact (GzipUserTableBridge.itcall_ia_of_itableZ v C RNG FP AHEAPa ITF (ca_L v) st (ca_LB v) CST FPK SCR DJF NFB eq_refl eq_refl FFIX).
  Qed.
End HPZm.
End FXG.
