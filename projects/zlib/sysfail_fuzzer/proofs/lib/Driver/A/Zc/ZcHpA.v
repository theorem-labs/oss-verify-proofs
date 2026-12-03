(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a FrameA ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import Callee6iaF ItRec6a InflCtx6a InflA_G4Sa InflA_ItBra InflHdSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwHPA.
#[local] Set Keyed Unification.    
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Definition fkin_lbZ (v : icvA) (a n : Z) : Prop :=
  forall x, a <= x < a + n ->
    ABase.in_fake (ca_LB v) x \/ (exists x', ABase.in_fake (ca_LB v) x' /\ x = shadow_of x').

 
Definition zpp_rngZ (v : icvA) (a n : Z) : Prop :=
  (ca_ZP v <= a /\ a + n <= ca_ZP v + 112) \/ (ca_P0 v <= a /\ a + n <= ca_P0 v + ca_NO v)
  \/ (shadow_of (ca_ZP v) <= a /\ a + n <= shadow_of (ca_ZP v) + Z.of_nat (nshz (ca_ZP v) 112))
  \/ (0 < ca_NO v /\ shadow_of (ca_P0 v) <= a /\ a + n <= shadow_of (ca_P0 v) + Z.of_nat (nshz (ca_P0 v) (ca_NO v))).



Definition ia_fkapartZ (v : icvA) (L : ABase.alayout) : Prop :=
  forall a n, (ia_rdn v a n \/ (fa_ofA (ca_sp v) <= a /\ a + n <= ca_sp v)
               \/ (a = ca_CSP v - IA_CSTK /\ n = IA_CSTK)
               \/ (a = shadow_of (ca_CSP v - IA_CSTK) /\ n = Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK))) ->
    disj_franges (fake_out L) a n \/ (zpp_rngZ v a n /\ fkin_lbZ v a n).

Lemma ia_fkapartZ_of : forall v L, ia_fkapart v L -> ia_fkapartZ v L.
Proof. intros v L H a n Hr. left. exact (H a n Hr). Qed.

Section HPZ.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).

   
  Definition hctxZ (v : icvA) (RNG : footprint) : Prop :=
    itb_cst (ca_L v) (ca_LB v) (ca_CSP v) (ca_S v) (getr (ca_R0 v) 4)
    /\ itb_fp (ca_L v) RNG
    /\ (forall x, in_franges (fake_out (ca_L v)) x -> ~ (ca_NF v + 56 <= x < ca_NF v + 64) -> in_franges (ca_SCR v) x)
    /\ ia_fkapartZ v (ca_L v)
    /\ ((forall a', ca_NF v <= a' < ca_NF v + IA_NFR -> ABase.in_fake (ca_LB v) a')
        \/ (disj_franges (fake_out (ca_L v)) (shadow_of (ca_NF v)) 8 /\ disj_franges (fake_out (ca_L v)) (ca_NF v) IA_NFR))
    /\ Forall (fun iv => fst iv < snd iv ->
                 AMalloc_iface.aclient_range CI (ca_LB v) (ATOP + 4096) (fst iv) (snd iv - fst iv)) (ia_mf_ivls v)
    /\ (forall x, in_franges (ca_SCR v) x -> in_franges (fake_out (ca_L v)) x).

   
  Definition HPZ (v : icvA) (RNG : footprint) (M : word -> option byte) : Prop :=
    hctxZ v RNG /\ exists st, itb_mem AHEAPa (ca_L v) RNG st (ca_LB v) (ca_CSP v) M.

  Lemma hctxZ_of : forall v RNG, A_infwHPA.hctxI AI v RNG -> hctxZ v RNG.
  Proof.
    intros v RNG (C1 & C2 & C3 & C4 & C5 & C6 & C7).
    refine (conj C1 (conj C2 (conj C3 (conj (ia_fkapartZ_of _ _ C4) (conj C5 (conj C6 C7)))))).
  Qed.

  Lemma HPZ_of : forall v RNG M, A_infwHPA.HPI AI v RNG M -> HPZ v RNG M.
  Proof. intros v RNG M (H & S). exact (conj (hctxZ_of v RNG H) S). Qed.
End HPZ.
End FXG.
