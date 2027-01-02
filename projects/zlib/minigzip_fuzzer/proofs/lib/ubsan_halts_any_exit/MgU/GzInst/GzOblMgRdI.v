(** * MgU.GzInst.GzOblMgRdI — inflate at minigzip's UBSan image MU at the read instance, and the read tops with it
      plugged (       , H-ubsan U5 (a) (ii), 2026-11-04)

    [gu_inflate]: MgU/GzR/GzReadCallsG's [inflate_specN] at the instance ([gr_opsW vs], [gr_xs XInflate], [gaddr],
    pc-inflate's MU relation [IInstRUi.zriUI gaddr],        's MU world) from pc-inflate's GzI/IInflSpecU
    [inflate_spec_U_usegs] (the plain twin is GzInst/GzModelsRSW's [grW_inflate]).  IInflSpecU's twelve model-statement
    premises stay named premises here (pc-inflate: "U6's boundary list"): the six J6UM ones (FFOKc .. LL2C) and the six
    zmodel ones (DISPATCH .. ASKWB).  [gu_gzread_mu_i]: MgU/GzInst/GzOblMgRdT's [gu_gzread_mu] with INFL plugged, so
    what U6's [up_gzread] still takes is gz_error at MU (U2) and these twelve statements.  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzLawsW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require InflA_LenF InflA_Cl3 InflA_ClS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS IInstRUi IInflSpecU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import GzStackTableMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzOblMgRd GzOblMgRdT.
Import ListNotations.
Open Scope Z_scope.

Section InflU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzModelsRSW's [grW_pos] / [grW_sp47] and the client laws one by one, at MU. *)
Lemma gu_pos : forall c s m O sp tp lo, genvW c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of gaddr O).
Proof. intros c s m O sp tp lo [E _]. exact (g_owned_pos c (gclean s) m O sp tp lo E). Qed.
Lemma gu_sp47 : forall c s m O sp tp lo, genvW c s m O sp tp lo -> bv_unsigned sp <= 2 ^ 47.
Proof. intros c s m O sp tp lo [E _]. exact (g_sp47 c (gclean s) m O sp tp lo E). Qed.
Lemma gu_client_sep : law_client_sep gaddr genvW gclientW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.
Lemma gu_client_write : law_client_write usegs genvW gframeW gclientW.
Proof. destruct gW_env_laws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L). exact L. Qed.
Lemma gu_cframe : law_client_frame gframeW gclientW.
Proof. destruct gW_client_laws as (L & _). exact L. Qed.
Lemma gu_ckeep : law_client_keep gframeW gclientW.
Proof. destruct gW_client_laws as (_ & L & _). exact L. Qed.
Lemma gu_cstack : law_client_stack genvW gclientW.
Proof. destruct gW_client_laws as (_ & _ & L). exact L. Qed.

Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

(** pc-inflate's twelve model statements (IInflSpecU's Section R premises). *)
Hypothesis FFOKc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.ffok_stmt.
Hypothesis FASTOKc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.fastok_stmt.
Hypothesis CLPINVc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
Hypothesis CBC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
Hypothesis LL1C : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
Hypothesis LL2C : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll2c_stmt.
Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
Hypothesis ENTRYC : InflCallC.entryc_stmt.
Hypothesis PADC : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.Infl6C.padc14_stmt.
Hypothesis RCC : InflCallC.rcc_stmt.
Hypothesis POSTC : InflCallC.postc_stmt.
Hypothesis ASKWB : InflWb0.askwb_stmt.

Lemma gu_inflate : MgU.GzR.GzReadCallsG.inflate_specN usegs (gr_opsW vsnprintf) (gr_xs XInflate) gaddr
                     (IInstRUi.zriUI gaddr) gr_i_tin gr_i_tout gr_iblocks genvW gframeW gclientW.
Proof.
  eapply GzI.IInflSpecU.inflate_spec_U_usegs with (cstack_of := gr_csMg).
  all: first [ assumption | solve [intros; reflexivity]
             | exact gW_heap_below | exact gW_heap_img | exact gW_owned_align | exact gu_pos | exact gu_sp47
             | exact (gu_malloc vsnprintf) | exact (gu_fresh vsnprintf) | exact gu_mem_inv | exact gu_stk
             | exact gu_perm | exact gu_own_write | exact gu_push | exact gu_pop | exact gu_frame_trans
             | exact gu_frame_mono | exact gu_frame_above | exact gu_client_sep | exact gu_client_write
             | exact gu_cframe | exact gu_ckeep | exact gu_cstack | exact gW_client_sp | exact gW_lo_img
             | (apply Z.leb_le; vm_compute; reflexivity) ].
Qed.

(** U6's [up_gzread] at the MU table, with inflate plugged. *)
Definition gu_gzread_mu_i gf zrdX ZF ZK GZERR :=
  @gu_gzread_mu CE__ RN__ vsnprintf gf zrdX ZF ZK GZERR gu_inflate.

End InflU.
