(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateSource.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputEntryA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputArmsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTemporaryFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputLlLibA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputLlR6aA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTabR1aA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTabR2aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6A Require Import IvA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputClR11aA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma disp_TABLE : forall flush w, is_mode (w_s w) = TABLE -> dispatch ivar_16 flush w = arm_TABLE ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Section Arm.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
    ictxA v -> HP v RNG M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HP v RNG M'.
  Hypothesis ITC : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> itcall_ia v (HP v RNG) RNG.
  

  Hypothesis CLH : GzipOutputTableInputA.with_frame CODELENS HP.

  Theorem arm_TABLE_HC : GzipOutputTableInputA.at_dispatch TABLE HP.
  Proof using HP_mf ITC CLH.
    intros v RNG w R M input C FP Hm HE PI HPM.
    destruct w as [s c r]. cbn [w_s] in Hm.
     
    pose proof (proj1 (proj2 input)) as N4. change (4 <= ir_next r) in N4.
    pose proof (fun p0 p1 M1 M2 H MF H0 H1 => HP_mf v RNG p0 p1 M1 M2 C H MF H0 H1) as HPmf.
    destruct HE as (HM & HX & (HF & HV & _) & C504 & _).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    rewrite (disp_TABLE (ca_flush v) (mkW s c r) Hm).
    pose proof (RGA_of_pinvc v _ PI N4) as RG.
    destruct (tab_nb v C RNG FP s c r R M HM HF HV RG)
      as (R1 & r1 & [(HN & MS1 & HE1) | (HN & MS1 & LR1)] & Ep & Eo & Er & Ei & El).
    - iv16; rewrite (arm_TABLE_run (ca_flush v) s c r r1 HN). cbv zeta.
      destruct ((286 <? is_nlen (tb_s s (ir_hold r1))) || (30 <? is_ndist (tb_s s (ir_hold r1)))) eqn:Hc.
      + destruct (tab_badR v C RNG FP (HP v RNG) HPmf s c r r1 R1 M HM HX PI Hm HPM HE1 Ep Eo Er Ei Hc)
          as (R2 & M2 & MS2 & POST & HP2).
        exists R2, M2, (pca_arm BAD).
        split; [rewrite <- itab_A_eq; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [exact POST | exact HP2].
      + destruct (tab_okR v C RNG FP (HP v RNG) HPmf s c r r1 R1 M HM HX C504 PI Hm HPM HN HE1 Ep Eo Er Ei Hc)
          as (R2 & M2 & MS2 & HMn2 & HX2 & HF2 & HV2 & PI2 & HP2 & MF2).
        destruct (arm_LENLENS_X HP HP_mf ITC CLH v RNG (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c
                    (cdrop (cdrop (cdrop r1 5) 5) 4) R2 M2 (GzipInflateSource.need _ _ _ _ _ _ _ _ PI input HN) C FP eq_refl HMn2 HX2 HF2 HV2 PI2 HP2)
          as (R3 & M3 & pc3 & MS3 & POST3 & HP3).
        exists R3, M3, pc3.
        split; [rewrite <- itab_A_eq;
                exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [| exact HP3].
        refine (arm_postA_chain v (mkW s c r)
                  (mkW (iset_mode (iset_have (tb_s s (ir_hold r1)) 0) LENLENS) c (cdrop (cdrop (cdrop r1 5) 5) 4))
                  M M2 _ R3 M3 pc3 _ _ POST3).
        * cbn [w_s]. split; [reflexivity | split; reflexivity].
        * cbn [w_r]. replace (ir_put (cdrop (cdrop (cdrop r1 5) 5) 4)) with (ir_put r) by (cbn; congruence).
          exact (MFRAMEA_of0 v _ _ _ _ MF2).
    - iv16; rewrite (arm_TABLE_leave (ca_flush v) s c r _ HN).
      exists R1, M, pca_leave.
      split; [rewrite <- itab_A_eq; exact MS1|].
      split; [| exact HPM].
      cbn [arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
      unfold loop_postA.
      split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM C504) Ep Eo Er))|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [apply sbA_refl | exact LR1].
  Qed.
End Arm.



Theorem arm_TABLE_H (HP : icvA -> footprint -> (word -> option byte) -> Prop)
  (HP_mf : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
     ictxA v -> HP v RNG M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HP v RNG M')
  (ITC : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> itcall_ia v (HP v RNG) RNG)
  (LENH : GzipOutputTableInputA.length_entry LEN_) : GzipOutputTableInputA.at_dispatch TABLE HP.
Proof. exact (arm_TABLE_HC HP HP_mf ITC (GzipOutputClR11aA.arm_CODELENS_W HP HP_mf ITC LENH)). Qed.
End FXG.
