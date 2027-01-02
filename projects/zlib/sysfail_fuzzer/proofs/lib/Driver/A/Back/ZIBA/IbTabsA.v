(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a FrameA ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import Callee6iaF ItRec6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbFp6a IbA_FrSa IbA_TabBra IbA_TabArma.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require IbA_Tab13a IbA_Cl20a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA Require Import IbTopA1.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Lemma tab_step_post_hpA : forall (v : ibcv) (HP : (word -> option byte) -> Prop) (SCR : franges) r M R' M' pc',
  tab_step_post v HP (SCR := SCR) r M R' M' pc' -> HP M'.
Proof.
  intros v HP SCR r M R' M' pc' P. destruct r as [u b' | b']; cbn [tab_step_post IbA_Cl20a.tab_arm_post] in P.
  - destruct P as (_ & [(_ & (_ & HPM & _)) | (_ & (_ & HPM & _))]); exact HPM.
  - destruct P as (_ & _ & HPM). exact HPM.
Qed.
Section Tabs.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Hypothesis ITF : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, itable_run6aF (fx := fx) AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Lemma tab_qkA : forall (v : ibcv) (L : ABase.alayout) (LBk : list ABase.ablock) (M0 : word -> option byte),
    ibctx v ->
    forall (M M' : word -> option byte) (pb : Z), (pb = bc_S v + 136 \/ pb = bc_S v + 140) ->
    (cell s6a_segs M (bc_NF v + 56) 8 (AFake_iface.fflag L 0 (bc_NF v)) /\ hp_keep v LBk M0 M) ->
    fk_keep_out [(bc_S v + 808, 7144 - 792); (bc_S v + 160, 8); (pb, 4)] (FKBo 0 (bc_NF v) :: LBk) M M' ->
    cell s6a_segs M' (bc_NF v + 56) 8 (AFake_iface.fflag L 0 (bc_NF v)) /\ hp_keep v LBk M0 M'.
  Proof.
    intros v L LBk M0 C M M' pb Hpb (HF & HK) FK.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    unfold IB_NFR in CNF2.
    assert (OUT : forall a, ~ (bc_S v <= a < bc_S v + 7176) ->
                    ~ in_franges [(bc_S v + 808, 7144 - 792); (bc_S v + 160, 8); (pb, 4)] a).
    { intros a Ha Hin. cbn [in_franges] in Hin. destruct Hpb as [-> | ->]; lia. }
    split.
    - apply (IbA_Tab13a.cell_eq_on M M' (bc_NF v + 56) 8 _); [lia | lia | | exact HF].
      intros y Hy. pose proof (bv_unsigned_in_range 64 y) as YR. unfold bv_modulus in YR.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in YR.
      rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.Z_to_bv_bv_unsigned y).
      apply FK; [lia| |].
      + apply OUT. intros HS. pose proof (bx_d_sS v C (bv_unsigned y) HS) as (_ & _ & XN).
        unfold IB_NFR in XN. lia.
      + left. exists (FKBo 0 (bc_NF v)). split; [left; reflexivity|].
        cbn [ABase.ab_addr ABase.ab_size]. unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
    - intros a Ha Hb X1 X2 X3 X3' X4.
      rewrite <- (HK a Ha Hb X1 X2 X3 X3' X4).
      apply FK; [exact Ha | exact (OUT a X1) |].
      destruct Hb as [(b & Hin & B1 & B2) | (a' & (c & A & n & Hin & B1 & B2) & ->)].
      + left. exists b. split; [right; exact Hin | lia].
      + right. exists a'. split; [| reflexivity]. exists c, A, n. split; [right; exact Hin | lia].
  Qed.
  Theorem tab_stmt_coreA : forall (fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState) (v : ibcv) (RNG : footprint)
         (L : ABase.alayout) (st : AsanCtrl.astate) (LBk : list ABase.ablock) (M0 : word -> option byte),
      ibctx v -> IBFP v RNG -> bc_CSP v = fa_of (bc_sp v) -> bc_WN v = 32768 ->
      itb_cst L (FKBo 0 (bc_NF v) :: LBk) (bc_CSP v) (bc_S v) (getr (bc_R0 v) 4) -> itb_fp L RNG ->
      ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
      Forall (fun iv => AMalloc_iface.aclient_range CI (FKBo 0 (bc_NF v) :: LBk) (ATOP + 4096) (fst iv) (snd iv - fst iv))
             (ib_mf_ivls v) ->
      ib_fkapart v L -> ib_liveA v (FKBo 0 (bc_NF v) :: LBk) -> ATOP + 16384 <= bc_CSP v ->
      forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
        IBMEM v b I0 M -> HPA AI L RNG st LBk v M0 M -> IBARM v R -> IBVARS v (b_w b) R ->
        cell s6a_segs M (fa_of (bc_sp v) + 392) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = TABLE ->
        0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
        0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
        (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                   0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
        (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
        snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [] ->
        exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
          /\ ib_arm_postLS v (fake_out L) (back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b) M R' M' pc'
          /\ HPA AI L RNG st LBk v M0 M'.
  Proof.
    intros fx v RNG L st LBk M0 C FP ECSP EWN CST FPK FKA HCL DJF IBL HQ b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin
      A10 A11 Hn.
    pose proof (HPA_mf AI L RNG st LBk v M0 HQ ECSP C FFA FKA HCL) as HPmf.
    pose proof (itcall_ib_of_itableQ (fx := fx) v C RNG FP AHEAPa (ITF fx) L st (FKBo 0 (bc_NF v) :: LBk) CST FPK DJF IBL
                  (fun M => cell s6a_segs M (bc_NF v + 56) 8 (AFake_iface.fflag L 0 (bc_NF v)) /\ hp_keep v LBk M0 M)
                  (tab_qkA v L LBk M0 C)) as ITC.
    change (fun M : word -> option byte =>
              itb_mem AHEAPa L RNG st (FKBo 0 (bc_NF v) :: LBk) (bc_CSP v) M
              /\ cell s6a_segs M (bc_NF v + 56) 8 (AFake_iface.fflag L 0 (bc_NF v)) /\ hp_keep v LBk M0 M)
      with (HPA AI L RNG st LBk v M0) in ITC.
    destruct (tab_step (fx := fx) v C RNG FP (HPA AI L RNG st LBk v M0) HPmf (SCR := fake_out L) ITC b I0 R M HM HPM
                HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11 Hn) as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact MS|]. split.
    - eapply tab_step_postL. exact P.
    - exact (tab_step_post_hpA v _ _ _ M R' M' pc' P).
  Qed.
  Theorem tab_stmt_okA : TAB_STMT AI.
  Proof.
    intros fx v RNG L st LBk M0 C FP ECSP EWN CST FPK DJF IBL HQ FKA HCL.
    exact (tab_stmt_coreA fx v RNG L st LBk M0 C FP ECSP EWN CST FPK FKA HCL DJF IBL HQ).
  Qed.
End Tabs.
