(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab7a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_TabFa IbA_TabIa IbA_FrSa IbA_Tab13a IbA_Tab14a IbA_Tab16a IbA_Tab17a IbA_Cl2a IbA_ClMa IbA_ClM3a IbA_Cl9a IbA_Cl16a IbA_Cl17a IbA_Cl18a IbA_Cl19a IbA_Cl19b IbA_Cl19c.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].
Lemma lift_ok_inv : forall {A : Type} (a : AM A) (b b1 : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) (x : A),
  lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in a b = BOk A x b1 -> snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [] ->
  a (b_w b) = ARun x (b_w b1) /\ b1 = bset_w b (b_w b1).
Proof.
  intros A a b b1 x E Hn. destruct (a (b_w b)) as [y w1 | wl | rc w1] eqn:EB.
  - rewrite (lift_run a b y w1 EB) in E. injection E as <- <-. split; reflexivity.
  - rewrite (lift_null a b wl EB Hn) in E. discriminate E.
  -
    revert E. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite EB.
    intros E. discriminate E.
Qed.
Lemma tables_atbad : forall w, is_mode (w_s w) = BAD -> back_tables_am w = ARun tt w.
Proof. intros w Hm. unfold back_tables_am. cbv beta iota delta [abind gs]. rewrite Hm. reflexivity. Qed.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section TabArm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Context {SCR : franges}.
  Hypothesis ITC : itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Definition leave_postSS (b' : ibst) (M : word -> option byte) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    ib_mframeS v SCR M M' /\ leave_postS v b' M' R' M'.
  Definition tab_arm_post (r : @bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst unit) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match r with
    | BOk _ _ b' => ib_mframeS v SCR M M'
                    /\ ((pc' = pcb_disp /\ badpost v HP b' R' M') \/ (pc' = pcb_arm LEN /\ lenpost v HP b' R' M'))
    | BOut _ b' => pc' = pcb_leave /\ leave_postSS b' M R' M' /\ HP M'
    end.
  Lemma tab_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> HP M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ tab_arm_post (back_TABLE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b) M R' M' pc'.
  Proof.
    fp_ctx v C RNG FP.
    intros b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11 Hn.
    destruct (tab_hdr v C RNG FP HP HP_mf ITC b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11)
      as (R1 & M1 & pc1 & MS1 & TP).
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & _ & _ & _ & B1 & B2 & B3 & _).
    cbv beta delta [back_TABLE bbind].
    revert TP. destruct (lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in back_table_am b) as [ok b1 | b1] eqn:EL; intros TP.
    2:{
        exists R1, M1, pc1. split; [exact MS1|].
        cbv beta iota delta [tab_post] in TP. destruct TP as (MF & Epc & TP).
        cbv beta iota. split; [exact Epc|]. subst pc1.
        split; [split; [exact (ib_mframeS_of v SCR _ _ MF)|]|].
        - exact (leave_postS_of v bool b1 M1 R1 M1 (conj (ib_mframe_refl v M1) (conj eq_refl TP))).
        - exact (HP_mf _ _ HPM MF). }
    destruct ok.
    2:{
        exists R1, M1, pc1. split; [exact MS1|].
        cbv beta iota delta [tab_post ib_arm_postS] in TP. destruct TP as ((MF & Epc & HM1 & HH1 & HV1 & CL1) & HP1).
        cbv beta iota delta [tab_arm_post bret]. split; [exact MF|]. left. split; [exact Epc|].
        unfold badpost. split; [exact HM1|]. split; [exact HP1|]. split; [exact HH1|]. split; [exact HV1 | exact CL1]. }
    cbv beta iota delta [tab_post] in TP. destruct TP as (-> & MF1 & I1 & CR).
    destruct (lift_ok_inv back_table_am b b1 true EL Hn) as (Hlt & Eb1).
    assert (Ei : b_i b1 = b_i b) by (rewrite Eb1; reflexivity).
    destruct (back_table_clinv (b_w b) (b_w b1) L1 L2 L3 ltac:(split; [exact B1 | split; [exact B2 | exact B3]]) Hlt)
      as (HI1 & Hh0).
    destruct CR as (HM1 & HP1 & HF1 & HV1 & TK1 & T21 & TC1 & G20 & G26 & C104 & Elc & C120 & C144 & Hlb & Hnx & Hh1
                    & Hm1 & Hnl & Hnd).
    assert (HE : cle v HP b1 I1 R1 M1).
    { unfold cle. split; [exact HM1|]. split; [exact HP1|]. split; [exact HF1|]. split; [exact HV1|].
      split; [exact TK1|]. split; [exact T21|]. split; [exact TC1|]. split; [exact G20|]. split; [exact G26|].
      split; [exact C104|]. split; [exact C120|]. split; [exact C144|]. split; [exact Hnx|]. split; [exact HI1|].
      split; [exact Hm1|]. split; [rewrite Ei; exact Hn | rewrite Ei; exact A11]. }
    assert (Hk : is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)) - is_have (w_s (b_w b1)) <= Z.of_nat 320%nat)
      by (change (Z.of_nat 320%nat) with 320; lia).
    destruct (cl_loop v C RNG FP HP HP_mf 320%nat 321 b1 I1 R1 M1 HE ltac:(left; lia) Hk
                ltac:(change (Z.of_nat 320%nat) with 320; lia))
      as (R3 & M3 & pc3 & MS3 & MF3 & POST).
    rewrite (proj2 (Z.ltb_lt _ _)) in MS3 by lia.
    assert (MF13 : ib_mframeS v SCR M M3) by exact (ib_mframeS_trans_r v SCR _ _ _ MF1 MF3).
    assert (MS13 : mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R3 (zw pc3) M3 s6a_rom))
      by exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3).
    cbv beta iota delta [bseq bbind]. rewrite back_codelens_eq.
    revert POST. destruct (iterZ 321 cl_step (fun b => BOk unit tt b) b1) as [u b2 | b2]; intros POST.
    2:{
        exists R3, M3, pc3. split; [exact MS13|]. destruct POST as (Epc & POST). split; [exact Epc|].
        split; [| exact (HP_mf _ _ HP1 MF3)].
        unfold leave_postSS. split; [exact MF13|].
        unfold leave_postS in POST |- *. destruct POST as (_ & POST). split; [exact (ib_mframe_refl v M3) | exact POST]. }
    destruct POST as [(-> & (I2 & HE2) & G24 & Hge) | (-> & HM2 & HP2 & HH2 & HV2 & CL2 & Hbad)].
    -
      destruct (cl_tables v C RNG FP HP HP_mf ITC b2 I2 R3 M3 HE2 G24 Hge) as (R4 & M4 & pc4 & MS4 & MF4 & TPOST).
      destruct (back_tables_am (b_w b2)) as [u' w' | wl | rc w'] eqn:ET; [| destruct TPOST | destruct TPOST].
      exists R4, M4, pc4. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS13 MS4)|].
      rewrite (lift_run back_tables_am b2 u' w' ET).
      cbv beta iota delta [tab_arm_post]. split; [exact (ib_mframeS_trans v SCR _ _ _ MF13 MF4) | exact TPOST].
    -
      exists R3, M3, pcb_disp. split; [exact MS13|].
      rewrite (lift_run back_tables_am b2 tt (b_w b2) (tables_atbad (b_w b2) Hbad)), bset_w_self.
      cbv beta iota delta [tab_arm_post]. split; [exact MF13|]. left. split; [reflexivity|].
      unfold badpost. split; [exact HM2|]. split; [exact HP2|]. split; [exact HH2|]. split; [exact HV2 | exact CL2].
  Qed.
End TabArm.
End FXG.
