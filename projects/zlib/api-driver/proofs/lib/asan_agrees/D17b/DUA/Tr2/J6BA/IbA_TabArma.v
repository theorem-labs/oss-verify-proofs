(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                   TABLE's arm against back_step
   (bseq back_TABLE (bret true)), for the loop, in the footprint form. tab_step's post is IbA_Cl20a.tab_arm_post: the
   dispatch (badpost), inf_leave (leave_postS, ib_arm_post's BOut) or LEN's arm (lenpost); tab_stepL gives it as
   g-residue's IbArmL6a.ib_arm_postL (        ), the loop's form, with the scratch frame (r5, g-residue       ): the
   call hypothesis ITC ends in IbA_FrSa.ib_mframeS v SCR (inflate_table's fake frame), so the arm ends in
   IbA_FrSa.ib_arm_postLS v SCR. IbA_TabArmBra.tab_stepL_it discharges ITC and HP_mf.
   zlib 1.4 (                       ): the BAD ends carry left's cell 392 and the LEN branch s4 = (S + 108) >> 3,
   s10 = in(), as unit-d's 1.4 ib_arm_postS / ib_arm_postLS. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbArmL6a IbA_TabIa IbA_FrSa IbA_Cl9a IbA_Cl19a IbA_Cl20a.
(*          (lead's GLOBAL REDEFINITIONS ruling, class-B step): this text's own flag, the value it inherited *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma back_step_table : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst), is_mode (w_s (b_w b)) = TABLE ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b
  = match back_TABLE ZArmsGen.ib_in b with BOk _ _ b' => BOk bool true b' | BOut _ b' => BOut bool b' end.
Proof. intros b Hm. cbv beta iota delta [back_step bbind bgets bseq bret]. rewrite Hm. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section TabStep.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Context {SCR : franges}.
  Hypothesis ITC : itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (fa_of (bc_sp v)).

  (** tab_arm_post for back_step's result (a bool in place of unit) *)
  Definition tab_step_post (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst bool) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match r with
    | BOk _ _ b' => tab_arm_post v HP (SCR := SCR) (BOk unit tt b') M R' M' pc'
    | BOut _ b' => tab_arm_post v HP (SCR := SCR) (BOut unit b') M R' M' pc'
    end.

  Lemma tab_step : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> HP M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ tab_step_post (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    fp_ctx v C RNG FP.
    intros b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11 Hn.
    destruct (tab_arm v C RNG FP HP HP_mf ITC b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11 Hn)
      as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact MS|]. rewrite (back_step_table b Hm).
    revert P. destruct (back_TABLE ZArmsGen.ib_in b) as [u b' | b']; intros P; [destruct u|]; exact P.
  Qed.

  (** tab_step_post is an IbArmL6a.ib_arm_postL end *)
  Lemma tab_step_postL : forall (r : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst bool) M R' M' pc',
    tab_step_post r M R' M' pc' -> ib_arm_postLS v SCR r M R' M' pc'.
  Proof.
    intros r M R' M' pc' P. destruct r as [u b' | b']; cbn [tab_step_post tab_arm_post] in P.
    - destruct P as (MF & [(Epc & (HM & _ & HH & HV & CL)) | (Epc & LP)]); subst pc'.
      + left. unfold ib_arm_postS. cbn beta iota.
        split; [exact MF|]. split; [reflexivity|]. split; [exact HM|]. split; [exact HH|]. split; [exact HV | exact CL].
      + right. split; [reflexivity|]. split; [exact MF|].
        destruct LP as (HM & _ & HF & HV & Hm & G20 & G26 & CL & _).
        split; [exact HM|]. split; [exact HF|]. split; [exact HV|]. split; [exact Hm|].
        split; [split; [exact G20 | exact G26] | exact CL].
    - destruct P as (Epc & (MFS & LP) & _). subst pc'. left.
      split; [exact MFS | exact (proj2 (leave_postS_to v bool b' M' R' M' LP))].
  Qed.

  Lemma tab_stepL : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> HP M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_postLS v SCR (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11 Hn.
    destruct (tab_step b I0 R M HM HPM HA HV CL Hm Hb Hh Hhv Hlf Hin A10 A11 Hn) as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact MS | exact (tab_step_postL _ M R' M' pc' P)].
  Qed.
End TabStep.
End FXG.
