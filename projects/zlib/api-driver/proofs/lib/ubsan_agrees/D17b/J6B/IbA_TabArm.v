(* E24b, IbA_TabArm (       ): TABLE's arm against back_step (bseq back_TABLE (bret true)), for the loop. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbA_Stored4 IbA_Cl20.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma back_step_table : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst), is_mode (w_s (b_w b)) = TABLE ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b
  = match back_TABLE ZArmsGen.ib_in b with BOk _ _ b' => BOk bool true b' | BOut _ b' => BOut bool b' end.
Proof. intros b Hm. cbv beta iota delta [back_step bbind bgets bseq bret]. rewrite Hm. reflexivity. Qed.

Section TabStep.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6.

  Lemma tab_step : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_postL v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hb Hh HS Hcs Hn.
    destruct (tab_arm v C ITABLE b I0 R M HM HF HV Hm Hb Hh HS Hcs Hn) as (R' & M' & pc' & MS & P).
    exists R', M', pc'. split; [exact MS|]. rewrite (back_step_table b Hm).
    revert P. destruct (back_TABLE ZArmsGen.ib_in b) as [u b' | b']; intros P;
      unfold ib_arm_postL, ib_arm_post in P |- *; exact P.
  Qed.
End TabStep.
