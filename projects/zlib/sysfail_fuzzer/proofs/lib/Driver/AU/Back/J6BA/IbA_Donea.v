(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition ibL_C : cfg := CFG [] [] [] [pcb_leave] [].
Lemma done_exit : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word),
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DONE)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_leave) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-5) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 18]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R. unfold pcb_arm, pcb_leave. cbn [Z.eqb Pos.eqb DONE TYPE STORED TABLE LEN]. symex_pc_lit.
  symexF s6a_segs ibL_C 10%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x2a84))) M s6a_rom) R' HR Hfr Hms.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DONE" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
Lemma bad_exit : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word),
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_leave) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 18]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R. unfold pcb_arm, pcb_leave. cbn [Z.eqb Pos.eqb BAD DONE TYPE STORED TABLE LEN]. symex_pc_lit.
  symexF s6a_segs ibL_C 10%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_inflateBack + 0x2a78))) M s6a_rom) R' HR Hfr Hms.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
Section Arms.
  Variable v : ibcv.
  Variable RNG : footprint.
  Lemma back_step_done : forall (b : ibst), is_mode (w_s (b_w b)) = DONE ->
    back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b = BOut bool (bset_w b (set_ret (b_w b) Z_STREAM_END)).
  Proof. intros b Hm. cbv beta iota delta [back_step bbind bgets]. rewrite Hm. reflexivity. Qed.
  Lemma back_step_bad : forall (b : ibst), is_mode (w_s (b_w b)) = BAD ->
    back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b = BOut bool (bset_w b (set_ret (b_w b) Z_DATA_ERROR)).
  Proof. intros b Hm. cbv beta iota delta [back_step bbind bgets]. rewrite Hm. reflexivity. Qed.
  Local Ltac keep FR :=
    lazymatch goal with
    | |- getr _ ?q = _ => rewrite (FR q) by reflexivity
    end.
  Lemma done_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (fa_of (bc_sp v) + 376) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = DONE ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm DONE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV CL Hm.
    destruct (done_exit RNG M R) as (R' & MS & R22 & R19 & FR).
    exists R', M, pcb_leave. split; [exact MS|].
    rewrite (back_step_done b Hm). split; [apply ib_mframe_refl|].
    split; [reflexivity|].
    split; [exists I0, (ir_put (w_r (b_w (bset_w b (set_ret (b_w b) Z_STREAM_END))))); rewrite bput_id;
            destruct b as [w i o]; exact (ibmem_ret v w i o I0 M Z_STREAM_END HM)|].
    destruct HF as ((F2 & F8 & F9 & F23 & F3 & F4) & _ & _ & _ & _ & _ & F17 & _).
    split; [unfold IBFIX; rewrite !FR by reflexivity; repeat split; assumption|].
    pose proof HV as (V25 & V21 & V24).
    split; [unfold IBVARSL; cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_have]; rewrite !FR by reflexivity;
            split; [exact V24 | exact F17]|].
    cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_ret ir_left]. split; [exact CL|].
    split; [exact R22 | exact R19].
  Qed.
  Lemma bad_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (fa_of (bc_sp v) + 376) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = BAD ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm BAD)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_post v (back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV CL Hm.
    destruct (bad_exit RNG M R) as (R' & MS & R22 & R19 & FR).
    exists R', M, pcb_leave. split; [exact MS|].
    rewrite (back_step_bad b Hm). split; [apply ib_mframe_refl|].
    split; [reflexivity|].
    split; [exists I0, (ir_put (w_r (b_w (bset_w b (set_ret (b_w b) Z_DATA_ERROR))))); rewrite bput_id;
            destruct b as [w i o]; exact (ibmem_ret v w i o I0 M Z_DATA_ERROR HM)|].
    destruct HF as ((F2 & F8 & F9 & F23 & F3 & F4) & _ & _ & _ & _ & _ & F17 & _).
    split; [unfold IBFIX; rewrite !FR by reflexivity; repeat split; assumption|].
    pose proof HV as (V25 & V21 & V24).
    split; [unfold IBVARSL; cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_have]; rewrite !FR by reflexivity;
            split; [exact V24 | exact F17]|].
    cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_ret ir_left]. split; [exact CL|].
    split; [exact R22 | exact R19].
  Qed.
End Arms.
End FXG.
