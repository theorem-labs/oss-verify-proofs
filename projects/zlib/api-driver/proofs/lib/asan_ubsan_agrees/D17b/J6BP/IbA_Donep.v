(* ZIB_P, arm group Stored + Type + Done (g-residue): the P twin of              (       ), the DONE and BAD arms on
   the plain image (           +0xfbc / +0xfb0): s0 = (ret == Z_STREAM_END), s9 = ret (Z_STREAM_END / Z_DATA_ERROR),
   then inf_leave; against back_step's bleave. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbMem6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition ibL_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma done_exit : forall (M : word -> option byte) (R : bvmap 5 word),
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm DONE)) M s6p_rom) (mkst R' (zw pcb_leave) M s6p_rom)
    /\ getr R' 8 = zw 1 /\ getr R' 25 = zw 1 /\ (forall q, reg_in q [8; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R. unfold pcb_arm, pcb_leave. cbn [Z.eqb Pos.eqb DONE TYPE STORED TABLE LEN]. symex_pc_lit.
  symex DPImg.psegs ibL_C 10%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xf48))) M s6p_rom) R' HR Hfr Hms.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DONE" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma bad_exit : forall (M : word -> option byte) (R : bvmap 5 word),
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm BAD)) M s6p_rom) (mkst R' (zw pcb_leave) M s6p_rom)
    /\ getr R' 8 = zw 0 /\ getr R' 25 = zw (-3) /\ (forall q, reg_in q [8; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R. unfold pcb_arm, pcb_leave. cbn [Z.eqb Pos.eqb BAD DONE TYPE STORED TABLE LEN]. symex_pc_lit.
  symex DPImg.psegs ibL_C 10%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xf3c))) M s6p_rom) R' HR Hfr Hms.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BAD" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Section Arms.
  Variable v : ibcv.

  Lemma back_step_done : forall (b : ibst), is_mode (w_s (b_w b)) = DONE ->
    back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOut bool (bset_w b (set_ret (b_w b) Z_STREAM_END)).
  Proof. intros b Hm. cbv beta iota delta [back_step bbind bgets]. rewrite Hm. reflexivity. Qed.

  Lemma back_step_bad : forall (b : ibst), is_mode (w_s (b_w b)) = BAD ->
    back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOut bool (bset_w b (set_ret (b_w b) Z_DATA_ERROR)).
  Proof. intros b Hm. cbv beta iota delta [back_step bbind bgets]. rewrite Hm. reflexivity. Qed.

  Lemma done_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = DONE ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm DONE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm.
    destruct (done_exit M R) as (R' & MS & R8 & R25 & FR).
    exists R', M, pcb_leave. split; [exact MS|].
    rewrite (back_step_done b Hm). split; [apply ib_mframe_refl|].
    split; [reflexivity|].
    split; [exists I0; destruct b as [w i o]; exact (ibmem_ret v w i o I0 M Z_STREAM_END HM)|].
    split; [apply IBFIX_L; unfold IBFIX; rewrite !FR by reflexivity; exact HF|].
    pose proof HV as (V18 & V21 & V20 & V27 & V19).
    split; [unfold IBVARSL; cbv zeta; cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_have ir_put ir_left];
            rewrite !FR by reflexivity; split; [exact V20 | exact V19]|].
    cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_ret]. split; [exact R25 | exact R8].
  Qed.

  Lemma bad_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = BAD ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm BAD)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm.
    destruct (bad_exit M R) as (R' & MS & R8 & R25 & FR).
    exists R', M, pcb_leave. split; [exact MS|].
    rewrite (back_step_bad b Hm). split; [apply ib_mframe_refl|].
    split; [reflexivity|].
    split; [exists I0; destruct b as [w i o]; exact (ibmem_ret v w i o I0 M Z_DATA_ERROR HM)|].
    split; [apply IBFIX_L; unfold IBFIX; rewrite !FR by reflexivity; exact HF|].
    pose proof HV as (V18 & V21 & V20 & V27 & V19).
    split; [unfold IBVARSL; cbv zeta; cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_have ir_put ir_left];
            rewrite !FR by reflexivity; split; [exact V20 | exact V19]|].
    cbn [b_w bset_w set_ret w_r wset_r irset_ret ir_ret]. split; [exact R25 | exact R8].
  Qed.
End Arms.
End FXG.
