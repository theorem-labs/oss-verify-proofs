(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_hsiteA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

 
Ltac dvcbn :=
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_op_off OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_repeats OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_step_max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_budget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_steps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_liberr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_skip OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_saw_liberr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_last_rc
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_chk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_fail OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_failed OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_base OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_live OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena_calls OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_prog OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_op_off OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_fe OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_cfg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_repeats OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_terse OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_step_max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_budget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_steps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_liberr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_skip OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_saw_liberr
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_last_rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_chk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_fail OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_failed OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_base OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_written OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_digest OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_arena OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_live OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_arena_calls
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_sched32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_t].
Ltac dvcbn_in H :=
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_op_off OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_repeats OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_step_max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_budget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_steps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_liberr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_skip OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_saw_liberr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_last_rc
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_chk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_fail OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_failed OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_base OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_live OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena_calls OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_prog OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_pc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_op_off OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_fe OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_cfg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_repeats OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_terse OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_step_max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_budget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_steps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_liberr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_skip OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_saw_liberr
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_last_rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_chk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_n_fail OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_failed OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_base OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_written OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_digest OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_arena OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_live OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_arena_calls
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_sched32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_t] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel in E1 |- *; dvcbn_in E1; dvcbn; vmcbn_in E1; vmcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).

Implicit Types (d : DS).
 
Lemma dkeepA_refl : forall (d : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeepA_trans : forall (d1 d2 d3 : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d1 d2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d2 d3 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeepA in *. intuition congruence. Qed.
 
Fixpoint hdrop_scan (hs : list (Z * Z * Z)) (t : Z) (c : nat) (kind : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat (t mod 16)) with
            | Some (k, _, _) => if k =? kind then Some (t mod 16) else hdrop_scan hs (t + 1) c' kind
            | None => None
            end
  end.

Lemma hdrop_scan_some : forall hs t c kind slot, hdrop_scan hs t c kind = Some slot ->
  0 <= slot < 16 /\ exists p n, nth_error hs (Z.to_nat slot) = Some (kind, p, n).
Proof.
  intros hs t c kind. revert t. induction c as [|c IH]; intros t slot H; cbn [hdrop_scan] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k kind) as [->|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia|]. exists p, n. exact E.
  - exact (IH _ _ H).
Qed.

 
Section Sim.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj -> Z -> Prop.
  Lemma hdrop_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj)) (cs : list (Z * Z * Z)),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.hscan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => hdrop_scan cs (b + Z.of_N i) k kind = Some (Z.of_N slot) /\ (slot < 16)%N /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot hs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = kind
    | None => hdrop_scan cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan hdrop_scan]; [reflexivity|].
    change (DslState.DSL_HANDLES Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ESZ : (b + Z.of_N i) mod 16 = Z.of_N slot).
    { subst slot. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N]. rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ESZ. replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - split; [reflexivity|]. split; [exact SLT| exact EK].
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.
End Sim.
 
 
Record mf (k : Z) (d d' : DS) : Prop := mkMf {
  mf_prog : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d;  mf_cfg : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg d;  mf_op_off : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_op_off d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_op_off d;  mf_fe : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d;
  mf_repeats : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_repeats d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_repeats d;  mf_terse : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse d;  mf_step_max : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_step_max d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_step_max d;
  mf_budget : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_budget d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_budget d;  mf_steps : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_steps d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_steps d;  mf_n_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_ok d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_ok d;
  mf_n_liberr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_liberr d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_liberr d;  mf_n_skip : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_skip d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_skip d;  mf_saw : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_saw_liberr d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_saw_liberr d;
  mf_last_rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_last_rc d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_last_rc d;  mf_n_chk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_chk d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_chk d;  mf_n_fail : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_fail d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_n_fail d;
  mf_failed : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_failed d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_failed d;  mf_alloc_base : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_base d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_base d;  mf_sched32 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 d;
  mf_alloc_n : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d' <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d + k;    
  mf_pc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d' <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d;
  mf_out_bytes : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d' <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d + 239 * k;
  mf_out_written : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d' <= Z.max (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d) 262144;
  mf_out : exists new, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out d' = new ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out d;
  mf_arena : exists new, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = new ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d;
  mf_arena_calls : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena_calls d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena_calls d')%N }.

Lemma mf_refl : forall k d, 0 <= k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> mf k d d.
Proof. intros k d Hk Hpc. constructor; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_trans : forall k1 k2 d d' d'', mf k1 d d' -> mf k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mf (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' A B Hk1 Hk2. destruct A, B. constructor; try congruence; try lia.
  - destruct mf_out0 as [n1 E1], mf_out1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mf_arena0 as [n1 E1], mf_arena1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Lemma mf_mono : forall k k' d d', mf k d d' -> k <= k' -> mf k' d d'.
Proof. intros k k' d d' A Hk. destruct A; constructor; auto; lia. Qed.

Lemma mf_arm_frame : forall k d d', mf k d d' -> 239 * k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.ARM_OUT_MAX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.arm_frame d d'.
Proof. intros k d d' A Hk. unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hk. destruct A; constructor; auto; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX; lia. Qed.
 
Definition vnote_d (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength l in
  let d1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_digest (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_bytes d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d + n)) (if fold then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest d) l else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest d) in
  if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse d then d1
  else if 262144 <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d + n then d1
  else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_out_written d1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d1 + n)) (l :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out d1).
 
Definition upd_pr d (pc rng : Z) : DS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_pc d pc) rng.

Lemma upd_pr_id : forall d, upd_pr d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma upd_pr_upd : forall d p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall d p r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall d p r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall d p r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_prog : forall d p r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_h : forall d p r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_pc_upd : forall d p r p', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_pc (upd_pr d p r) p' = upd_pr d p' r. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_rng_upd : forall d p r r', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_rng (upd_pr d p r) r' = upd_pr d p r'. Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_same : forall d p r,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 d
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_terse d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_written d
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_live (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_live d
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_digest d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out (upd_pr d p r) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out d.
Proof. intros; destruct d; repeat split; reflexivity. Qed.

 
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= pc <= Z.max (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d) /\ (0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_rng d < 2^64 -> 0 <= rng < 2^64).

Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.
Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma u8D_prstep : forall d, prstep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)).
Proof.
  intros d. unfold u8DA. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.
 

 
Lemma prstep_mf : forall d d', prstep d d' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma prstep_dinv : forall d d', prstep d d' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.
 
 
 
 
 
Definition flag_refill d : DS :=
  if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits d =? 0 then (let '(b, d1) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d1 b) 8) else d.
Definition flagD d : bool * DS :=
  let d1 := flag_refill d in (Z.odd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits d1), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d1 (Z.shiftr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits d1) 1)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits d1 - 1)).

Section Run.
  Context {St : Type}.
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD St aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.zobj).
  Lemma dsl_flag_run : forall d (st : St), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag : MDS bool) d st = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (flagD d) st.
  Proof.
    intros d st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag, flagD, flag_refill, u8DA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd]; [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.bind fst snd]|]; reflexivity.
  Qed.
End Run.

Lemma sd_bits_fields : forall d b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d b) = b /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_bits d b) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Lemma sd_nbits_fields : forall d k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits d k) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_bits d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_nbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.

Lemma land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

 
Lemma flag_sim : forall hp PAY CFG d c, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp PAY CFG d c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf d ->
  Z.b2z (fst (flagD d)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_val c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_rel hp PAY CFG (snd (flagD d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_prog d)))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vm_wf (snd (flagD d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (flagD d)).
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
  pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold flagD, flag_refill, flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite ENB, EB, E3, E5.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  -  
    pose proof (u8_simA hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1). destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in A1, R1, W1, K1.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
    rewrite (u8_val_obyte c (to_bytes (d_prog d))) in A1. rewrite (u8_pc_obyte c (to_bytes (d_prog d))) in R1. rewrite E3, E5 in A1, R1.
    rewrite <- A1. cbn [fst snd].
    pose proof (sd_bits_fields d1 b) as (P1 & F1 & G1 & B1 & N1).
    pose proof (sd_nbits_fields (sd_bits d1 b) 8) as (P2 & F2 & G2 & B2 & N2).
    rewrite B2, B1, N2.
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst; repeat split; reflexivity].
      destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  -  
    cbn [fst snd].
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct d; cbn; repeat split; reflexivity].
      destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

 
Lemma flagD_mf : forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> mf 0 d (snd (flagD d)).
Proof.
  intros d LE. unfold flagD, flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (u8D_prstep d) as PS. destruct (u8DA d) as [b d1]. cbn [fst snd] in PS |- *.
    pose proof (prstep_mf _ _ PS LE) as MF. destruct MF. destruct d1; cbn in *. constructor; cbn; try assumption; try lia.
  - cbn [fst snd]. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma flagD_dinv : forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv (snd (flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  pose proof (vw_bits _ (di_wf _ DI)) as RB. pose proof (vw_nbits _ (di_wf _ DI)) as RNB.
  unfold flagD, flag_refill.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - pose proof (u8D_prstep d) as PS. pose proof (u8D_range d) as BR || idtac.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in PS |- *.
    pose proof (prstep_dinv _ _ PS LE DI) as D1.
    assert (Hb : 0 <= b < 256).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); [injection EU as <- _; lia|]. injection EU as E _. rewrite <- E.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      pose proof (bytes_ok_nthN (N.of_nat (Z.to_nat (d_pc d))) (d_prog d) 0 (vw_prog _ (di_wf _ DI)) ltac:(lia)) as R.
      rewrite nthN_nth, Nat2N.id in R. exact R. }
    destruct D1 as [W1 L1 A1 H1 B1 I1]. destruct W1. destruct d1; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. destruct DI as [W L A H0 HB HI]. destruct W. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flagD_keep : forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d (snd (flagD d)).
Proof.
  intros d. unfold flagD, flag_refill. destruct (d_nbits d =? 0).
  - pose proof (proj2 (proj2 (proj2 (u8_keep d)))) as K || idtac.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd].
    assert (K1 : dkeepA d d1).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); injection EU as _ <-; [apply dkeepA_refl| destruct d; repeat split; reflexivity]. }
    eapply dkeepA_trans; [exact K1|]. destruct d1; repeat split; reflexivity.
  - cbn [fst snd]. destruct d; repeat split; reflexivity.
Qed.

Lemma flagD_keep' : forall d kf d1, flagD d = (kf, d1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA d d1.
Proof. intros d kf d1 E. pose proof (flagD_keep d) as K. rewrite E in K. exact K. Qed.
 
Lemma sd_h_mf : forall d hs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma kill_frame_mf : forall d d', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.kill_frame d d' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> mf 0 d d'.
Proof.
  intros d d' [E _] LE. rewrite E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_pcfe : forall k d d', mf k d d' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d' <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d'.
Proof. intros k d d' MF. destruct MF. lia. Qed.
Lemma sd_h_pcfe : forall d hs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d hs) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d hs) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d hs) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d.
Proof. intros d hs. destruct d; repeat split; reflexivity. Qed.
Lemma kill_frame_pcfe : forall d d', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.kill_frame d d' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d.
Proof. intros d d' [E _]. rewrite E. destruct d; repeat split; reflexivity. Qed.
 

 
 
 
Lemma vnote_d_mf : forall fold l d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength l <= 239 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d -> mf 1 d (vnote_d fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

Lemma vnote_d_dinv : forall fold l d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength l <= 239 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpecA.dinv (vnote_d fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.
