(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessGoEntry — gzopen's entry facts at the harness's call, for both walks

    [go_entryF]: what gzopen's statement (draft 5, entry chain: GzA/GzOpenAW's [gzopen_stmtAW] and
    GzA/GzOpenA's [gzopen_stmtA]) asks of the harness at the call beyond go_stepW's facts, from the world at gzopen's
    entry (HarnessAfterP's [hworldA_j]) and projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/HarnessWalkF.v / HarnessWalkW's two saved-register facts:
    - s0 (the harness's frame, usp) above sp (sp1 - 96);
    - the frame chain from it: one record [s0o; harness_ret_A] at usp - 16 (the saved registers' last two words), then
      the unwinder's stop at the saved s0 (target_run's; fuzz_gz's [fp_stop] premise gives it), so GOA_RA1's site
      trace [0x8754c; 0x861ec];
    - the path's slack: the 4 bytes after the name at f + 44, in the harness's fake frame [f] (art_facts'
      [af_frames_wr]).
    [go_stepF] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/HarnessGoF.v and HarnessGoW's [go_stepW] read it. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_glue_defs R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzOpenAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessAfterP HarnessModeA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section GoEntry.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable cr_of : gz_fn -> Z.
Variable hpot : option G -> Z.

Local Notation hworldA_j :=
  (hworldA_j addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

Lemma go_entryF : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (j80 : list byte) (Data : Z)
    (d : list Z),
  nth 12 rsav (wz 0) = wz harness_ret_A -> fp_stop usp (bv_unsigned (nth 11 rsav (wz 0))) ->
  hworldA_j (CB 8 j80) 0 [] c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ None 0 (dp_of Data d) (rest_of d) ->
  sp1 - 96 < usp
  /\ (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m (sp1 - 96) usp ras)
  /\ IcptSnA.str_slackA m (f + 32) GZIO_NAME.
Proof.
  intros until d. intros ERA FPS HW.
  unfold HarnessAfterP.hworldA_j, hworldA_c in HW.
  destruct HW as (E0 & A0w & FRw & EN & GZFw & MOKw & APIw & HC & DATA & DRNG & ACCw & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & Fa & Fb & Fc & Fd & AR & MI & STK & FRS & SP0 & _).
  destruct HC as (_ & _ & _ & SAV & LEN13 & _).
  split; [destruct S1; lia|].
  split.
  - (* the chain: the saved s0 and ra at usp - 16, then the stop *)
    destruct rsav as [|w0 [|w1 [|w2 [|w3 [|w4 [|w5 [|w6 [|w7 [|w8 [|w9 [|w10 [|w11 [|w12 [|w13 rs]]]]]]]]]]]]]];
      cbn [length] in LEN13; try lia.
    cbn [nth] in ERA, FPS. cbn [map] in SAV.
    change [C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10; C8 w11; C8 w12]
      with ([C8 w0; C8 w1; C8 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ++ [C8 w11; C8 w12])
      in SAV.
    apply rw_cells_app in SAV as (_ & SAV2). cbn [cells_size csize Nat.add] in SAV2.
    rewrite ERA in SAV2.
    assert (E11 : wz (bv_unsigned w11) = w11) by apply wa_unsigned_id.
    exists [harness_ret_A]. split.
    { unfold SITE_TRACES, GOA_RA1, harness_ret_A. apply in_or_app. right. left. reflexivity. }
    cbn [uw_chain].
    split; [destruct S1; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [lia|].
    exists (bv_unsigned w11). split; [change (2 ^ 64) with (bv_modulus 64); apply bv_unsigned_in_range|].
    split; [| exact FPS].
    rewrite E11. match type of SAV2 with rw_cells _ _ ?A _ => replace (usp + -16) with A by lia end.
    exact SAV2.
  - (* the slack: the 4 bytes at f + 44, in the harness's fake frame [f] (af_frames_wr) *)
    pose proof (af_frames_wr RT AF Σ m f 1%nat AR ltac:(rewrite FRS; left; reflexivity)) as ((_ & W1 & W) & _).
    change (fs_size 1) with 128 in W, W1.
    assert (RB : forall i : nat, (i < 4)%nat -> exists b, mrd asegs m (wa (f + 44 + Z.of_nat i)) = Some b).
    { intros i Hi. apply wview_mrd_A. replace (f + 44 + Z.of_nat i) with (f + (44 + Z.of_nat i)) by lia.
      apply W. lia. }
    destruct (RB 0%nat ltac:(lia)) as (b0 & R0). destruct (RB 1%nat ltac:(lia)) as (b1 & R1).
    destruct (RB 2%nat ltac:(lia)) as (b2 & R2). destruct (RB 3%nat ltac:(lia)) as (b3 & R3).
    unfold IcptSnA.str_slackA. exists [b0; b1; b2; b3].
    change (zlen GZIO_NAME) with 11. replace (f + 32 + 11 + 1) with (f + 44) by lia.
    change (Z.of_nat (length [b0; b1; b2; b3])) with 4.
    split; [| Z.div_mod_to_equations; lia].
    split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi.
    destruct i as [|[|[|[|i]]]]; cbn [nth_error]; [exact R0 | exact R1 | exact R2 | exact R3 | lia].
Qed.

End GoEntry.
