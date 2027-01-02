(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr Frame.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_env ZA_ienv ZA_itab_kit Z_dimgA Z_iimgA Z_infl_ifaceA Z_infl_defsA Z_infl_c_kitA Z_infl_t_kitA Zg_infl_defsA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_infl_t_kitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition IMEMKJ_intro := IMEMg_intro iframeKJ.

Lemma IMEML_of_IMEMKJ : forall X s c r r' m, IMEMKJ X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E22 E2 E4. unfold IMEMKJ, IMEML, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & v488 & v504 & j0 & j112 & j512 & j520 & (F1 & F2 & F3 & F4) & HF).
  exists r0, (wz (ir_ret r0)), v488, v504, j0, j112, j512, j520. rewrite E22, E2, E4. split; [exact F1| split; [exact F2| split; [exact F3| exact HF]]].
Qed.

Section J.
Variable RT : rt_sig.

Definition NBGkJ (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPkJ RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE RT X (mkW s c r1) Σ ms').
End J.

(** the frame's junk slots (islots' CB 8 cells at spb + 0 and spb + 112) after a C8 store there, back to CB 8, so the
    J-level frames close (1.4 spills left (t4) at +112 and a7 / a0 at +0 around its header crc calls) *)
Ltac frame_cb112 FRM :=
  lazymatch type of FRM with
  | rw_cells ?sg ?mm ?AA (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13
                           :: ?d :: ?rest) =>
      apply (rw_cells_merge sg mm AA [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13] [d] rest) in FRM;
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRM
  end.
Ltac frame_cb0 FRM :=
  lazymatch type of FRM with
  | rw_cells ?sg ?mm ?AA (?d :: ?rest) =>
      apply (rw_cells_merge sg mm AA [] [d] rest) in FRM; cbn [cells_size csize cells_bytes cbytes app Nat.add] in FRM
  end.
Ltac frame_cbs FRM := try frame_cb112 FRM; try frame_cb0 FRM.

(** the closes at the J-level states (Z_infl_c_kitA's ma_close_imem / _imemk frame_tac with v504 left open, the junk
    slots merged back first) *)
Ltac ma_close_imemJ RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 6 eexists; unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM end)
  end end.

Ltac ma_close_imemkJ RT AF m c :=
  lazymatch goal with |- IMEMKJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMKJ_intro
    ltac:(idtac; lazymatch goal with |- iframeKJ _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 6 eexists; split; [ired; repeat split; reflexivity | unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM] end end end)
  end end.

Ltac ma_close_imemlJ RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with |- iframeL _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; reflexivity| split; [ired; reflexivity| split; [ired; reflexivity| unfold islots; cbv zeta; ired; frame_cbs FRM; close_cells FRM]]] end end end)
  end end.
