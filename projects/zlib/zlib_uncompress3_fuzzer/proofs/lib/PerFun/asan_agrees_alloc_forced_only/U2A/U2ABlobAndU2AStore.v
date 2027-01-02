(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2ABlob.v, SHA-256
   e76d932941a3040602532ca49f39d7e0dc2daf20a75cc3049505a3068d5a17aa and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AStore.v, SHA-256
   e4615c8d0c34b0636f907ee1f912afce32615794f459761e0c4b8004234d948a; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: one tactic that nothing uses left out; loads and names of other files brought up
   to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2ABlobAndU2AStore.v, SHA-256
   eebb24df5f95f70a58a00bd3d3d0bbb262aa90a2de1bb03ee25da455b4f26424; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them U2ABlobAndU2AStore.<module>: U2ABlob,
   U2AStore. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From Ltac2 Require Ltac2 Constr Control Std Fresh Array List.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr InitMem ZifyLit
  Tac StoreFast MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More.

Module U2ABlob.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes InitMem.
Import StepFAndExecF.ExecF Shadow.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Inductive cshape := SH8 | SH4 | SH2 | SH1 | SHB (n : nat).
Definition shape_size (s : cshape) : nat := match s with SH8 => 8 | SH4 => 4 | SH2 => 2 | SH1 => 1 | SHB n => n end.
Fixpoint shapes_size (l : list cshape) : nat := match l with [] => 0 | s :: r => shape_size s + shapes_size r end.

Definition chop1 (s : cshape) (bs : list byte) : cell :=
  match s with
  | SH8 => C8 (le_bytes_to_word bs) | SH4 => C4 (le_bytes_to_word bs) | SH2 => C2 (le_bytes_to_word bs)
  | SH1 => C1 (nth 0 bs (Z_to_bv 8 0)) | SHB n => CB n bs
  end.
Fixpoint chop (l : list cshape) (bs : list byte) : list cell :=
  match l with
  | [] => []
  | s :: r => chop1 s (firstn (shape_size s) bs) :: chop r (skipn (shape_size s) bs)
  end.

Lemma lek_of_bytes : forall (k : nat) (bs : list byte), length bs = k -> (k <= 8)%nat ->
  Z_to_le_bytes k (bv_unsigned (le_bytes_to_word bs)) = bs.
Proof.
  intros k bs HL K8. unfold le_bytes_to_word.
  pose proof (bytes_le_to_Z_bound bs) as HR. pose proof (bytes_le_to_Z_nonneg bs) as H0. rewrite HL in HR.
  assert (2 ^ (8 * Z.of_nat k) <= 2 ^ 64)%Z by (apply Z.pow_le_mono_r; lia).
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; change (2 ^ Z.of_N 64)%Z with (2^64)%Z; lia).
  rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.

Lemma chop1_bytes : forall s bs, length bs = shape_size s -> cbytes (chop1 s bs) = bs /\ cell_wf (chop1 s bs).
Proof.
  intros s bs HL. destruct s; cbn [chop1 cbytes cell_wf shape_size] in *.
  - split; [| exact I]. unfold le8, word_to_le_bytes. apply lek_of_bytes; [exact HL| lia].
  - split; [| exact I]. unfold le4. apply lek_of_bytes; [exact HL| lia].
  - split; [| exact I]. unfold le2. apply lek_of_bytes; [exact HL| lia].
  - split; [| exact I]. destruct bs as [|b [|? ?]]; cbn in HL; try discriminate. reflexivity.
  - split; [reflexivity| exact HL].
Qed.

Lemma chop_props : forall l bs, length bs = shapes_size l ->
  cells_bytes (chop l bs) = bs /\ cells_wf (chop l bs) /\ cells_size (chop l bs) = shapes_size l.
Proof.
  induction l as [|s r IH]; intros bs HL; cbn [chop shapes_size cells_bytes cells_wf cells_size] in *.
  - destruct bs; [| discriminate]. repeat split.
  - assert (L1 : length (firstn (shape_size s) bs) = shape_size s) by (rewrite firstn_length; lia).
    assert (L2 : length (skipn (shape_size s) bs) = shapes_size r) by (rewrite skipn_length; lia).
    destruct (chop1_bytes s _ L1) as [B1 W1]. destruct (IH _ L2) as (B2 & W2 & S2).
    rewrite B1, B2, firstn_skipn. split; [reflexivity|]. split; [split; assumption|].
    rewrite S2. f_equal. destruct s; reflexivity.
Qed.

Section WithSegs.
Variable segs : list Segment.
Lemma rw_cells_chop : forall m A n junk l,
  rw_cells segs m A [CB n junk] -> shapes_size l = n -> rw_cells segs m A (chop l junk).
Proof.
  intros m A n junk l H HS.
  assert (HL : length junk = shapes_size l).
  { destruct H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [Hwf _]. lia. }
  destruct (chop_props l junk HL) as (B & W & S).
  eapply rw_cells_recast; [exact H| exact W| |].
  - rewrite B. cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - rewrite S. cbn [cells_size csize]. lia.
Qed.
End WithSegs.

Import Ltac2.Ltac2.
Set Default Proof Mode "Classic".

Ltac2 cn_head_is (f : constr) (r : constr) : bool :=
  match Constr.Unsafe.kind f with
  | Constr.Unsafe.Constant _ _ => Constr.equal f r
  | Constr.Unsafe.Constructor _ _ => Constr.equal f r
  | _ => false
  end.
Ltac2 cn_abs (acc : (constr * ident) list ref) (base : ident) (t : constr) : constr :=
  match List.find_opt (fun (u, _) => Constr.equal u t) (acc.(contents)) with
  | Some (_, id) => Control.hyp id
  | None =>
      let id := Fresh.in_goal base in
      Std.pose (Some id) t;
      acc.(contents) := (t, id) :: acc.(contents);
      Control.hyp id
  end.
Ltac2 rec cn_walk (acc : (constr * ident) list ref) (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      let n := Array.length args in
      if (if Int.equal n 1 then cn_head_is f 'le_bytes_to_word else false) then cn_abs acc @jw t
      else if (if Int.equal n 4 then (if cn_head_is f '@nth then Constr.equal (Array.get args 1) 'O else false) else false) then cn_abs acc @jb t
      else if (if Int.equal n 2 then cn_head_is f 'CB else false) then
        (let b := Array.get args 1 in
         match Constr.Unsafe.kind b with
         | Constr.Unsafe.App g gargs =>
             if (if Int.equal (Array.length gargs) 3 then cn_head_is g '@firstn else false)
             then Constr.Unsafe.make (Constr.Unsafe.App f (Array.of_list [Array.get args 0; cn_abs acc @jbl b]))
             else t
         | _ => t
         end)
      else Constr.Unsafe.make (Constr.Unsafe.App f (Array.map (cn_walk acc) args))
  | _ => t
  end.
Ltac2 chop_names2 (h : ident) : unit :=
  let acc := { contents := [] } in
  let ty := Constr.type (Control.hyp h) in
  let ty' := cn_walk acc ty in
  match acc.(contents) with
  | [] => ()
  | l => Std.change None (fun _ => ty') { Std.on_hyps := Some [(h, Std.AllOccurrences, Std.InHyp)]; Std.on_concl := Std.NoOccurrences };
         Std.clearbody (List.map (fun (_, id) => id) l)
  end.
Ltac2 chop_names1 (h : Ltac1.t) : unit :=
  match Ltac1.to_ident h with
  | Some id => chop_names2 id
  | None =>
      match Ltac1.to_constr h with
      | Some c => (match Constr.Unsafe.kind c with Constr.Unsafe.Var id => chop_names2 id | _ => Control.zero (Tactic_failure (Some (Message.of_string "chop_names: not a hypothesis"))) end)
      | None => Control.zero (Tactic_failure (Some (Message.of_string "chop_names: not a hypothesis")))
      end
  end.
Ltac chop_names H := let f := ltac2:(h |- chop_names1 h) in f H.
End U2ABlob.

Module U2AStore.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells MemAnd3More.Exec.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import U2AArrAnd3More.U2AArr.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac farr_store_extra m a bs n Hn Ha Hl :=
  repeat match goal with
  | H : f16arr ?segs m ?A2 ?k ?f |- _ =>
      first [ apply (f16arr_frame segs m A2 k f a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; lia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : f32arr ?segs m ?A2 ?k ?f |- _ =>
      first [ apply (f32arr_frame segs m A2 k f a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; lia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : f8arr ?segs m ?A2 ?k ?f |- _ =>
      first [ apply (f8arr_frame segs m A2 k f a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; lia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.

Ltac farr_call_extra segs W m m' MU WM :=
  repeat match goal with
  | H : f16arr segs m ?A2 ?k ?f |- _ =>
      first [ apply (f16arr_transport segs W m m' A2 k f) in H; [ | exact MU | exact WM | cbn [disjoint_from]; repeat split; try exact I; lia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : f32arr segs m ?A2 ?k ?f |- _ =>
      first [ apply (f32arr_transport segs W m m' A2 k f) in H; [ | exact MU | exact WM | cbn [disjoint_from]; repeat split; try exact I; lia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : f8arr segs m ?A2 ?k ?f |- _ =>
      first [ apply (f8arr_transport segs W m m' A2 k f) in H; [ | exact MU | exact WM | cbn [disjoint_from]; repeat split; try exact I; lia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  end.
End U2AStore.
