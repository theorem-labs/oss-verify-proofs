(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require line loads asan_agrees_alloc_forced_only/Lib/ExElim.v, word for word
   the text of this library's ClsW/Lib/ExElim.v, which is deleted; its Require sentences load
   asan_agrees_alloc_forced_only/Lib/PropExec.v, asan_agrees_alloc_forced_only/Lib/MState.v,
   asan_agrees_alloc_forced_only/Lib/Mem.v, asan_agrees_alloc_forced_only/Lib/Cells.v,
   asan_agrees_alloc_forced_only/Lib/Exec.v, asan_agrees_alloc_forced_only/Lib/Step.v,
   asan_agrees_alloc_forced_only/Lib/Frame.v, asan_agrees_alloc_forced_only/Lib/Arr.v,
   asan_agrees_alloc_forced_only/Lib/Image.v, asan_agrees_alloc_forced_only/Lib/StepDiet.v and
   asan_agrees_alloc_forced_only/Lib/StepFast.v in place of deleted copies of the same code; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 52 section lemmas; 2 duplicate tactics deleted (one copy of each is kept in
   asan_agrees_alloc_forced_only/Lib/Tac.v). *)
(* Modified by Theorem Labs, 2026-12: its redefinitions of is_concrete_map, map_cbv_get, map_cbv_set, solve_load,
   transport_chunks, mem_after_store and mem_after_store_opt made Local; names for the bodies it gives is_concrete_map,
   map_cbv_get, map_cbv_set, solve_load, transport_chunks, mem_after_store and mem_after_store_opt; 3 Local
   redefinitions of tactics from Stdlib's Zify and PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences load asan_agrees_alloc_forced_only/Lib/ITree.v,
   asan_agrees_alloc_forced_only/Lib/Nodes.v and asan_agrees_alloc_forced_only/Lib/Decode.v in place of
   deleted copies of the same code (the sentence is split, its names in the same order); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 25 section lemmas; 2 duplicate definitions and a duplicate tactic deleted (one copy of each is
   kept in asan_agrees_alloc_forced_only/Lib/SysStep.v). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads asan_agrees_alloc_forced_only/Lib/PropExec.v,
   asan_agrees_alloc_forced_only/Lib/MState.v, asan_agrees_alloc_forced_only/Lib/Mem.v,
   asan_agrees_alloc_forced_only/Lib/Cells.v, asan_agrees_alloc_forced_only/Lib/Exec.v,
   asan_agrees_alloc_forced_only/Lib/Step.v, asan_agrees_alloc_forced_only/Lib/Frame.v and
   asan_agrees_alloc_forced_only/Lib/Arr.v in place of deleted copies of the same code (the sentence is split,
   its names in the same order); the body of each of its 2 lia tactics is a named tactic that other files call; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Lib/Tac.v, SHA-256
   957f4288b5c7dd6b756d532f6bca8d213b9977c2c12b4e56f48517eb746b6142 and
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Lib/SysStep.v, SHA-256
   50f3d1fe01ba70177736c981bc835968ade3fffc3b9122682dd0e3bfb64ab37f and
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Lib/StoreFast.v, SHA-256
   46e00835409b425d21ad5cdf4965099697c8e30e06a93b219033e1672b4206c1; 3 files joined in one, each a module with its old
   name; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Lib/TacAnd2More.v, SHA-256
   25725c161f50bde6f37ac2858a9ba81c0bed8adafebbdc989a75ffb7ecd371ca; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them TacAnd2More.<module>: Tac, SysStep,
   StoreFast. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Fs LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Checks.ExecutableSpecs.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr
  MachineSteps_FastStepsAndStepDiet ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module Tac.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Export MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr RegsEquivAnd2More.Image.
Export MachineSteps_FastStepsAndStepDiet.StepDiet.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Ltac is_concrete_map_of_tac_2 R :=
  lazymatch R with
  | TNode _ _ _ => idtac
  | TEmpty => idtac
  | mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  end.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac_2 R.
Ltac map_cbv_get_of_tac_2 :=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tget mkR] in g in set_concl g'.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac_2.
Ltac map_cbv_set_of_tac_2 :=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tset mkR] in g in set_concl g'.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac_2.

Ltac solve_load_image :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] =>
      let E := addr_expr a in
      let Ez := zlit E in
      lazymatch goal with
      | HI : mem_inv segs m |- _ =>
          let obs := eval vm_compute in (image_bytes segs Ez n) in
          lazymatch obs with
          | Some ?bs =>
              let RO := fresh "ROimg" in
              assert (RO : ro_cells segs m Ez [CB n bs])
                by (apply (ro_cells_image segs m Ez bs HI); [vm_compute; reflexivity | lia | cbn; lia]);
              rewrite (ro_cells_read_at segs m Ez [CB n bs] 0%nat (CB n bs) n a RO)
                by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac]);
              clear RO; load_post
          | None => fail "no readable image bytes at" Ez
          end
      end
  end.
Ltac solve_load_of_tac_2 := first [ solve_load_base | solve_load_image ].
Local Ltac solve_load ::= solve_load_of_tac_2.

Ltac simpl_arr_sizes := rewrite ?u32s_length, ?u64s_length, ?upd_length in *.



Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition dfact (P : Prop) : Prop := P.

Record ibnd := IB { ib_l : option Z; ib_h : option Z; ib_L : option Z; ib_U : option Z; ib_PQ : option (Z * Z) }.

Definition opt_holds (o : option Z) (P : Z -> Prop) : Prop :=
  match o with Some z => P z | None => True end.

Definition ib_ok (X lo hi : Z) (b : ibnd) : Prop :=
  opt_holds (ib_l b) (fun l => lo = X + l)%Z /\ opt_holds (ib_h b) (fun h => hi = X + h)%Z /\
  opt_holds (ib_L b) (fun L => L <= lo)%Z /\ opt_holds (ib_U b) (fun U => hi <= U)%Z /\
  match ib_PQ b with Some (P, Q) => (hi <= P \/ Q <= lo)%Z | None => True end.

Definition opt_leb (x : Z) (o : option Z) : bool := match o with Some z => Z.leb x z | None => false end.
Definition opt_geb (x : Z) (o : option Z) : bool := match o with Some z => Z.leb z x | None => false end.

Definition chk_lit (b : ibnd) (A s : Z) : bool :=
  orb (orb (opt_leb (A + s) (ib_L b)) (opt_geb A (ib_U b)))
      (match ib_PQ b with Some (P, Q) => andb (Z.leb P A) (Z.leb (A + s) Q) | None => false end).
Definition chk_sb (b : ibnd) (c s : Z) : bool := orb (opt_leb (c + s) (ib_l b)) (opt_geb c (ib_h b)).

Lemma chk_lit_sound : forall X lo hi b A s,
  ib_ok X lo hi b -> chk_lit b A s = true -> (A + s <= lo \/ hi <= A)%Z.
Proof.
  intros X lo hi [l h L U PQ] A s (_ & _ & HL & HU & HPQ) Hc. unfold chk_lit in Hc. cbn in *.
  apply Bool.orb_true_iff in Hc. destruct Hc as [Hc|Hc]; [apply Bool.orb_true_iff in Hc; destruct Hc as [Hc|Hc]|].
  - destruct L as [L|]; cbn in *; [|discriminate]. apply Z.leb_le in Hc. lia.
  - destruct U as [U|]; cbn in *; [|discriminate]. apply Z.leb_le in Hc. lia.
  - destruct PQ as [[P Q]|]; [|discriminate]. apply Bool.andb_true_iff in Hc. destruct Hc as [H1 H2].
    apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Lemma chk_sb_sound : forall X lo hi b c s,
  ib_ok X lo hi b -> chk_sb b c s = true -> (X + c + s <= lo \/ hi <= X + c)%Z.
Proof.
  intros X lo hi [l h L U PQ] c s (Hl & Hh & _ & _ & _) Hc. unfold chk_sb in Hc. cbn in *.
  apply Bool.orb_true_iff in Hc. destruct Hc as [Hc|Hc].
  - destruct l as [l|]; cbn in *; [|discriminate]. apply Z.leb_le in Hc. lia.
  - destruct h as [h|]; cbn in *; [|discriminate]. apply Z.leb_le in Hc. lia.
Qed.

Lemma chk_sb0_sound : forall X lo hi b s,
  ib_ok X lo hi b -> chk_sb b 0 s = true -> (X + s <= lo \/ hi <= X)%Z.
Proof. intros X lo hi b s Hb Hc. pose proof (chk_sb_sound X lo hi b 0 s Hb Hc). lia. Qed.

Fixpoint ibs_ok (X : Z) (W : list ivl) (B : list ibnd) : Prop :=
  match W, B with
  | [], [] => True
  | (lo, hi) :: W', b :: B' => ib_ok X lo hi b /\ ibs_ok X W' B'
  | _, _ => False
  end.

Fixpoint chks_lit (B : list ibnd) (A s : Z) : bool :=
  match B with [] => true | b :: B' => andb (chk_lit b A s) (chks_lit B' A s) end.
Fixpoint chks_sb (B : list ibnd) (c s : Z) : bool :=
  match B with [] => true | b :: B' => andb (chk_sb b c s) (chks_sb B' c s) end.

Lemma chks_lit_sound : forall X W B A s, ibs_ok X W B -> chks_lit B A s = true -> disjoint_from W A s.
Proof.
  intros X W. induction W as [|[lo hi] W IH]; intros [|b B] A s Hok Hc; cbn in *; try exact I; try contradiction.
  apply Bool.andb_true_iff in Hc. destruct Hc as [H1 H2]. destruct Hok as [Hb HB].
  split; [eapply chk_lit_sound; eauto | eapply IH; eauto].
Qed.

Lemma chks_sb_sound : forall X W B c s, ibs_ok X W B -> chks_sb B c s = true -> disjoint_from W (X + c) s.
Proof.
  intros X W. induction W as [|[lo hi] W IH]; intros [|b B] c s Hok Hc; cbn in *; try exact I; try contradiction.
  apply Bool.andb_true_iff in Hc. destruct Hc as [H1 H2]. destruct Hok as [Hb HB].
  split; [eapply chk_sb_sound; eauto | eapply IH; eauto].
Qed.

Lemma chks_sb0_sound : forall X W B s, ibs_ok X W B -> chks_sb B 0 s = true -> disjoint_from W X s.
Proof. intros X W B s Hok Hc. pose proof (chks_sb_sound X W B 0 s Hok Hc) as D. rewrite Z.add_0_r in D. exact D. Qed.

Section WithSegs.
Variable segs : list Segment.

Definition store_ctx (a n X : Z) (b : ibnd) : Prop :=
  (0 <= a)%Z /\ (a + n <= 2^64)%Z /\ ib_ok X a (a + n) b.

Lemma store_ctx_intro : forall a n X b,
  (0 <= a)%Z -> (a + n <= 2^64)%Z -> ib_ok X a (a + n) b -> store_ctx a n X b.
Proof using . ltac2:(PinC.pin_clear [@segs]). intros a n X b Ha Hl Hb. exact (conj Ha (conj Hl Hb)). Qed.

Lemma rw_cells_frame_lit : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m A cs ->
  chk_lit b A (Z.of_nat (cells_size cs)) = true ->
  rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A cs (Ha & Hl & Hb) H Hc. apply rw_cells_frame;
  auto. eapply chk_lit_sound; eauto. Qed.

Lemma rw_cells_frame_sb : forall m a bs X b c cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m (X + c) cs ->
  chk_sb b c (Z.of_nat (cells_size cs)) = true ->
  rw_cells segs (write_to_mem m (wa a) bs) (X + c) cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c cs (Ha & Hl & Hb) H Hc. apply rw_cells_frame;
  auto. eapply chk_sb_sound; eauto. Qed.

Lemma rw_cells_frame_sb0 : forall m a bs X b cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m X cs ->
  chk_sb b 0 (Z.of_nat (cells_size cs)) = true ->
  rw_cells segs (write_to_mem m (wa a) bs) X cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b cs (Ha & Hl & Hb) H Hc. apply rw_cells_frame; auto.
  eapply chk_sb0_sound; eauto. Qed.

Lemma rw_cells_frame_h : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> rw_cells segs m A cs ->
  (A + Z.of_nat (cells_size cs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A cs (Ha & Hl & Hb) H Hd. apply rw_cells_frame;
  auto. Qed.

Lemma ro_cells_frame_lit : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m A cs ->
  chk_lit b A (Z.of_nat (cells_size cs)) = true ->
  ro_cells segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A cs (Ha & Hl & Hb) H Hc. apply ro_cells_frame;
  auto. eapply chk_lit_sound; eauto. Qed.
Lemma ro_cells_frame_sb : forall m a bs X b c cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m (X + c) cs ->
  chk_sb b c (Z.of_nat (cells_size cs)) = true ->
  ro_cells segs (write_to_mem m (wa a) bs) (X + c) cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c cs (Ha & Hl & Hb) H Hc. apply ro_cells_frame;
  auto. eapply chk_sb_sound; eauto. Qed.
Lemma ro_cells_frame_sb0 : forall m a bs X b cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m X cs ->
  chk_sb b 0 (Z.of_nat (cells_size cs)) = true ->
  ro_cells segs (write_to_mem m (wa a) bs) X cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b cs (Ha & Hl & Hb) H Hc. apply ro_cells_frame; auto.
  eapply chk_sb0_sound; eauto. Qed.
Lemma ro_cells_frame_h : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> ro_cells segs m A cs ->
  (A + Z.of_nat (cells_size cs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  ro_cells segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A cs (Ha & Hl & Hb) H Hd. apply ro_cells_frame;
  auto. Qed.

Lemma bytes_at_write_other_lit : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m A cs ->
  chk_lit b A (Z.of_nat (length cs)) = true ->
  bytes_at segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A cs (Ha & Hl & Hb) H Hc. apply
  bytes_at_write_other; auto. eapply chk_lit_sound; eauto. Qed.
Lemma bytes_at_write_other_sb : forall m a bs X b c cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m (X + c) cs ->
  chk_sb b c (Z.of_nat (length cs)) = true ->
  bytes_at segs (write_to_mem m (wa a) bs) (X + c) cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c cs (Ha & Hl & Hb) H Hc. apply
  bytes_at_write_other; auto. eapply chk_sb_sound; eauto. Qed.
Lemma bytes_at_write_other_sb0 : forall m a bs X b cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m X cs ->
  chk_sb b 0 (Z.of_nat (length cs)) = true ->
  bytes_at segs (write_to_mem m (wa a) bs) X cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b cs (Ha & Hl & Hb) H Hc. apply bytes_at_write_other;
  auto. eapply chk_sb0_sound; eauto. Qed.
Lemma bytes_at_write_other_h : forall m a bs X b A cs,
  store_ctx a (Z.of_nat (length bs)) X b -> bytes_at segs m A cs ->
  (A + Z.of_nat (length cs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  bytes_at segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A cs (Ha & Hl & Hb) H Hd. apply
  bytes_at_write_other; auto. Qed.

Lemma u8arr_frame_lit : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m A xs ->
  chk_lit b A (Z.of_nat (length xs)) = true ->
  u8arr segs (write_to_mem m (wa a) bs) A xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A xs (Ha & Hl & Hb) H Hc. apply u8arr_frame; auto.
  eapply chk_lit_sound; eauto. Qed.
Lemma u8arr_frame_sb : forall m a bs X b c xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m (X + c) xs ->
  chk_sb b c (Z.of_nat (length xs)) = true ->
  u8arr segs (write_to_mem m (wa a) bs) (X + c) xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c xs (Ha & Hl & Hb) H Hc. apply u8arr_frame; auto.
  eapply chk_sb_sound; eauto. Qed.
Lemma u8arr_frame_sb0 : forall m a bs X b xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m X xs ->
  chk_sb b 0 (Z.of_nat (length xs)) = true ->
  u8arr segs (write_to_mem m (wa a) bs) X xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b xs (Ha & Hl & Hb) H Hc. apply u8arr_frame; auto.
  eapply chk_sb0_sound; eauto. Qed.
Lemma u8arr_frame_h : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8arr segs m A xs ->
  (A + Z.of_nat (length xs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u8arr segs (write_to_mem m (wa a) bs) A xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A xs (Ha & Hl & Hb) H Hd. apply u8arr_frame; auto.
  Qed.

Lemma u32arr_frame_lit : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m A ws ->
  chk_lit b A (4 * Z.of_nat (length ws)) = true ->
  u32arr segs (write_to_mem m (wa a) bs) A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A ws (Ha & Hl & Hb) H Hc. apply u32arr_frame; auto.
  eapply chk_lit_sound; eauto. Qed.
Lemma u32arr_frame_sb : forall m a bs X b c ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m (X + c) ws ->
  chk_sb b c (4 * Z.of_nat (length ws)) = true ->
  u32arr segs (write_to_mem m (wa a) bs) (X + c) ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c ws (Ha & Hl & Hb) H Hc. apply u32arr_frame; auto.
  eapply chk_sb_sound; eauto. Qed.
Lemma u32arr_frame_sb0 : forall m a bs X b ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m X ws ->
  chk_sb b 0 (4 * Z.of_nat (length ws)) = true ->
  u32arr segs (write_to_mem m (wa a) bs) X ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b ws (Ha & Hl & Hb) H Hc. apply u32arr_frame; auto.
  eapply chk_sb0_sound; eauto. Qed.
Lemma u32arr_frame_h : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u32arr segs m A ws ->
  (A + 4 * Z.of_nat (length ws) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u32arr segs (write_to_mem m (wa a) bs) A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A ws (Ha & Hl & Hb) H Hd. apply u32arr_frame; auto.
  Qed.

Lemma u64arr_frame_lit : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m A ws ->
  chk_lit b A (8 * Z.of_nat (length ws)) = true ->
  u64arr segs (write_to_mem m (wa a) bs) A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A ws (Ha & Hl & Hb) H Hc. apply u64arr_frame; auto.
  eapply chk_lit_sound; eauto. Qed.
Lemma u64arr_frame_sb : forall m a bs X b c ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m (X + c) ws ->
  chk_sb b c (8 * Z.of_nat (length ws)) = true ->
  u64arr segs (write_to_mem m (wa a) bs) (X + c) ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c ws (Ha & Hl & Hb) H Hc. apply u64arr_frame; auto.
  eapply chk_sb_sound; eauto. Qed.
Lemma u64arr_frame_sb0 : forall m a bs X b ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m X ws ->
  chk_sb b 0 (8 * Z.of_nat (length ws)) = true ->
  u64arr segs (write_to_mem m (wa a) bs) X ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b ws (Ha & Hl & Hb) H Hc. apply u64arr_frame; auto.
  eapply chk_sb0_sound; eauto. Qed.
Lemma u64arr_frame_h : forall m a bs X b A ws,
  store_ctx a (Z.of_nat (length bs)) X b -> u64arr segs m A ws ->
  (A + 8 * Z.of_nat (length ws) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u64arr segs (write_to_mem m (wa a) bs) A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A ws (Ha & Hl & Hb) H Hd. apply u64arr_frame; auto.
  Qed.

Lemma u8ro_frame_lit : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m A xs ->
  chk_lit b A (Z.of_nat (length xs)) = true ->
  u8ro segs (write_to_mem m (wa a) bs) A xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A xs (Ha & Hl & Hb) H Hc. apply u8ro_frame; auto.
  eapply chk_lit_sound; eauto. Qed.
Lemma u8ro_frame_sb : forall m a bs X b c xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m (X + c) xs ->
  chk_sb b c (Z.of_nat (length xs)) = true ->
  u8ro segs (write_to_mem m (wa a) bs) (X + c) xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b c xs (Ha & Hl & Hb) H Hc. apply u8ro_frame; auto.
  eapply chk_sb_sound; eauto. Qed.
Lemma u8ro_frame_sb0 : forall m a bs X b xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m X xs ->
  chk_sb b 0 (Z.of_nat (length xs)) = true ->
  u8ro segs (write_to_mem m (wa a) bs) X xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b xs (Ha & Hl & Hb) H Hc. apply u8ro_frame; auto.
  eapply chk_sb0_sound; eauto. Qed.
Lemma u8ro_frame_h : forall m a bs X b A xs,
  store_ctx a (Z.of_nat (length bs)) X b -> u8ro segs m A xs ->
  (A + Z.of_nat (length xs) <= a \/ a + Z.of_nat (length bs) <= A)%Z ->
  u8ro segs (write_to_mem m (wa a) bs) A xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs X b A xs (Ha & Hl & Hb) H Hd. apply u8ro_frame; auto.
  Qed.

Lemma stk_write_h : forall m lo hi a bs X b,
  store_ctx a (Z.of_nat (length bs)) X b -> stk segs m lo hi -> stk segs (write_to_mem m (wa a) bs) lo hi.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m lo hi a bs X b (Ha & Hl & Hb) H. apply stk_write; auto. Qed.

Definition call_ctx (m m' : word -> option byte) (X : Z) (B : list ibnd) : Prop :=
  exists W, munch W m m' /\ wmono segs m m' /\ ibs_ok X W B.

Lemma call_ctx_intro : forall W m m' X B,
  munch W m m' -> wmono segs m m' -> ibs_ok X W B -> call_ctx m m' X B.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros W m m0 X B MU WM HB. exists W. exact (conj MU (conj WM HB)).
  Qed.

Lemma bytes_at_transport_lit : forall m m' X B A bs,
  call_ctx m m' X B -> bytes_at segs m A bs -> chks_lit B A (Z.of_nat (length bs)) = true -> bytes_at segs m' A bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A bs (W & MU & WM & HB) H Hc. eapply
  bytes_at_transport; eauto. eapply chks_lit_sound; eauto. Qed.
Lemma bytes_at_transport_sb : forall m m' X B c bs,
  call_ctx m m' X B -> bytes_at segs m (X + c) bs -> chks_sb B c (Z.of_nat (length bs)) = true -> bytes_at segs m' (X + c) bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c bs (W & MU & WM & HB) H Hc. eapply
  bytes_at_transport; eauto. eapply chks_sb_sound; eauto. Qed.
Lemma bytes_at_transport_sb0 : forall m m' X B bs,
  call_ctx m m' X B -> bytes_at segs m X bs -> chks_sb B 0 (Z.of_nat (length bs)) = true -> bytes_at segs m' X bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B bs (W & MU & WM & HB) H Hc. eapply bytes_at_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

Lemma rw_cells_transport_lit : forall m m' X B A cs,
  call_ctx m m' X B -> rw_cells segs m A cs -> chks_lit B A (Z.of_nat (cells_size cs)) = true -> rw_cells segs m' A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A cs (W & MU & WM & HB) H Hc. eapply
  rw_cells_transport; eauto. eapply chks_lit_sound; eauto. Qed.
Lemma rw_cells_transport_sb : forall m m' X B c cs,
  call_ctx m m' X B -> rw_cells segs m (X + c) cs -> chks_sb B c (Z.of_nat (cells_size cs)) = true -> rw_cells segs m' (X + c) cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c cs (W & MU & WM & HB) H Hc. eapply
  rw_cells_transport; eauto. eapply chks_sb_sound; eauto. Qed.
Lemma rw_cells_transport_sb0 : forall m m' X B cs,
  call_ctx m m' X B -> rw_cells segs m X cs -> chks_sb B 0 (Z.of_nat (cells_size cs)) = true -> rw_cells segs m' X cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B cs (W & MU & WM & HB) H Hc. eapply rw_cells_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

Lemma ro_cells_transport_lit : forall m m' X B A cs,
  call_ctx m m' X B -> ro_cells segs m A cs -> chks_lit B A (Z.of_nat (cells_size cs)) = true -> ro_cells segs m' A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A cs (W & MU & WM & HB) H Hc. eapply
  ro_cells_transport; eauto. eapply chks_lit_sound; eauto. Qed.
Lemma ro_cells_transport_sb : forall m m' X B c cs,
  call_ctx m m' X B -> ro_cells segs m (X + c) cs -> chks_sb B c (Z.of_nat (cells_size cs)) = true -> ro_cells segs m' (X + c) cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c cs (W & MU & WM & HB) H Hc. eapply
  ro_cells_transport; eauto. eapply chks_sb_sound; eauto. Qed.
Lemma ro_cells_transport_sb0 : forall m m' X B cs,
  call_ctx m m' X B -> ro_cells segs m X cs -> chks_sb B 0 (Z.of_nat (cells_size cs)) = true -> ro_cells segs m' X cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B cs (W & MU & WM & HB) H Hc. eapply ro_cells_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

Lemma u8arr_transport_lit : forall m m' X B A xs,
  call_ctx m m' X B -> u8arr segs m A xs -> chks_lit B A (Z.of_nat (length xs)) = true -> u8arr segs m' A xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A xs (W & MU & WM & HB) H Hc. eapply u8arr_transport;
  eauto. eapply chks_lit_sound; eauto. Qed.
Lemma u8arr_transport_sb : forall m m' X B c xs,
  call_ctx m m' X B -> u8arr segs m (X + c) xs -> chks_sb B c (Z.of_nat (length xs)) = true -> u8arr segs m' (X + c) xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c xs (W & MU & WM & HB) H Hc. eapply u8arr_transport;
  eauto. eapply chks_sb_sound; eauto. Qed.
Lemma u8arr_transport_sb0 : forall m m' X B xs,
  call_ctx m m' X B -> u8arr segs m X xs -> chks_sb B 0 (Z.of_nat (length xs)) = true -> u8arr segs m' X xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B xs (W & MU & WM & HB) H Hc. eapply u8arr_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

Lemma u32arr_transport_lit : forall m m' X B A ws,
  call_ctx m m' X B -> u32arr segs m A ws -> chks_lit B A (4 * Z.of_nat (length ws)) = true -> u32arr segs m' A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A ws (W & MU & WM & HB) H Hc. eapply u32arr_transport;
  eauto. eapply chks_lit_sound; eauto. Qed.
Lemma u32arr_transport_sb : forall m m' X B c ws,
  call_ctx m m' X B -> u32arr segs m (X + c) ws -> chks_sb B c (4 * Z.of_nat (length ws)) = true -> u32arr segs m' (X + c) ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c ws (W & MU & WM & HB) H Hc. eapply u32arr_transport;
  eauto. eapply chks_sb_sound; eauto. Qed.
Lemma u32arr_transport_sb0 : forall m m' X B ws,
  call_ctx m m' X B -> u32arr segs m X ws -> chks_sb B 0 (4 * Z.of_nat (length ws)) = true -> u32arr segs m' X ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B ws (W & MU & WM & HB) H Hc. eapply u32arr_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

Lemma u64arr_transport_lit : forall m m' X B A ws,
  call_ctx m m' X B -> u64arr segs m A ws -> chks_lit B A (8 * Z.of_nat (length ws)) = true -> u64arr segs m' A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A ws (W & MU & WM & HB) H Hc. eapply u64arr_transport;
  eauto. eapply chks_lit_sound; eauto. Qed.
Lemma u64arr_transport_sb : forall m m' X B c ws,
  call_ctx m m' X B -> u64arr segs m (X + c) ws -> chks_sb B c (8 * Z.of_nat (length ws)) = true -> u64arr segs m' (X + c) ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c ws (W & MU & WM & HB) H Hc. eapply u64arr_transport;
  eauto. eapply chks_sb_sound; eauto. Qed.
Lemma u64arr_transport_sb0 : forall m m' X B ws,
  call_ctx m m' X B -> u64arr segs m X ws -> chks_sb B 0 (8 * Z.of_nat (length ws)) = true -> u64arr segs m' X ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B ws (W & MU & WM & HB) H Hc. eapply u64arr_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

Lemma u8ro_transport_lit : forall m m' X B A xs,
  call_ctx m m' X B -> u8ro segs m A xs -> chks_lit B A (Z.of_nat (length xs)) = true -> u8ro segs m' A xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B A xs (W & MU & WM & HB) H Hc. eapply u8ro_transport;
  eauto. eapply chks_lit_sound; eauto. Qed.
Lemma u8ro_transport_sb : forall m m' X B c xs,
  call_ctx m m' X B -> u8ro segs m (X + c) xs -> chks_sb B c (Z.of_nat (length xs)) = true -> u8ro segs m' (X + c) xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B c xs (W & MU & WM & HB) H Hc. eapply u8ro_transport;
  eauto. eapply chks_sb_sound; eauto. Qed.
Lemma u8ro_transport_sb0 : forall m m' X B xs,
  call_ctx m m' X B -> u8ro segs m X xs -> chks_sb B 0 (Z.of_nat (length xs)) = true -> u8ro segs m' X xs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' X B xs (W & MU & WM & HB) H Hc. eapply u8ro_transport;
  eauto. eapply chks_sb0_sound; eauto. Qed.

End WithSegs.

Lemma munch_write_h : forall W m0 m a bs X b,
  store_ctx a (Z.of_nat (length bs)) X b -> munch W m0 m -> inside W a (Z.of_nat (length bs)) ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof. intros W m0 m a bs X b (Ha & Hl & Hb) H Hin. apply munch_write; auto. Qed.

Lemma store_lb_of_bound : forall A sz k n,
  (0 <= A /\ A + sz <= 2^64)%Z -> andb (Z.leb 0 k) (Z.leb (k + n) sz) = true -> (0 <= A + k)%Z.
Proof. intros A sz k n [H1 H2] Hc. apply Bool.andb_true_iff in Hc. destruct Hc as [Hc _]. apply Z.leb_le in Hc. lia. Qed.
Lemma store_ub_of_bound : forall A sz k n,
  (0 <= A /\ A + sz <= 2^64)%Z -> andb (Z.leb 0 k) (Z.leb (k + n) sz) = true -> (A + k + n <= 2^64)%Z.
Proof. intros A sz k n [H1 H2] Hc. apply Bool.andb_true_iff in Hc. destruct Hc as [_ Hc]. apply Z.leb_le in Hc. lia. Qed.

Record wdesc := WD { wd_l : option Z; wd_h : option Z; wd_lo : option Z; wd_hi : option Z }.
Definition wd_ok (X lo hi : Z) (w : wdesc) : Prop :=
  opt_holds (wd_l w) (fun l => lo = X + l)%Z /\ opt_holds (wd_h w) (fun h => hi = X + h)%Z /\
  opt_holds (wd_lo w) (fun v => lo = v)%Z /\ opt_holds (wd_hi w) (fun v => hi = v)%Z.
Fixpoint wds_ok (X : Z) (W : list ivl) (D : list wdesc) : Prop :=
  match W, D with
  | [], [] => True
  | (lo, hi) :: W', w :: D' => wd_ok X lo hi w /\ wds_ok X W' D'
  | _, _ => False
  end.
Definition chk_inside1 (w : wdesc) (b : ibnd) (n : Z) : bool :=
  orb (match ib_l b, wd_l w, wd_h w with
       | Some d, Some l, Some h => andb (Z.leb l d) (Z.leb (d + n) h)
       | _, _, _ => false
       end)
      (match ib_L b, ib_U b, wd_lo w, wd_hi w with
       | Some L, Some U, Some lo, Some hi => andb (Z.leb lo L) (Z.leb U hi)
       | _, _, _, _ => false
       end).
Fixpoint chk_inside (D : list wdesc) (b : ibnd) (n : Z) : bool :=
  match D with [] => false | w :: D' => orb (chk_inside1 w b n) (chk_inside D' b n) end.

Lemma chk_inside_sound : forall X a n b W D,
  ib_ok X a (a + n) b -> wds_ok X W D -> chk_inside D b n = true -> inside W a n.
Proof.
  intros X a n [l h L U PQ] W. induction W as [|[lo hi] W IH]; intros [|w D] Hb Hok Hc; cbn in *;
    try discriminate; try contradiction.
  destruct Hok as [Hw HD]. apply Bool.orb_true_iff in Hc. destruct Hc as [Hc|Hc]; [left|right; eauto].
  destruct w as [wl wh wlo whi]. destruct Hb as (Hl & Hh & HL & HU & _). destruct Hw as (H1 & H2 & H3 & H4). cbn in *.
  apply Bool.orb_true_iff in Hc. destruct Hc as [Hc|Hc].
  - destruct l as [d|]; [|discriminate]. destruct wl as [wl|]; [|discriminate]. destruct wh as [wh|]; [|discriminate].
    cbn in *. apply Bool.andb_true_iff in Hc. destruct Hc as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2. lia.
  - destruct L as [L|]; [|discriminate]. destruct U as [U|]; [|discriminate].
    destruct wlo as [wlo|]; [|discriminate]. destruct whi as [whi|]; [|discriminate].
    cbn in *. apply Bool.andb_true_iff in Hc. destruct Hc as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2. lia.
Qed.

Lemma munch_write_wd : forall W m0 m a bs X b D,
  store_ctx a (Z.of_nat (length bs)) X b -> wds_ok X W D -> munch W m0 m ->
  chk_inside D b (Z.of_nat (length bs)) = true ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof.
  intros W m0 m a bs X b D (Ha & Hl & Hb) HD H Hc. apply munch_write; auto.
  eapply chk_inside_sound; eauto.
Qed.



Module DietL2.
  Import Ltac2.
  Ltac2 rec is_pos_lit (c : constr) : bool :=
    lazy_match! c with xI ?p => is_pos_lit p | xO ?p => is_pos_lit p | xH => true | _ => false end.
  Ltac2 is_z_lit (c : constr) : bool :=
    lazy_match! c with Z0 => true | Zpos ?p => is_pos_lit p | Zneg ?p => is_pos_lit p | _ => false end.
  Ltac2 size_lit (sz : constr) : constr option :=
    let v := eval cbv beta iota zeta delta
      [cells_size csize length app cbytes cells_bytes le8 le4 le2 le1 word_to_le_bytes Z_to_le_bytes u32s u64s
       Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul Z.add Pos.add] in $sz in
    if is_z_lit v then Some v else None.
  Ltac2 chunk_of (ty : constr) : (constr * constr) option :=
    lazy_match! ty with
    | rw_cells _ _ ?a ?cs => Some (a, constr:(Z.of_nat (cells_size $cs)))
    | ro_cells _ _ ?a ?cs => Some (a, constr:(Z.of_nat (cells_size $cs)))
    | bytes_at _ _ ?a ?bs => Some (a, constr:(Z.of_nat (@length byte $bs)))
    | u8arr _ _ ?a ?bs => Some (a, constr:(Z.of_nat (@length byte $bs)))
    | u8ro _ _ ?a ?bs => Some (a, constr:(Z.of_nat (@length byte $bs)))
    | u32arr _ _ ?a ?ws => Some (a, constr:((4 * Z.of_nat (@length word $ws))%Z))
    | u64arr _ _ ?a ?ws => Some (a, constr:((8 * Z.of_nat (@length word $ws))%Z))
    | _ => None
    end.
  Ltac2 hull () : unit :=
    let cands := List.map_filter (fun h => let (_, _, ty) := h in
        match chunk_of ty with
        | None => None
        | Some p => let (a, sz) := p in
            if is_z_lit a then match size_lit sz with Some s => Some (a, s) | None => None end else None
        end) (Control.hyps ()) in
    match cands with
    | [] => ltac1:(pose (diet_hull := @None (Z * Z)))
    | c :: rest =>
        let (a0, s0) := c in
        let smin := List.fold_left (fun acc c => let (a, _) := c in Std.eval_vm None constr:(Z.min $acc $a)) a0 rest in
        let emax := List.fold_left (fun acc c => let (a, s) := c in Std.eval_vm None constr:(Z.max $acc ($a + $s)%Z))
                      (Std.eval_vm None constr:(($a0 + $s0)%Z)) rest in
        let v := constr:(@Some (Z * Z) ($smin, $emax)) in
        ltac1:(v |- pose (diet_hull := v)) (Ltac1.of_constr v)
    end.
  Ltac2 hull1 () : unit := Control.enter hull.
End DietL2.
Ltac diet_hull k :=
  ltac2:(DietL2.hull1 ());
  lazymatch goal with D := ?v : option (Z * Z) |- _ => clear D; k v end.

Ltac size_lit sz :=
  let v := eval cbv beta iota zeta delta
      [cells_size csize length app cbytes cells_bytes le8 le4 le2 le1 word_to_le_bytes Z_to_le_bytes u32s u64s
       Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul Z.add Pos.add] in sz in
  lazymatch v with Z0 => v | Zpos _ => v | Zneg _ => v end.

Ltac len_term bs :=
  let nT := constr:(Z.of_nat (@length byte bs)) in
  match nT with _ => size_lit nT | _ => nT end.

Ltac zval a :=
  lazymatch a with
  | Z.add ?x ?y => let u := zval x in let v := zval y in eval vm_compute in (u + v)%Z
  | Z.sub ?x ?y => let u := zval x in let v := zval y in eval vm_compute in (u - v)%Z
  | _ => zlit_of a
  end.

Ltac store_ctx_of_facts full a bs Ha Hl hullprover k :=
  let Hd := fresh "dHd" in let HPQ := fresh "dHPQ" in let SC := fresh "dSC" in
  let nT := constr:(Z.of_nat (@length byte bs)) in
  let n := len_term bs in
  sb_split a ltac:(fun X d pfd =>
    try (assert (Hd : dfact (a = (X + d)%Z)) by exact pfd);
    let av := match constr:(tt) with _ => let v := zval a in constr:(@Some Z v) | _ => constr:(@None Z) end in
    lazymatch full with
    | true =>
        lazymatch av with
        | Some _ => idtac
        | None => diet_hull ltac:(fun hv =>
                    lazymatch hv with
                    | Some (?smin, ?emax) => try (assert (HPQ : dfact (a + nT <= smin \/ emax <= a)%Z) by (unfold dfact; hullprover))
                    | None => idtac
                    end)
        end
    | false => idtac
    end;
    let l := lazymatch goal with _ : dfact (a = (X + d)%Z) |- _ => constr:(@Some Z d) | _ => constr:(@None Z) end in
    let h := lazymatch l with
             | Some _ => match n with
                         | Z.of_nat _ => constr:(@None Z)
                         | _ => let e := eval vm_compute in (d + n)%Z in constr:(@Some Z e)
                         end
             | _ => constr:(@None Z)
             end in
    let U := lazymatch av with
             | Some ?v => match n with
                          | Z.of_nat _ => constr:(@None Z)
                          | _ => let e := eval vm_compute in (v + n)%Z in constr:(@Some Z e)
                          end
             | None => constr:(@None Z)
             end in
    let PQ := lazymatch goal with
              | _ : dfact (a + nT <= ?smin \/ ?emax <= a)%Z |- _ => constr:(@Some (Z * Z) (smin, emax))
              | _ => constr:(@None (Z * Z))
              end in
    let b := constr:(IB l h av U PQ) in
    assert (SC : store_ctx a nT X b);
    [ apply store_ctx_intro; [ exact Ha | exact Hl | ];
      cbv beta iota delta [ib_ok opt_holds ib_l ib_h ib_L ib_U ib_PQ];
      split; [ | split; [ | split; [ | split ] ] ];
      [ first [ exact I | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end ]
      | first [ exact I
                      | lazymatch goal with Hf : dfact (a = (X + d)%Z) |- _ =>
                          exact (@eq_trans Z (a + n)%Z (X + d + n)%Z (X + (d + n))%Z
                                 (@f_equal Z Z (fun t => (t + n)%Z) a (X + d)%Z Hf)
                                 (@eq_sym Z (X + (d + n))%Z (X + d + n)%Z (Z.add_assoc X d n)))
                        end ]
      | first [ exact I | lazymatch goal with |- (?v <= _)%Z => exact (Z.le_refl v) end ]
      | first [ exact I | lazymatch goal with |- (_ <= ?v)%Z => exact (Z.le_refl v) end ]
      | first [ exact I | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end ] ]
    | k SC X b;
      try clear SC; try clear HPQ; try clear Hd ]).

Ltac store_ctx_pose full a bs k kfail :=
  let Ha := fresh "dHa" in let Hl := fresh "dHl" in
  let nT := constr:(Z.of_nat (@length byte bs)) in
  tryif (first [ lazymatch a with
                 | (?A0 + ?k)%Z =>
                     lazymatch goal with
                     | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                         pose proof (store_lb_of_bound A0 sz k nT HB (@eq_refl bool true)) as Ha
                     end
                 end
               | assert (Ha : (0 <= a)%Z) by lia ])
  then (
   tryif (first [ lazymatch a with
                  | (?A0 + ?k)%Z =>
                      lazymatch goal with
                      | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                          pose proof (store_ub_of_bound A0 sz k nT HB (@eq_refl bool true)) as Hl
                      end
                  end
                | assert (Hl : (a + nT <= 2^64)%Z) by (simpl_sizes; slia) ])
   then (store_ctx_of_facts full a bs Ha Hl ltac:(simpl_sizes; slia) k; clear Ha Hl)
   else (clear Ha; kfail))
  else kfail.

Ltac tr_lit H lem b A2 sz :=
  is_Zlit A2;
  let s := size_lit sz in
  lazymatch eval vm_compute in (chk_lit b A2 s) with true => idtac end;
  apply lem in H; [ | exact (@eq_refl bool true) ].
Ltac tr_lits H lem B A2 sz :=
  is_Zlit A2;
  let s := size_lit sz in
  lazymatch eval vm_compute in (chks_lit B A2 s) with true => idtac end;
  apply lem in H; [ | exact (@eq_refl bool true) ].
Ltac tr_sb H lem lem0 chk b X A2 sz :=
  let s := size_lit sz in
  lazymatch A2 with
  | Z.add X ?c => is_Zlit c; lazymatch eval vm_compute in (chk b c s) with true => idtac end;
                 apply lem in H; [ | exact (@eq_refl bool true) ]
  | X => lazymatch eval vm_compute in (chk b 0%Z s) with true => idtac end;
         apply lem0 in H; [ | exact (@eq_refl bool true) ]
  end.

Ltac transport_chunks_sc segs m a bs SC X b :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lit H (bytes_at_write_other_lit segs m a bs X b A2 bs2 SC) b A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_write_other_sb segs m a bs X b) (bytes_at_write_other_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_write_other_h segs m a bs X b A2 bs2 SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lit H (rw_cells_frame_lit segs m a bs X b A2 cs2 SC) b A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_frame_sb segs m a bs X b) (rw_cells_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_frame_h segs m a bs X b A2 cs2 SC) in H; [ | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lit H (ro_cells_frame_lit segs m a bs X b A2 cs2 SC) b A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_frame_sb segs m a bs X b) (ro_cells_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_frame_h segs m a bs X b A2 cs2 SC) in H; [ | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lit H (u8arr_frame_lit segs m a bs X b A2 xs SC) b A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_frame_sb segs m a bs X b) (u8arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_frame_h segs m a bs X b A2 xs SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u32arr segs m ?A2 ?ws |- _ =>
      first [ tr_lit H (u32arr_frame_lit segs m a bs X b A2 ws SC) b A2 constr:((4 * Z.of_nat (@length word ws))%Z)
            | tr_sb H (u32arr_frame_sb segs m a bs X b) (u32arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:((4 * Z.of_nat (@length word ws))%Z)
            | apply (u32arr_frame_h segs m a bs X b A2 ws SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u64arr segs m ?A2 ?ws |- _ =>
      first [ tr_lit H (u64arr_frame_lit segs m a bs X b A2 ws SC) b A2 constr:((8 * Z.of_nat (@length word ws))%Z)
            | tr_sb H (u64arr_frame_sb segs m a bs X b) (u64arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:((8 * Z.of_nat (@length word ws))%Z)
            | apply (u64arr_frame_h segs m a bs X b A2 ws SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lit H (u8ro_frame_lit segs m a bs X b A2 xs SC) b A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_frame_sb segs m a bs X b) (u8ro_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_frame_h segs m a bs X b A2 xs SC) in H; [ | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.

Ltac transport_chunks_orig segs m a bs :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_frame segs m A2 xs a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.
Ltac footprint_after_store_orig segs m a bs :=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write Wq mq m a bs) in MU; [ | lia | simpl_sizes; slia | cbn [inside]; simpl_sizes; slia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write segs m loq hiq a bs) in STq; [ | lia | simpl_sizes; slia ]
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Ltac wd_off X e :=
  match e with
  | X => constr:(@Some Z 0%Z)
  | Z.add X ?c => let c' := zlit_of c in constr:(@Some Z c')
  | Z.sub X ?c => let c' := zlit_of c in let v := eval vm_compute in (- c')%Z in constr:(@Some Z v)
  | _ => constr:(@None Z)
  end.
Ltac wd_lit e := match e with _ => let v := zlit_of e in constr:(@Some Z v) | _ => constr:(@None Z) end.
Ltac wdesc_of X W :=
  lazymatch W with
  | nil => constr:(@nil wdesc)
  | cons (?lo, ?hi) ?W' =>
      let l := wd_off X lo in let h := wd_off X hi in
      let vlo := wd_lit lo in let vhi := wd_lit hi in
      let D' := wdesc_of X W' in constr:(@cons wdesc (WD l h vlo vhi) D')
  end.

Ltac footprint_after_store_sc segs m a bs SC X b :=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ let D := wdesc_of X Wq in
              let n := size_lit constr:(Z.of_nat (@length byte bs)) in
              lazymatch eval vm_compute in (chk_inside D b n) with true => idtac end;
              let WDH := fresh "dWD" in
              assert (WDH : wds_ok X Wq D) by
                (cbv beta iota delta [wds_ok wd_ok opt_holds wd_l wd_h wd_lo wd_hi];
                 repeat match goal with |- _ /\ _ => split end;
                 first [ exact I | reflexivity | symmetry; apply Z.add_0_r ]);
              apply (munch_write_wd Wq mq m a bs X b D SC WDH) in MU; [ | exact (@eq_refl bool true) ];
              clear WDH
            | apply (munch_write_h Wq mq m a bs X b SC) in MU; [ | cbn [inside]; simpl_sizes; slia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ => apply (stk_write_h segs m loq hiq a bs X b SC) in STq
  end.

Ltac transport_chunks_of_tac_2 segs m a bs :=
  lazymatch goal with
  | SC : store_ctx a _ ?X ?b |- _ => transport_chunks_sc segs m a bs SC X b
  | _ => store_ctx_pose true a bs ltac:(fun SC X b => transport_chunks_sc segs m a bs SC X b)
                                ltac:(transport_chunks_orig segs m a bs)
  end.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac_2 segs m a bs.
Ltac footprint_after_store segs m a bs :=
  lazymatch goal with
  | SC : store_ctx a _ ?X ?b |- _ => footprint_after_store_sc segs m a bs SC X b
  | _ => store_ctx_pose true a bs ltac:(fun SC X b => footprint_after_store_sc segs m a bs SC X b)
                                ltac:(footprint_after_store_orig segs m a bs)
  end.

Ltac mem_after_store_of_tac_2 :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          store_ctx_pose true (A + Z.of_nat kn)%Z (cbytes c')
            ltac:(fun _ _ _ => transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
                               footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c'))
            ltac:(transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
                  footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c'));
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; clear HB; try clear m; try rename H' into H
        end
    end
  end.
Local Ltac mem_after_store ::= mem_after_store_of_tac_2.

Ltac ib_of_call X lo hi PQ :=
  let l := wd_off X lo in let h := wd_off X hi in
  let L := wd_lit lo in let U := wd_lit hi in
  constr:(IB l h L U PQ).

Ltac ivl_is_lit lo hi := is_zlit_term lo; is_zlit_term hi.

Ltac ibs_of_call X W hv prover k :=
  lazymatch W with
  | nil => k constr:(@nil ibnd) ltac:(idtac)
  | cons (?lo, ?hi) ?W' =>
      let Hn := fresh "dCPQ" in
      (lazymatch hv with
       | Some (?smin, ?emax) =>
           first [ ivl_is_lit lo hi | assert (Hn : dfact (hi <= smin \/ emax <= lo)%Z) by (unfold dfact; prover) | idtac ]
       | None => idtac
       end);
      let PQ := lazymatch hv with
                | Some (?smin, ?emax) =>
                    lazymatch goal with
                    | _ : dfact (hi <= smin \/ emax <= lo)%Z |- _ => constr:(@Some (Z * Z) (smin, emax))
                    | _ => constr:(@None (Z * Z))
                    end
                | None => constr:(@None (Z * Z))
                end in
      let b := ib_of_call X lo hi PQ in
      ibs_of_call X W' hv prover ltac:(fun B' kc => k constr:(@cons ibnd b B') ltac:(kc; try clear Hn))
  end.

Ltac base_of_ivls W :=
  lazymatch W with
  | nil => constr:(0%Z)
  | cons (?lo, ?hi) ?W' =>
      match constr:(tt) with
      | _ => let t := match constr:(tt) with _ => is_zlit_term lo end in
             match constr:(tt) with
             | _ => let t' := match constr:(tt) with _ => is_zlit_term hi end in base_of_ivls W'
             | _ => sb_split hi ltac:(fun X d pf => X)
             end
      | _ => sb_split lo ltac:(fun X d pf => X)
      end
  end.

Ltac call_ctx_pose segs m m' MU WM prover k kfail :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  match constr:(tt) with
  | _ =>
    let X := base_of_ivls W in
    diet_hull ltac:(fun hv =>
      ibs_of_call X W hv prover ltac:(fun B kclear =>
        let CC := fresh "dCC" in
        tryif (assert (CC : call_ctx segs m m' X B);
               [ apply (call_ctx_intro segs W m m' X B MU WM);
                 cbv beta iota delta [ibs_ok ib_ok opt_holds ib_l ib_h ib_L ib_U ib_PQ];
                 repeat match goal with |- _ /\ _ => split end;
                 first [ exact I
                       | lazymatch goal with |- ?G => lazymatch goal with Hf : dfact G |- _ => exact Hf end end
                       | reflexivity | apply Z.le_refl | symmetry; apply Z.add_0_r ]
               | ])
        then (k CC X B; clear CC; kclear)
        else (kclear; kfail)))
  | _ => kfail
  end.

Ltac transport_after_call_orig segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Ltac transport_after_call_cc segs m m' MU WM CC X B :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lits H (bytes_at_transport_lit segs m m' X B A2 bs2 CC) B A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_transport_sb segs m m' X B) (bytes_at_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (rw_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_transport_sb segs m m' X B) (rw_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (ro_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_transport_sb segs m m' X B) (ro_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_transport_sb segs m m' X B) (u8arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u32arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_transport_sb segs m m' X B) (u32arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u64arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_transport_sb segs m m' X B) (u64arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8ro_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_transport_sb segs m m' X B) (u8ro_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Ltac transport_after_call segs m m' MU WM :=
  call_ctx_pose segs m m' MU WM ltac:(lia)
    ltac:(fun CC X B => transport_after_call_cc segs m m' MU WM CC X B)
    ltac:(transport_after_call_orig segs m m' MU WM).

Ltac norm_lit_store_bytes :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           is_Zlit z; change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z))
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           is_Zlit z; change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z))
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) =>
           is_Zlit z; change (Z_to_le_bytes 2 z) with (le2 (Z_to_bv 64 z))
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           is_Zlit z; change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           is_Zlit z; change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]
       end).

Ltac mem_after_store_opt_of_tac_2 :=
  norm_lit_store_bytes;
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ (write_to_mem ?m (wa (?A + Z.of_nat _)) _) _) =>
      match goal with
      | H : rw_cells segs m A _ |- _ => mem_after_store
      | _ => idtac
      end
  | _ => idtac
  end.
Local Ltac mem_after_store_opt ::= mem_after_store_opt_of_tac_2.

Ltac destruct_exs_loop PO :=
  let T := type of PO in let T' := eval hnf in T in
  lazymatch T' with
  | ex _ => let x := fresh "x" in destruct PO as [x PO]; destruct_exs_loop PO
  | _ => idtac
  end.
Ltac destruct_exs PO :=
  diet_run ltac:(idtac; destruct_exs_loop PO) ltac:(idtac; ex_elim_hyp PO; destruct_exs_loop PO).

Ltac destruct_ands PO :=
  lazymatch type of PO with
  | _ /\ _ => let H := fresh "PC" in destruct PO as [H PO]; destruct_ands PO
  | _ => idtac
  end.

Ltac post_call segs m :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;
  try (lazymatch goal with
  | |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      lazymatch eval vm_compute in (andb (Z.leb 0 n) (Z.ltb n 18446744073709551616)) with
      | true => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity)
      | false => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
      end
  end).

Tactic Notation "call" uconstr(SPEC) :=
  lazymatch goal with
  | |- evt ?segs _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [ eapply SPEC | post_call segs m ]
  end.


Ltac carve_frame n ST :=
  lazymatch type of ST with
  | stk ?segs ?m ?lo ?hi =>
      let junk := fresh "junk" in let FR := fresh "FR" in let ST' := fresh "ST" in
      destruct (stk_carve segs m lo hi n ST ltac:(lia)) as [ST' [junk FR]];
      clear ST; rename ST' into ST;
      let z := eval vm_compute in (Z.of_nat n) in
      change (Z.of_nat n) with z in ST, FR;
      repeat match type of FR with
      | context [Z.sub (Z.add ?b ?c) ?d] => is_Zlit c; is_Zlit d; let v := eval vm_compute in (c - d)%Z in
           replace (Z.sub (Z.add b c) d) with (Z.add b v) in * by lia
      | context [Z.sub ?b ?d] => is_Zlit d; let v := eval vm_compute in (- d)%Z in
           replace (Z.sub b d) with (Z.add b v) in * by lia
      end
  end.

Fixpoint mk_CB_cells (sizes : list nat) (bs : list byte) : list cell :=
  match sizes with
  | [] => []
  | s :: sizes' => CB s (firstn s bs) :: mk_CB_cells sizes' (skipn s bs)
  end.

Fixpoint sum_nat (l : list nat) : nat := match l with [] => 0 | x :: l' => x + sum_nat l' end.

Lemma mk_CB_cells_wf : forall sizes bs, length bs = sum_nat sizes -> cells_wf (mk_CB_cells sizes bs).
Proof.
  induction sizes as [|s sizes IH]; intros bs H; cbn; [exact I|].
  cbn in H. split.
  - rewrite firstn_length. lia.
  - apply IH. rewrite skipn_length. lia.
Qed.

Lemma mk_CB_cells_bytes : forall sizes bs, length bs = sum_nat sizes -> cells_bytes (mk_CB_cells sizes bs) = bs.
Proof.
  induction sizes as [|s sizes IH]; intros bs H; cbn in *.
  - destruct bs; [reflexivity| cbn in H; lia].
  - rewrite IH by (rewrite skipn_length; lia). apply firstn_skipn.
Qed.

Lemma mk_CB_cells_size : forall sizes bs, cells_size (mk_CB_cells sizes bs) = sum_nat sizes.
Proof. induction sizes; intros; cbn; [reflexivity|]. rewrite IHsizes. reflexivity. Qed.

Lemma rw_cells_split_CB : forall segs m A pre n junk post sizes,
  rw_cells segs m A (pre ++ CB n junk :: post) -> sum_nat sizes = n ->
  rw_cells segs m A (pre ++ mk_CB_cells sizes junk ++ post).
Proof.
  intros segs m A pre n junk post sizes [[Hwf Hb] Hw] Hs.
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  assert (L : length junk = sum_nat sizes) by lia.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. apply cells_wf_app. split; [apply mk_CB_cells_wf; exact L| exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb. rewrite mk_CB_cells_bytes by exact L. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw. rewrite mk_CB_cells_size, Hs. exact Hw.
Qed.

Ltac finish :=
  apply evt_done;
  lazymatch goal with |- ?P ?ms => try unfold P end;
  hnf;
  repeat (lazymatch goal with |- ex _ => eexists end);
  lazymatch goal with
  | |- _ = _ /\ _ => split; [ reflexivity | ]
  | |- _ = _ => reflexivity
  end;
  repeat match goal with |- _ /\ _ => split end; try assumption.

Ltac release_frame FR ST hi :=
  eapply stk_release in FR; [ | exact ST | lia ];
  clear ST; rename FR into ST;
  cbn [cells_size csize Nat.add] in ST;
  lazymatch type of ST with
  | stk ?segs ?m ?lo ?hi' => replace hi' with hi in ST by lia
  end.

Export MachineSteps_FastStepsAndStepDiet.StepFast.
End Tac.

Module SysStep.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import TacAnd2More.Tac.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma evt_ecall : forall segs (Q : machine_state -> Prop) R F pc fc rv m ro w,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = true ->
  Q (MSsvc R F (Z_to_bv 64 pc) (reg_get R 17) fc rv m ro) ->
  evt segs Q (MS R F (Z_to_bv 64 pc) fc rv m ro).
Proof.
  intros segs Q R F pc fc rv m ro w Hf He HQ.
  eapply evt_step; [|apply evt_done; exact HQ].
  split; [reflexivity|]. rewrite (step_ecall_gen segs R F (Z_to_bv 64 pc) fc rv m ro w Hf He). reflexivity.
Qed.

Ltac step_ecall :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
      let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
      lazymatch fw with
      | Some ?w =>
          apply (evt_ecall segs Q R F pc fc rv m ro w);
          [ vm_compute; reflexivity | vm_compute; reflexivity | simp_regs ]
      | None => fail "no instruction at" pc
      end
  end.


Lemma nret_MSsvc : forall R F pc x8 fc rv m ro r ws zs us ci,
  nret (MSsvc R F pc x8 fc rv m ro) (mkEffectU r ws zs us [] ci)
  = MS (bvmap_set 10 r R) F (pc + Z_to_bv 64 4) fc None (apply_writes (apply_zeros (apply_unmaps m us) zs) ws) ro.
Proof. reflexivity. Qed.

Lemma mkR_set_a0 : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 v,
  bvmap_set 10 v (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 v x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
Proof. reflexivity. Qed.

Lemma apply_mem_none : forall m, apply_writes (apply_zeros (apply_unmaps m []) []) [] = m.
Proof. reflexivity. Qed.

Lemma apply_mem_write : forall m a bs, apply_writes (apply_zeros (apply_unmaps m []) []) [(a, bs)] = write_to_mem m a bs.
Proof. reflexivity. Qed.

Lemma apply_mem_delivered : forall m a bs,
  apply_writes (apply_zeros (apply_unmaps m []) []) (delivered_writes a bs) = write_to_mem m a bs.
Proof. intros m a [|b bs]; reflexivity. Qed.

Definition in_range (a n : Z) (x : word) : bool :=
  (a <=? bv_unsigned x)%Z && (bv_unsigned x <? a + n)%Z.

Lemma apply_zeros_spec : forall m a n x, (0 <= a < 2^64)%Z -> (0 <= n < 2^64)%Z -> (a + n <= 2^64)%Z ->
  apply_zeros m [(wa a, Z_to_bv 64 n)] x = if in_range a n x then Some (Z_to_bv 8 0) else m x.
Proof.
  intros m a n x Ha Hn Han. cbn [apply_zeros zeros_cover existsb fst snd]. unfold in_range.
  rewrite wa_unsigned by lia. rewrite unsigned_lit by lia. rewrite orb_false_r. reflexivity.
Qed.

Lemma apply_unmaps_spec : forall m a n x, (0 <= a < 2^64)%Z -> (0 <= n < 2^64)%Z -> (a + n <= 2^64)%Z ->
  apply_unmaps m [(wa a, Z_to_bv 64 n)] x = if in_range a n x then None else m x.
Proof.
  intros m a n x Ha Hn Han. cbn [apply_unmaps zeros_cover existsb fst snd]. unfold in_range.
  rewrite wa_unsigned by lia. rewrite unsigned_lit by lia. rewrite orb_false_r. reflexivity.
Qed.

Section MemEffects.
Variable segs : list Segment.


Lemma rw_cells_CB_prefix_write : forall m A n junk bs,
  rw_cells segs m A [CB n junk] -> (length bs <= n)%nat ->
  rw_cells segs (write_to_mem m (wa A) bs) A [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)].
Proof using segs. ltac2:(PinC.pin_clear [@segs; @m; @n; @m'; @a; @Ha; @Hn; @Han]).
  intros m A n junk bs [[Hwf Hb] Hw] Hlen. cbn in Hwf. destruct Hwf as [Hj _].
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  split; [split|].
  - cbn. repeat split; try reflexivity. rewrite skipn_length. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    pose proof (bytes_at_write_inside segs m A junk 0 bs Hb ltac:(lia) ltac:(cbn; lia)) as W.
    rewrite Z.add_0_r in W. unfold upd_bytes in W. cbn [firstn app Nat.add] in W. exact W.
  - cbn [cells_size csize]. cbn [cells_size csize] in Hw. replace (length bs + (n - length bs + 0))%nat with (n + 0)%nat by lia.
    apply wr_at_write. exact Hw.
Qed.

Lemma rw_cells_CB_store_ok : forall m A n junk k,
  rw_cells segs m A [CB n junk] -> (k <= n)%nat -> store_ok segs m (wa A) k = true.
Proof using segs. ltac2:(PinC.pin_clear [@segs; @m; @n; @m'; @a; @Ha; @Hn; @Han]).
  intros m A n junk k [_ Hw] Hk. cbn [cells_size csize] in Hw.
  rewrite <- (Z.add_0_r A). apply (wr_at_store_ok segs m A (Z.of_nat (n + 0))); [exact Hw|lia|lia].
Qed.

Lemma mem_inv_syswrite : forall m A n junk bs,
  mem_inv segs m -> rw_cells segs m A [CB n junk] -> (length bs <= n)%nat ->
  mem_inv segs (write_to_mem m (wa A) bs).
Proof using segs. ltac2:(PinC.pin_clear [@segs; @m; @n; @m'; @a; @Ha; @Hn; @Han]).
  intros. apply mem_inv_store; [assumption|]. eapply rw_cells_CB_store_ok; eauto.
Qed.


Section Zeros.
Variables (m : word -> option byte) (a n : Z).
Hypothesis Ha : (0 <= a < 2^64)%Z.
Hypothesis Hn : (0 <= n < 2^64)%Z.
Hypothesis Han : (a + n <= 2^64)%Z.
Let m' := apply_zeros m [(wa a, Z_to_bv 64 n)].

Lemma zeros_outside : forall x, (bv_unsigned x < a \/ a + n <= bv_unsigned x)%Z -> m' x = m x.
Proof using m a n Ha Hn Han. ltac2:(PinC.pin_clear [@m; @a; @n; @Ha; @Hn; @Han; @m'; @segs]).
  intros x Hx. unfold m'. rewrite apply_zeros_spec by assumption. unfold in_range.
  destruct (Z.leb_spec0 a (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + n)); cbn [andb]; try reflexivity. lia.
Qed.

Lemma zeros_inside : forall x, (a <= bv_unsigned x < a + n)%Z -> m' x = Some (Z_to_bv 8 0).
Proof using m a n Ha Hn Han. ltac2:(PinC.pin_clear [@m; @a; @n; @Ha; @Hn; @Han; @m'; @segs]).
  intros x Hx. unfold m'. rewrite apply_zeros_spec by assumption. unfold in_range.
  destruct (Z.leb_spec0 a (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + n)); cbn [andb]; try reflexivity; lia.
Qed.

Lemma wview_zeros_mono : forall x, wview segs m x <> None -> wview segs m' x <> None.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros x Hx. unfold wview in *. unfold m'. rewrite apply_zeros_spec by assumption.
  destruct (in_range a n x); [discriminate| exact Hx].
Qed.

Lemma bytes_at_zeros_other : forall A bs,
  bytes_at segs m A bs -> (A + Z.of_nat (length bs) <= a \/ a + n <= A)%Z -> bytes_at segs m' A bs.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A bs (H0 & H1 & H) Hd. split; [lia|]. split; [lia|]. intros i Hi.
  unfold mrd. rewrite zeros_outside. { apply H. exact Hi. } rewrite wa_unsigned by lia. lia.
Qed.

Lemma wr_at_zeros : forall A k, wr_at segs m A k -> wr_at segs m' A k.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']). intros A k (H0 & H1 &
  H). split; [lia|]. split; [lia|]. intros i Hi. apply wview_zeros_mono, H, Hi. Qed.

Lemma rw_cells_zeros_other : forall A cs,
  rw_cells segs m A cs -> (A + Z.of_nat (cells_size cs) <= a \/ a + n <= A)%Z -> rw_cells segs m' A cs.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A cs [[Hwf Hb] Hw] Hd. split; [split; [exact Hwf|]|].
  - apply bytes_at_zeros_other; [exact Hb|]. rewrite cells_bytes_length by assumption. exact Hd.
  - apply wr_at_zeros. exact Hw.
Qed.

Lemma ro_cells_zeros_other : forall A cs,
  ro_cells segs m A cs -> (A + Z.of_nat (cells_size cs) <= a \/ a + n <= A)%Z -> ro_cells segs m' A cs.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A cs [Hwf Hb] Hd. split; [exact Hwf|].
  apply bytes_at_zeros_other; [exact Hb|]. rewrite cells_bytes_length by assumption. exact Hd.
Qed.

Lemma stk_zeros : forall lo hi, stk segs m lo hi -> stk segs m' lo hi.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros lo hi (H0 & H1 & H). split; [lia|]. split; [lia|]. intros x Hx.
  destruct (H x Hx) as [Hw (b & Hb)]. split; [apply wview_zeros_mono; exact Hw|].
  unfold mrd in *. unfold m'. rewrite apply_zeros_spec by assumption.
  destruct (in_range a n (wa x)); [eexists; reflexivity|]. exists b. exact Hb.
Qed.

Lemma munch_zeros : forall W m0, munch W m0 m -> inside W a n -> munch W m0 m'.
Proof using m a n Ha Hn Han. ltac2:(PinC.pin_clear [@m; @a; @n; @Ha; @Hn; @Han; @segs; @m']).
  intros W m0 H Hin x Hx. pose proof (bv_unsigned_in_range 64 x).
  rewrite zeros_outside. { apply H. exact Hx. }
  destruct (Z.ltb_spec0 (bv_unsigned x) a); [lia|].
  destruct (Z.leb_spec0 (a + n) (bv_unsigned x)); [lia|].
  exfalso. eapply (inside_not_outside W a n (bv_unsigned x) Hin); [lia| exact Hx].
Qed.

Lemma wmono_zeros : forall m0, wmono segs m0 m -> wmono segs m0 m'.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']). intros m0 H x Hx.
  apply wview_zeros_mono, H, Hx. Qed.

Lemma mem_inv_zeros : mem_inv segs m -> (forall x : word, (a <= bv_unsigned x < a + n)%Z -> ro_addr segs x = false) -> mem_inv segs m'.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros Hinv Hro x b Hx. unfold m' in Hx. rewrite apply_zeros_spec in Hx by assumption.
  unfold in_range in Hx.
  destruct (Z.leb_spec0 a (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + n)); cbn [andb] in Hx;
    try exact (Hinv _ _ Hx).
  apply Hro. lia.
Qed.

Lemma bytes_at_zeros_new : bytes_at segs m' a (repeat (Z_to_bv 8 0) (Z.to_nat n)).
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  split; [lia|]. rewrite repeat_length. split; [lia|]. intros i Hi.
  unfold mrd. rewrite zeros_inside. 2:{ rewrite wa_unsigned by lia. lia. }
  symmetry. apply nth_error_repeat. exact Hi.
Qed.

Lemma wr_at_zeros_new : wr_at segs m' a n.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite zeros_inside; [discriminate|].
  rewrite wa_unsigned by lia. lia.
Qed.

Lemma rw_cells_zeros_new : rw_cells segs m' a [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  split; [split|].
  - cbn. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_zeros_new.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. apply wr_at_zeros_new.
Qed.

End Zeros.


Section Unmaps.
Variables (m : word -> option byte) (a n : Z).
Hypothesis Ha : (0 <= a < 2^64)%Z.
Hypothesis Hn : (0 <= n < 2^64)%Z.
Hypothesis Han : (a + n <= 2^64)%Z.
Let m' := apply_unmaps m [(wa a, Z_to_bv 64 n)].

Lemma unmaps_outside : forall x, (bv_unsigned x < a \/ a + n <= bv_unsigned x)%Z -> m' x = m x.
Proof using m a n Ha Hn Han. ltac2:(PinC.pin_clear [@m; @a; @n; @Ha; @Hn; @Han; @m'; @segs]).
  intros x Hx. unfold m'. rewrite apply_unmaps_spec by assumption. unfold in_range.
  destruct (Z.leb_spec0 a (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + n)); cbn [andb]; try reflexivity. lia.
Qed.

Lemma bytes_at_unmaps_other : forall A bs,
  bytes_at segs m A bs -> (A + Z.of_nat (length bs) <= a \/ a + n <= A)%Z -> bytes_at segs m' A bs.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A bs (H0 & H1 & H) Hd. split; [lia|]. split; [lia|]. intros i Hi.
  unfold mrd. rewrite unmaps_outside. { apply H. exact Hi. } rewrite wa_unsigned by lia. lia.
Qed.

Lemma wr_at_unmaps_other : forall A k,
  wr_at segs m A k -> (A + k <= a \/ a + n <= A)%Z -> wr_at segs m' A k.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A k (H0 & H1 & H) Hd. split; [lia|]. split; [lia|]. intros i Hi.
  unfold wview. rewrite unmaps_outside. { apply H. exact Hi. } rewrite wa_unsigned by lia. lia.
Qed.

Lemma rw_cells_unmaps_other : forall A cs,
  rw_cells segs m A cs -> (A + Z.of_nat (cells_size cs) <= a \/ a + n <= A)%Z -> rw_cells segs m' A cs.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A cs [[Hwf Hb] Hw] Hd. split; [split; [exact Hwf|]|].
  - apply bytes_at_unmaps_other; [exact Hb|]. rewrite cells_bytes_length by assumption. exact Hd.
  - apply wr_at_unmaps_other; [exact Hw| exact Hd].
Qed.

Lemma ro_cells_unmaps_other : forall A cs,
  ro_cells segs m A cs -> (A + Z.of_nat (cells_size cs) <= a \/ a + n <= A)%Z -> ro_cells segs m' A cs.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros A cs [Hwf Hb] Hd. split; [exact Hwf|].
  apply bytes_at_unmaps_other; [exact Hb|]. rewrite cells_bytes_length by assumption. exact Hd.
Qed.

Lemma stk_unmaps_other : forall lo hi, stk segs m lo hi -> (hi <= a \/ a + n <= lo)%Z -> stk segs m' lo hi.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros lo hi (H0 & H1 & H) Hd. split; [lia|]. split; [lia|]. intros x Hx.
  destruct (H x Hx) as [Hw (b & Hb)].
  assert (E : m' (wa x) = m (wa x)). { apply unmaps_outside. rewrite wa_unsigned by lia. lia. }
  split. { unfold wview in *. rewrite E. exact Hw. } exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

Lemma munch_unmaps : forall W m0, munch W m0 m -> inside W a n -> munch W m0 m'.
Proof using m a n Ha Hn Han. ltac2:(PinC.pin_clear [@m; @a; @n; @Ha; @Hn; @Han; @segs; @m']).
  intros W m0 H Hin x Hx. pose proof (bv_unsigned_in_range 64 x).
  rewrite unmaps_outside. { apply H. exact Hx. }
  destruct (Z.ltb_spec0 (bv_unsigned x) a); [lia|].
  destruct (Z.leb_spec0 (a + n) (bv_unsigned x)); [lia|].
  exfalso. eapply (inside_not_outside W a n (bv_unsigned x) Hin); [lia| exact Hx].
Qed.

Lemma mem_inv_unmaps : mem_inv segs m -> mem_inv segs m'.
Proof using segs m a n Ha Hn Han. ltac2:(PinC.pin_clear [@segs; @m; @a; @n; @Ha; @Hn; @Han; @m']).
  intros Hinv x b Hx. unfold m' in Hx. rewrite apply_unmaps_spec in Hx by assumption.
  destruct (in_range a n x); [discriminate|]. exact (Hinv _ _ Hx).
Qed.

End Unmaps.

End MemEffects.


Lemma rw_cells_wr_at : forall segs m A cs n,
  rw_cells segs m A cs -> (n <= Z.of_nat (cells_size cs))%Z -> wr_at segs m A n.
Proof. intros segs m A cs n [_ (H0 & H1 & H)] Hn. split; [lia|]. split; [lia|]. intros i Hi. apply H. lia. Qed.

Lemma rw_cells_bytes_at : forall segs m A cs, rw_cells segs m A cs -> bytes_at segs m A (cells_bytes cs).
Proof. intros segs m A cs [[_ H] _]. exact H. Qed.

Lemma ro_cells_bytes_at : forall segs m A cs, ro_cells segs m A cs -> bytes_at segs m A (cells_bytes cs).
Proof. intros segs m A cs [_ H]. exact H. Qed.

Ltac at_node_solve :=
  at_node_red; split_spine;
  first [ reflexivity | lia | assumption
        | symmetry; apply Z_to_bv_bv_unsigned
        | lazymatch goal with
          | |- wr_at ?segs ?m ?A ?n =>
              match goal with H : rw_cells segs m A ?cs |- _ =>
                apply (rw_cells_wr_at segs m A cs n H); cbn [cells_size csize]; lia end
          | |- bytes_at ?segs ?m ?A ?bs =>
              match goal with
              | H : rw_cells segs m A ?cs |- _ =>
                apply (bytes_at_ext segs m A _ bs (rw_cells_bytes_at segs m A cs H));
                cbn [cells_bytes cbytes]; rewrite ?app_nil_r; reflexivity
              | H : ro_cells segs m A ?cs |- _ =>
                apply (bytes_at_ext segs m A _ bs (ro_cells_bytes_at segs m A cs H));
                cbn [cells_bytes cbytes]; rewrite ?app_nil_r; reflexivity
              end
          end
        | idtac ].

Ltac sys_mem_write :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (Z_to_bv 64 ?B) ?bs) ?ro) =>
    change (write_to_mem m (Z_to_bv 64 B) bs) with (write_to_mem m (wa B) bs);
    lazymatch goal with
    | H : rw_cells segs m B [CB ?n ?junk] |- _ =>
        let HB := fresh "HB" in
        pose proof (rw_cells_bound segs m B _ H) as HB; cbn [cells_size csize Nat.add] in HB;
        (try lazymatch goal with
         | HI : mem_inv segs m |- _ =>
             let HI' := fresh "MI" in
             pose proof (mem_inv_syswrite segs m B n junk bs HI H ltac:(lia)) as HI'; clear HI; rename HI' into HI
         end);
        let H' := fresh "DST" in
        pose proof (rw_cells_CB_prefix_write segs m B n junk bs H ltac:(lia)) as H';
        clear H;
        transport_chunks segs m B bs;
        footprint_after_store segs m B bs;
        let m' := fresh "m" in
        remember (write_to_mem m (wa B) bs) as m' eqn:Heqm;
        clear Heqm; clear HB; try clear m; rename H' into H
    | _ => fail "sys_mem_write: no hypothesis rw_cells" segs m B "[CB _ _]"
    end
  end.

Lemma apply_mem_zeros : forall m z, apply_writes (apply_zeros (apply_unmaps m []) [z]) [] = apply_zeros m [z].
Proof. reflexivity. Qed.
Lemma apply_mem_unmaps : forall m u, apply_writes (apply_zeros (apply_unmaps m [u]) []) [] = apply_unmaps m [u].
Proof. reflexivity. Qed.

Ltac transport_zeros segs m a n Ha Hn Han :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_zeros_other segs m a n Ha Hn Han A2 bs2) in H; [|simpl_sizes; slia]
            | idtac "note: dropping hypothesis (not provably disjoint from zero-fill):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_zeros segs m a n Ha Hn Han A2 n2) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_zeros_other segs m a n Ha Hn Han A2 cs2) in H; [|simpl_sizes; slia]
            | idtac "note: dropping hypothesis (not provably disjoint from zero-fill):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_zeros_other segs m a n Ha Hn Han A2 cs2) in H; [|simpl_sizes; slia]
            | idtac "note: dropping hypothesis (not provably disjoint from zero-fill):" H; clear H ]
  | H : stk segs m ?lo ?hi |- _ => apply (stk_zeros segs m a n Ha Hn Han lo hi) in H
  | H : munch ?W ?m0 m |- _ =>
      first [ apply (munch_zeros m a n Ha Hn Han W m0) in H; [|cbn [inside]; slia]
            | fail 100 "zero-filled range not inside the declared footprint" ]
  | H : wmono segs ?m0 m |- _ => apply (wmono_zeros segs m a n Ha Hn Han m0) in H
  | H : mem_inv segs m |- _ =>
      let H' := fresh "MI" in
      assert (H' : mem_inv segs (apply_zeros m [(wa a, Z_to_bv 64 n)]))
        by (apply (mem_inv_zeros segs m a n Ha Hn Han H); first [assumption | intros; shelve]);
      clear H
  end.

Ltac sys_mem_zeros :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (apply_zeros ?m [(?A, Z_to_bv 64 ?n)]) ?ro) =>
    let a := lazymatch A with wa ?a => a | Z_to_bv 64 ?a => a end in
    change (apply_zeros m [(A, Z_to_bv 64 n)]) with (apply_zeros m [(wa a, Z_to_bv 64 n)]);
    let Ha := fresh "Hza" in let Hn := fresh "Hzn" in let Han := fresh "Hzan" in
    assert (Ha : (0 <= a < 2^64)%Z) by lia;
    assert (Hn : (0 <= n < 2^64)%Z) by lia;
    assert (Han : (a + n <= 2^64)%Z) by lia;
    transport_zeros segs m a n Ha Hn Han;
    let Z' := fresh "ZNEW" in
    pose proof (rw_cells_zeros_new segs m a n Ha Hn Han) as Z';
    let m' := fresh "m" in
    remember (apply_zeros m [(wa a, Z_to_bv 64 n)]) as m' eqn:Heqm;
    clear Heqm Ha Hn Han; try clear m
  end.

Ltac transport_unmaps segs m a n Ha Hn Han :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_unmaps_other segs m a n Ha Hn Han A2 bs2) in H; [|simpl_sizes; slia]
            | idtac "note: dropping hypothesis (inside unmapped range):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ =>
      first [ apply (wr_at_unmaps_other segs m a n Ha Hn Han A2 n2) in H; [|slia]
            | idtac "note: dropping hypothesis (inside unmapped range):" H; clear H ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_unmaps_other segs m a n Ha Hn Han A2 cs2) in H; [|simpl_sizes; slia]
            | idtac "note: dropping hypothesis (inside unmapped range):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_unmaps_other segs m a n Ha Hn Han A2 cs2) in H; [|simpl_sizes; slia]
            | idtac "note: dropping hypothesis (inside unmapped range):" H; clear H ]
  | H : stk segs m ?lo ?hi |- _ =>
      first [ apply (stk_unmaps_other segs m a n Ha Hn Han lo hi) in H; [|slia]
            | idtac "note: dropping hypothesis (inside unmapped range):" H; clear H ]
  | H : munch ?W ?m0 m |- _ =>
      first [ apply (munch_unmaps m a n Ha Hn Han W m0) in H; [|cbn [inside]; slia]
            | fail 100 "unmapped range not inside the declared footprint" ]
  | H : wmono segs ?m0 m |- _ => idtac "note: dropping wmono (not preserved by an unmap):" H; clear H
  | H : mem_inv segs m |- _ => apply (mem_inv_unmaps segs m a n Ha Hn Han) in H
  end.

Ltac sys_mem_unmaps :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (apply_unmaps ?m [(?A, Z_to_bv 64 ?n)]) ?ro) =>
    let a := lazymatch A with wa ?a => a | Z_to_bv 64 ?a => a end in
    change (apply_unmaps m [(A, Z_to_bv 64 n)]) with (apply_unmaps m [(wa a, Z_to_bv 64 n)]);
    let Ha := fresh "Hua" in let Hn := fresh "Hun" in let Han := fresh "Huan" in
    assert (Ha : (0 <= a < 2^64)%Z) by lia;
    assert (Hn : (0 <= n < 2^64)%Z) by lia;
    assert (Han : (a + n <= 2^64)%Z) by lia;
    transport_unmaps segs m a n Ha Hn Han;
    let m' := fresh "m" in
    remember (apply_unmaps m [(wa a, Z_to_bv 64 n)]) as m' eqn:Heqm;
    clear Heqm Ha Hn Han; try clear m
  end.

Ltac sys_nret :=
  cbv beta delta [efferr_ci eff0_ci efferr eff0];
  rewrite nret_MSsvc; rewrite ?mkR_set_a0; simp_regs;
  (lazymatch goal with
   | |- evt _ _ (MS _ _ (Z_to_bv 64 ?p + Z_to_bv 64 4) _ _ _ _) =>
       let p' := eval vm_compute in (p + 4)%Z in
       replace (Z_to_bv 64 p + Z_to_bv 64 4 : word) with (Z_to_bv 64 p' : word) by (rewrite lit_add_lit; reflexivity)
   | _ => idtac
   end);
  first [ rewrite apply_mem_none
        | rewrite apply_mem_delivered; sys_mem_write
        | rewrite apply_mem_write; sys_mem_write
        | rewrite apply_mem_zeros; sys_mem_zeros
        | rewrite apply_mem_unmaps; sys_mem_unmaps
        | idtac ].

Lemma swrap32_small : forall z, (-2^31 <= z < 2^31)%Z -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z.
  rewrite Z.mod_small by lia. lia.
Qed.



Lemma stk_lo_nonneg : forall segs m lo hi, stk segs m lo hi -> (0 <= lo)%Z.
Proof. intros segs m lo hi (H & _). exact H. Qed.

Ltac name_sp sp k :=
  let sp1 := fresh "sp" in let E := fresh "Esp" in let H := fresh "Hsp" in
  remember (Z_to_bv 64 (bv_unsigned sp + k)) as sp1 eqn:E;
  assert (H : bv_unsigned sp1 = (bv_unsigned sp + k)%Z)
    by (rewrite E; pose proof (bv_unsigned_in_range 64 sp); unfold bv_modulus in *;
        try match goal with ST : stk _ _ _ _ |- _ => pose proof (stk_lo_nonneg _ _ _ _ ST) end;
        apply unsigned_lit; lia).

Ltac unname_sp :=
  match goal with
  | H : bv_unsigned ?sp1 = (bv_unsigned ?sp + ?k)%Z, E : ?sp1' = Z_to_bv 64 (bv_unsigned ?sp + ?k) |- _ =>
      constr_eq sp1 sp1';
      repeat match goal with K : context [bv_unsigned sp1] |- _ => tryif constr_eq K H then fail else rewrite H in K end;
      try rewrite H; clear H; subst sp1
  end.

Tactic Notation "call_sp" uconstr(SPEC) :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) =>
      name_sp sp k; call SPEC; unname_sp
  | |- evt _ _ (MS (mkR _ (Z_to_bv 64 (bv_unsigned ?sp + ?k)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
      name_sp sp k; call SPEC; unname_sp
  | _ => call SPEC
  end.

Ltac sys_finish :=
  (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
  lazymatch goal with |- ?P ?ms => try unfold P | _ => idtac end;
  hnf;
  repeat (lazymatch goal with |- ex _ => eexists end);
  lazymatch goal with
  | |- _ = _ /\ _ => split; [ cbv delta [mkR]; reflexivity | ]
  | |- _ = _ => cbv delta [mkR]; reflexivity
  end;
  repeat match goal with |- _ /\ _ => split end; try assumption.


Lemma impl_from_evt : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R) Q ms,
  evt segs (fun ms' => impl segs atn t Q ms') ms -> impl segs atn t Q ms.
Proof. intros node segs atn R t Q ms H. eapply impl_evt; [exact H|]. intros ms' H'; exact H'. Qed.

Ltac iprefix := apply impl_from_evt.

Tactic Notation "icall" uconstr(SPEC) :=
  (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
  first [ eapply SPEC
        | eapply impl_epost_mono; [ eapply SPEC | ] ].

Ltac ipost segs :=
  let a := fresh "ans" in let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros a ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch _ ?m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;
  try (let MIname := fresh "MI" in
       lazymatch goal with H : mem_inv segs _ |- _ => rename H into MIname; try rename MIname into MI end);
  repeat match goal with
  | |- context [ret_pc (Z_to_bv 64 ?n)] => is_Zlit n;
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
  end.
End SysStep.

Module StoreFast.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr.
Import TacAnd2More.Tac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition sf_hide (P : Prop) := P.

Module SF2.
  Import Ltac2.
  Ltac2 rec plain_arith (neg : bool) (t : constr) : bool :=
    lazy_match! t with
    | Z.le _ _ => true | Z.lt _ _ => true | Z.ge _ _ => true | Z.gt _ _ => true
    | @eq _ _ _ => true
    | le _ _ => true | lt _ _ => true | ge _ _ => true | gt _ _ => true
    | N.le _ _ => true | N.lt _ _ => true | Z.divide _ _ => true
    | ?a /\ ?b => Bool.and (plain_arith neg a) (plain_arith neg b)
    | True => true | False => true
    | not ?a => Bool.and neg (plain_arith false a)
    | ?a -> False => Bool.and neg (plain_arith false a)
    | _ => false
    end.
  Ltac2 rec arith_logic (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => Bool.and (arith_logic a) (arith_logic b)
    | ?a \/ ?b => Bool.and (arith_logic a) (arith_logic b)
    | ?a <-> ?b => Bool.and (arith_logic a) (arith_logic b)
    | not ?a => arith_logic a
    | ?a -> ?b => Bool.and (arith_logic a) (arith_logic b)
    | _ => plain_arith false t
    end.
  Ltac2 rec vars_of (acc : ident list) (c : constr) : ident list :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Var id => id :: acc
    | Constr.Unsafe.App f args => Array.fold_left vars_of (vars_of acc f) args
    | Constr.Unsafe.Prod b body => vars_of (vars_of acc (Constr.Binder.type b)) body
    | Constr.Unsafe.Lambda b body => vars_of (vars_of acc (Constr.Binder.type b)) body
    | Constr.Unsafe.LetIn b v body => vars_of (vars_of (vars_of acc (Constr.Binder.type b)) v) body
    | Constr.Unsafe.Cast c _ _ => vars_of acc c
    | _ => acc
    end.
  Ltac2 rec meets (xs : ident list) (ys : ident list) : bool :=
    match xs with
    | [] => false
    | x :: xs' => if List.exist (Ident.equal x) ys then true else meets xs' ys
    end.
  Ltac2 bad_heads () : constr list :=
    [constr:(Z.to_nat); constr:(Z.min); constr:(Z.max); constr:(Z.abs); constr:(Nat.sub); constr:(Nat.min);
     constr:(Nat.max); constr:(Z.div); constr:(Z.modulo); constr:(Z.quot); constr:(Z.rem); constr:(Nat.div);
     constr:(Nat.modulo); constr:(Z.pow_pos); constr:(Z.sgn)].
  Ltac2 rec clean (bad : constr list) (c : constr) : bool :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args =>
        if List.exist (Constr.equal f) bad then false
        else if clean bad f then Array.fold_left (fun b a => if b then clean bad a else false) true args else false
    | Constr.Unsafe.Constant _ _ => if List.exist (Constr.equal c) bad then false else true
    | Constr.Unsafe.Prod b body => if clean bad (Constr.Binder.type b) then clean bad body else false
    | Constr.Unsafe.Lambda _ _ => false
    | Constr.Unsafe.Case _ _ _ _ _ => false
    | Constr.Unsafe.LetIn _ _ _ => false
    | _ => true
    end.
  Ltac2 prune_with (keep : constr -> bool) : unit :=
    let hs := Control.hyps () in
    let ids := List.map_filter (fun h => let (id, body, ty) := h in
                  match body with
                  | Some _ => None
                  | None => if arith_logic ty then (if keep ty then None else Some id) else None
                  end) hs in
    match ids with [] => () | _ :: _ => Std.clear ids end.
  Ltac2 prune_plain () : unit := prune_with (fun ty => plain_arith false ty).
  Ltac2 prune_rel () : unit :=
    let bad := bad_heads () in
    let gv := vars_of [] (Control.goal ()) in
    prune_with (fun ty => if plain_arith false ty then clean bad ty
                          else if plain_arith true ty then (if meets (vars_of [] ty) gv then clean bad ty else false)
                          else false).
  Ltac2 prune_plain1 () : unit := Control.enter prune_plain.
  Ltac2 prune_neg () : unit := Control.enter prune_rel.
  Ltac zify_prune_plain := ltac2:(prune_plain1 ()).
  Ltac zify_prune_neg := ltac2:(prune_neg ()).
  Ltac2 hide_poison () : unit :=
    let bad := bad_heads () in
    List.iter (fun h => let (id, body, ty) := h in
      match body with
      | Some _ => ()
      | None =>
          if arith_logic ty then
            (if (if plain_arith false ty then clean bad ty else false) then ()
             else let c := Control.hyp id in
                  ltac1:(c |- lazymatch type of c with ?T => change T with (sf_hide T) in c end) (Ltac1.of_constr c))
          else ()
      end) (Control.hyps ()).
  Ltac2 hide_poison1 () : unit := Control.enter hide_poison.
  Ltac sf_hide_poison := ltac2:(hide_poison1 ()).
End SF2.
Ltac zify_prune_neg := SF2.zify_prune_neg.
Ltac sf_hide_poison := SF2.sf_hide_poison.
Ltac sf_unhide := repeat match goal with H : sf_hide _ |- _ => unfold sf_hide in H end.
Ltac zify_prune_plain := SF2.zify_prune_plain.
Ltac lia3_body := first [ zify_prune_relevant; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia
  zchecker
                   | zify_prune_plain; Zify.zify; xlia zchecker
                   | zify_prune_neg; Zify.zify; xlia zchecker
                   | Zify.zify; xlia zchecker ].
Ltac lia3 := lia3_body.

Ltac tlia_body := first [ zify_prune_relevant; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia
  zchecker
                   | Zify.zify; xlia zchecker
                   | sf_unhide;
                     first [ zify_prune_neg; Zify.zify; xlia zchecker
                           | zify_prune_plain; Zify.zify; xlia zchecker
                           | Zify.zify; xlia zchecker ] ].
Ltac tlia := tlia_body.
Ltac tslia := first [ exact I | tlia | split; [ tlia | exact I ] ].

Section WithSegs.
Variable segs : list Segment.

Lemma bytes_at_write_other_n : forall m a bs c cs (n : Z),
  Z.of_nat (length bs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  bytes_at segs m c cs ->
  (c + Z.of_nat (length cs) <= a \/ a + n <= c)%Z ->
  bytes_at segs (write_to_mem m (wa a) bs) c cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m a bs c cs n <- Ha Hl H Hd. apply bytes_at_write_other;
  assumption. Qed.

Lemma rw_cells_frame_n : forall m A cs (a : Z) bs (n : Z),
  Z.of_nat (length bs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  rw_cells segs m A cs ->
  (A + Z.of_nat (cells_size cs) <= a \/ a + n <= A)%Z ->
  rw_cells segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m A cs a bs n <- Ha Hl H Hd. apply rw_cells_frame; assumption.
  Qed.

Lemma ro_cells_frame_n : forall m A cs (a : Z) bs (n : Z),
  Z.of_nat (length bs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  ro_cells segs m A cs ->
  (A + Z.of_nat (cells_size cs) <= a \/ a + n <= A)%Z ->
  ro_cells segs (write_to_mem m (wa a) bs) A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m A cs a bs n <- Ha Hl H Hd. apply ro_cells_frame; assumption.
  Qed.

Lemma u8arr_frame_n : forall m A bs a xs (n : Z),
  Z.of_nat (length xs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  u8arr segs m A bs ->
  (A + Z.of_nat (length bs) <= a \/ a + n <= A)%Z ->
  u8arr segs (write_to_mem m (wa a) xs) A bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m A bs a xs n <- Ha Hl H Hd. apply u8arr_frame; assumption.
  Qed.

Lemma u32arr_frame_n : forall m A ws a xs (n : Z),
  Z.of_nat (length xs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  u32arr segs m A ws ->
  (A + 4 * Z.of_nat (length ws) <= a \/ a + n <= A)%Z ->
  u32arr segs (write_to_mem m (wa a) xs) A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m A ws a xs n <- Ha Hl H Hd. apply u32arr_frame; assumption.
  Qed.

Lemma u64arr_frame_n : forall m A ws a xs (n : Z),
  Z.of_nat (length xs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  u64arr segs m A ws ->
  (A + 8 * Z.of_nat (length ws) <= a \/ a + n <= A)%Z ->
  u64arr segs (write_to_mem m (wa a) xs) A ws.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m A ws a xs n <- Ha Hl H Hd. apply u64arr_frame; assumption.
  Qed.

Lemma u8ro_frame_n : forall m A bs a xs (n : Z),
  Z.of_nat (length xs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  u8ro segs m A bs ->
  (A + Z.of_nat (length bs) <= a \/ a + n <= A)%Z ->
  u8ro segs (write_to_mem m (wa a) xs) A bs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m A bs a xs n <- Ha Hl H Hd. apply u8ro_frame; assumption. Qed.

Lemma stk_write_n : forall m lo hi a bs (n : Z),
  Z.of_nat (length bs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  stk segs m lo hi -> stk segs (write_to_mem m (wa a) bs) lo hi.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m lo hi a bs n <- Ha Hl H. apply stk_write; assumption. Qed.

End WithSegs.

Lemma munch_write_n : forall W m0 m a bs (n : Z),
  Z.of_nat (length bs) = n -> (0 <= a)%Z -> (a + n <= 2^64)%Z ->
  munch W m0 m -> inside W a n ->
  munch W m0 (write_to_mem m (wa a) bs).
Proof. intros W m0 m a bs n <- Ha Hl H Hin. apply munch_write; assumption. Qed.

Ltac is_natlit n := lazymatch n with O => idtac | S ?k => is_natlit k end.
Ltac cells_spine_closed cs :=
  lazymatch cs with
  | nil => idtac
  | cons ?c ?tl =>
      lazymatch c with C8 _ => idtac | C4 _ => idtac | C2 _ => idtac | C1 _ => idtac | CB ?n _ => is_natlit n end;
      cells_spine_closed tl
  end.
Ltac literal_cell_sizes :=
  repeat match goal with
  | |- context [cells_size ?cs] =>
      cells_spine_closed cs;
      let n := eval cbv [cells_size csize Nat.add] in (cells_size cs) in
      change (cells_size cs) with n
  end.
Ltac literal_cell_sizes_in H :=
  repeat match type of H with
  | context [cells_size ?cs] =>
      cells_spine_closed cs;
      let n := eval cbv [cells_size csize Nat.add] in (cells_size cs) in
      change (cells_size cs) with n in H
  end.

Ltac simpl_sizes_goal :=
  literal_cell_sizes;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  try match goal with |- context [length (le8 _)] => rewrite !length_le8 end;
  try match goal with |- context [length (le4 _)] => rewrite !length_le4 end;
  try match goal with |- context [length (le2 _)] => rewrite !length_le2 end;
  try match goal with |- context [length (le1 _)] => rewrite !length_le1 end;
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Ltac store_facts a bs k :=
  let Hn := fresh "Hn_st" in let Ha := fresh "Ha_st" in let Hl := fresh "Hl_st" in
  let n0 := constr:(Z.of_nat (@length byte bs)) in
  let n1 := eval cbv [length app cbytes cells_bytes le8 le4 le2 le1 word_to_le_bytes Z_to_le_bytes
                      Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in n0 in
  let n := lazymatch n1 with Zpos _ => n1 | Z0 => n1 | _ => n0 end in
  first [ assert (Hn : Z.of_nat (@length byte bs) = n) by exact eq_refl
        | fail "store_facts: length of" bs "vs" n ];
  sf_hide_poison;
  first [ assert (Ha : (0 <= a)%Z) by tlia | sf_unhide; fail "store_facts: 0 <=" a ];
  first [ assert (Hl : (a + n <= 2^64)%Z)
            by first [ tlia | rewrite <- Hn; simpl_sizes; rewrite ?u32s_length, ?u64s_length, ?upd_length; tlia ]
        | sf_unhide; fail "store_facts:" a "+" n "<= 2^64" ];
  k n Hn Ha Hl;
  clear Hn Ha Hl; sf_unhide.

Ltac transport_chunks_extra m a bs n Hn Ha Hl := idtac.
Ltac transport_call_extra segs W m m' MU WM := idtac.

Ltac transport_chunks_with_sc segs m a bs n Hn Ha Hl SC X b :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lit H (bytes_at_write_other_lit segs m a bs X b A2 bs2 SC) b A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_write_other_sb segs m a bs X b) (bytes_at_write_other_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_write_other_n segs m a bs A2 bs2 n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lit H (rw_cells_frame_lit segs m a bs X b A2 cs2 SC) b A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_frame_sb segs m a bs X b) (rw_cells_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_frame_n segs m A2 cs2 a bs n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lit H (ro_cells_frame_lit segs m a bs X b A2 cs2 SC) b A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_frame_sb segs m a bs X b) (ro_cells_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_frame_n segs m A2 cs2 a bs n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lit H (u8arr_frame_lit segs m a bs X b A2 xs SC) b A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_frame_sb segs m a bs X b) (u8arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_frame_n segs m A2 xs a bs n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ tr_lit H (u32arr_frame_lit segs m a bs X b A2 xs SC) b A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_frame_sb segs m a bs X b) (u32arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_frame_n segs m A2 xs a bs n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ tr_lit H (u64arr_frame_lit segs m a bs X b A2 xs SC) b A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_frame_sb segs m a bs X b) (u64arr_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_frame_n segs m A2 xs a bs n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lit H (u8ro_frame_lit segs m a bs X b A2 xs SC) b A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_frame_sb segs m a bs X b) (u8ro_frame_sb0 segs m a bs X b) chk_sb b X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_frame_n segs m A2 xs a bs n Hn Ha Hl) in H; [ | simpl_sizes_goal; tslia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.

Ltac transport_chunks_with segs m a bs n Hn Ha Hl :=
  store_ctx_of_facts true a bs Ha Hl ltac:(simpl_sizes_goal; tslia)
    ltac:(fun SC X b => transport_chunks_with_sc segs m a bs n Hn Ha Hl SC X b);
  transport_chunks_extra m a bs n Hn Ha Hl.

Ltac footprint_after_store_with segs m a bs n Hn Ha Hl :=
  store_ctx_of_facts false a bs Ha Hl ltac:(simpl_sizes_goal; tslia) ltac:(fun SC X b =>
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ let D := wdesc_of X Wq in
              lazymatch eval vm_compute in (chk_inside D b n) with true => idtac end;
              let WDH := fresh "dWD" in
              assert (WDH : wds_ok X Wq D) by
                (cbv beta iota delta [wds_ok wd_ok opt_holds wd_l wd_h wd_lo wd_hi];
                 repeat match goal with |- _ /\ _ => split end;
                 first [ exact I | reflexivity | symmetry; apply Z.add_0_r ]);
              apply (munch_write_wd Wq mq m a bs X b D SC WDH) in MU; [ | exact (@eq_refl bool true) ];
              clear WDH
            | apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; tslia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end).

Ltac transport_chunks_fast segs m a bs :=
  store_facts a bs ltac:(fun n Hn Ha Hl => transport_chunks_with segs m a bs n Hn Ha Hl).

Ltac footprint_after_store_fast segs m a bs :=
  store_facts a bs ltac:(fun n Hn Ha Hl => footprint_after_store_with segs m a bs n Hn Ha Hl).

Ltac mem_after_store_fast :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; literal_cell_sizes_in HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          store_facts (A + Z.of_nat kn)%Z (cbytes c') ltac:(fun n' Hn Ha Hl =>
            transport_chunks_with segs m (A + Z.of_nat kn)%Z (cbytes c') n' Hn Ha Hl;
            footprint_after_store_with segs m (A + Z.of_nat kn)%Z (cbytes c') n' Hn Ha Hl);
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; clear HB; try clear m; try rename H' into H
        end
    end
  end.

Ltac disjoint_goal :=
  cbv [disjoint_from fst snd];
  simpl_sizes_goal;
  tslia.

Ltac transport_after_call_fast_orig segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ unfold sub_fp; cbn [outside];
                  first [ intros; Zify.zify; xlia zchecker
                        | sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
Ltac transport_after_call_fast_cc segs m m' MU WM CC X B :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ tr_lits H (bytes_at_transport_lit segs m m' X B A2 bs2 CC) B A2 constr:(Z.of_nat (@length byte bs2))
            | tr_sb H (bytes_at_transport_sb segs m m' X B) (bytes_at_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte bs2))
            | apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (rw_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (rw_cells_transport_sb segs m m' X B) (rw_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ tr_lits H (ro_cells_transport_lit segs m m' X B A2 cs2 CC) B A2 constr:(Z.of_nat (cells_size cs2))
            | tr_sb H (ro_cells_transport_sb segs m m' X B) (ro_cells_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (cells_size cs2))
            | apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8arr_transport_sb segs m m' X B) (u8arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u32arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u32arr_transport_sb segs m m' X B) (u32arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((4 * Z.of_nat (@length word xs))%Z)
            | apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u64arr_transport_lit segs m m' X B A2 xs CC) B A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | tr_sb H (u64arr_transport_sb segs m m' X B) (u64arr_transport_sb0 segs m m' X B) chks_sb B X A2 constr:((8 * Z.of_nat (@length word xs))%Z)
            | apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ tr_lits H (u8ro_transport_lit segs m m' X B A2 xs CC) B A2 constr:(Z.of_nat (@length byte xs))
            | tr_sb H (u8ro_transport_sb segs m m' X B) (u8ro_transport_sb0 segs m m' X B) chks_sb B X A2 constr:(Z.of_nat (@length byte xs))
            | apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ unfold sub_fp; cbn [outside];
                  first [ intros; Zify.zify; xlia zchecker
                        | sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.


Ltac transport_after_call_fast segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  call_ctx_pose segs m m' MU WM ltac:(tlia)
    ltac:(fun CC X B => transport_after_call_fast_cc segs m m' MU WM CC X B;
                        transport_call_extra segs W m m' MU WM)
    ltac:(sf_unhide; transport_after_call_fast_orig segs m m' MU WM);
  sf_unhide.
End StoreFast.
