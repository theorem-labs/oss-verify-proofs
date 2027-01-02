(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_base.v, SHA-256
   ca0dc808b6508eff8906b50c1b7e0100586413117c6996f4a5c19f887b1729ac and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_ldefs.v, SHA-256
   a1cd42f6879fde01ed46219019ddee0edefd599a144889f72f1725717400b1fa; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_baseAndItB_ldefs.v,
   SHA-256 4eaeb2c4ba8f38cdbc8c691a222c0a9a4d4a3611ddaa9d6aa55b2afb2eea113a; 2 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/It_baseAndIt_ldefs.v,
   SHA-256 7e0c3c6c869f9b9a8da45129445f244dbc7931458831d271ed5870e0175fcf20; with the module paths and addresses of this
   target. *)
(* 2 modules, each named after the file that it was; other files name them It_baseAndIt_ldefs.<module>: ItB_base,
   ItB_ldefs. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr ZifyLit Tac
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees ItCovMathAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More ItAKit U2AKit ItAPureAndItBridgeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require UbFit2.

Module ItB_base.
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
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes RegsEquivAnd2More.Image.
Import StepFAndExecF.ExecF Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees.
Import U2AShadow U2AArrAnd3More.U2AArr ItAKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.UbFit2.
Import STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zx16_small : forall e, 0 <= e < 65536 -> zx16 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e H. unfold zx16. rewrite unsigned_lit by lia. change (2 ^ 16) with 65536. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma sx16_small : forall e, 0 <= e < 32768 -> Common.PropExec.v_lh (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e H. unfold Common.PropExec.v_lh. rewrite unsigned_lit by lia. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 16) with 65536. change (65536 / 2) with 32768.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma shl1_2x : forall v, Z.shiftl v 1 = 2 * v.
Proof. intros v. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. lia. Qed.

Definition A_LBASE : Z := 0x246e0.
Definition A_LEXT  : Z := 0x24740.
Definition A_DBASE : Z := 0x247a0.
Definition A_DEXT  : Z := 0x24800.

Section WithSegs.
Variable segs : list Segment.
Lemma u16ro_read : forall m A ws (i : Z) w a,
  bytes_at segs m A (u16s ws) -> nth_error ws (Z.to_nat i) = Some w -> (0 <= i)%Z -> a = wa (A + 2 * i) ->
  ov_read_bytes segs m a 2 = Some (le2 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i)%Z with (Z.of_nat (2 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m A (u16s ws) (2 * Z.to_nat i) 2 Hb).
  2:{ rewrite Eu, !length_app, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, (skipn_all2 (u16s pre)), Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, (firstn_all2 (le2 w)) by (rewrite length_le2; lia).
  rewrite length_le2, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.
Lemma f16ro_read : forall m A n f (i : Z) a,
  bytes_at segs m A (u16s (fws f n)) -> 0 <= i < Z.of_nat n -> a = wa (A + 2 * i) ->
  ov_read_bytes segs m a 2 = Some (le2 (Z_to_bv 64 (f i))).
Proof.
  intros m A n f i a Hb Hi Ea. eapply (u16ro_read m A (fws f n) i); [exact Hb| | lia| exact Ea].
  rewrite fws_nth by lia. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma f16ro_read_lo : forall m A n f (i : Z) a,
  bytes_at segs m A (u16s (fws f n)) -> 0 <= i < Z.of_nat n -> a = wa (A + 2 * i) ->
  ov_read_bytes segs m a 1 = Some (le1 (Z_to_bv 64 (f i))).
Proof.
  intros m A n f i a Hb Hi ->.
  assert (Hn : nth_error (fws f n) (Z.to_nat i) = Some (Z_to_bv 64 (f i))) by (rewrite fws_nth by lia; rewrite Z2Nat.id by lia; reflexivity).
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i)%Z with (Z.of_nat (2 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m A (u16s (fws f n)) (2 * Z.to_nat i) 1 Hb).
  2:{ rewrite Eu, !length_app, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, (skipn_all2 (u16s pre)), Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app. rewrite length_le2. change (1 - 2)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End WithSegs.

Lemma lbase_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m A_LBASE (u16s (fws (arr_get lbase_a) 31)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold A_LBASE; lia | rewrite u16s_length, fws_length; unfold A_LBASE; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma lext_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m A_LEXT (u16s (fws (arr_get lext_a) 31)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold A_LEXT; lia | rewrite u16s_length, fws_length; unfold A_LEXT; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma dbase_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m A_DBASE (u16s (fws (arr_get dbase_a) 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold A_DBASE; lia | rewrite u16s_length, fws_length; unfold A_DBASE; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma dext_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m A_DEXT (u16s (fws (arr_get dext_a) 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold A_DEXT; lia | rewrite u16s_length, fws_length; unfold A_DEXT; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Lemma lbase_read : forall m i a, mem_inv bsegs m -> 0 <= i < 31 -> a = wa (149216 + 2 * i) ->
  ov_read_bytes bsegs m a 2 = Some (le2 (Z_to_bv 64 (arr_get lbase_a i))).
Proof. intros m i a MI Hi Ha. apply (f16ro_read bsegs m A_LBASE 31 (arr_get lbase_a) i a (lbase_bytes m MI)); [lia| exact Ha]. Qed.
Lemma dbase_read : forall m i a, mem_inv bsegs m -> 0 <= i < 32 -> a = wa (149408 + 2 * i) ->
  ov_read_bytes bsegs m a 2 = Some (le2 (Z_to_bv 64 (arr_get dbase_a i))).
Proof. intros m i a MI Hi Ha. apply (f16ro_read bsegs m A_DBASE 32 (arr_get dbase_a) i a (dbase_bytes m MI)); [lia| exact Ha]. Qed.

Definition tabsh_f (s0 : Z) (last : Z) (v : Z) : Z -> Z := fun s => if Z.eqb s (s0 + last) then v else 0.
Definition it_tabsh (m : word -> option byte) : Prop :=
  shadow_bytes m 2147469532 (2147469532 + 8) (tabsh_f 2147469532 7 6)
  /\ shadow_bytes m 2147469544 (2147469544 + 8) (tabsh_f 2147469544 7 6)
  /\ shadow_bytes m 2147469556 (2147469556 + 8) (fun _ => 0)
  /\ shadow_bytes m 2147469568 (2147469568 + 8) (fun _ => 0).

Lemma tab62_check : forall (m : word -> option byte) T s0 j,
  shadow_bytes m s0 (s0 + 8) (tabsh_f s0 7 6) -> T mod 8 = 0 -> 0 <= T -> s0 = T / 8 + 2147450880 -> 0 <= j < 31 ->
  exists b : byte,
    ov_read_bytes bsegs m (Z_to_bv 64 (Z.shiftr (T + 2 * j) 3 + 2147450880)) 1 = Some [b] /\
    (sval b = 0 \/ (0 < sval b <= 7 /\ (T + 2 * j) mod 8 + 2 - 1 < sval b)).
Proof.
  intros m T s0 j SB T8 T0 ES Hj.
  assert (EA : Z.shiftr (T + 2 * j) 3 + 2147450880 = s0 + j / 4).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. subst s0. Z.div_mod_to_equations. lia. }
  rewrite EA.
  exists (Z_to_bv 8 (tabsh_f s0 7 6 (s0 + j / 4))). split.
  - apply (ov_read1_of_shadow_bytes bsegs m s0 (s0 + 8) _ (s0 + j / 4) SB). Z.div_mod_to_equations. lia.
  - unfold tabsh_f. destruct (Z.eqb_spec (s0 + j / 4) (s0 + 7)) as [E|NE].
    + right. rewrite sval_lit by lia. split; [lia|]. Z.div_mod_to_equations. lia.
    + left. apply sval_zero.
Qed.
Lemma tab64_check : forall (m : word -> option byte) T s0 j,
  shadow_bytes m s0 (s0 + 8) (fun _ => 0) -> T mod 8 = 0 -> 0 <= T -> s0 = T / 8 + 2147450880 -> 0 <= j < 32 ->
  ov_read_bytes bsegs m (Z_to_bv 64 (Z.shiftr (T + 2 * j) 3 + 2147450880)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m T s0 j SB T8 T0 ES Hj.
  assert (EA : Z.shiftr (T + 2 * j) 3 + 2147450880 = s0 + j / 4).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. subst s0. Z.div_mod_to_equations. lia. }
  rewrite EA. apply (ov_read1_of_shadow_bytes bsegs m s0 (s0 + 8) (fun _ => 0) (s0 + j / 4) SB). Z.div_mod_to_equations. lia.
Qed.

Lemma it_tabsh_mu : forall W (m1 m : word -> option byte),
  it_tabsh m1 -> munch W m1 m -> disjoint_from W 2147469532 44 -> it_tabsh m.
Proof.
  intros W m1 m (A & B & C & D) MU DJ. unfold it_tabsh.
  split; [|split; [|split]].
  - apply (shadow_bytes_munch W m1 m _ _ _ A MU). eapply djf_sub; [exact DJ | lia | lia].
  - apply (shadow_bytes_munch W m1 m _ _ _ B MU). eapply djf_sub; [exact DJ | lia | lia].
  - apply (shadow_bytes_munch W m1 m _ _ _ C MU). eapply djf_sub; [exact DJ | lia | lia].
  - apply (shadow_bytes_munch W m1 m _ _ _ D MU). eapply djf_sub; [exact DJ | lia | lia].
Qed.

Notation amem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

Definition bst (SP SPA S F PB LP TY : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word) (pc : Z) (m : amem) : machine_state :=
  MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 (Z_to_bv 64 SP) (Z_to_bv 64 SPA) x10 x11 x12 x13 x14 x15 x16 x17
          (Z_to_bv 64 F) (Z_to_bv 64 PB) (Z_to_bv 64 2147450880) (Z_to_bv 64 (S + 808)) (Z_to_bv 64 LP) (Z_to_bv 64 TY)
          (Z_to_bv 64 (F + 32)) x25 (Z_to_bv 64 (Z.shiftr F 3 + 2147450880)) (Z_to_bv 64 F) x28 x29 x30 x31)
     FR (Z_to_bv 64 pc) fc None m (seg_rom bsegs).

Definition itb_W (SPA S F PB : Z) : list (Z * Z) :=
  [(SPA, SPA + 152); (F + 32, F + 64); (F + 96, F + 128); (PB, PB + 4); (S + 160, S + 168);
   (S + 808, S + 1384); (S + 1384, S + 7160)].

Definition frm19 (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) : list cell :=
  [C8 v0; C8 v8; C8 v16; C8 v24; C8 v32; C8 v40; C8 v48; C8 v56; C8 v64; C8 v72; C8 v80; C8 v88; C8 v96; C8 v104; C8 v112;
   C8 v120; C8 v128; C8 v136; C8 v144].

Definition itb_ctx (RNG : footprint) (SP SPA S F PB top : Z) (m1 : amem) : Prop :=
  (F mod 8 = 0 /\ S mod 8 = 0 /\ 6811648 <= S /\ S + 7176 <= top /\ 6811648 <= F /\ F + 256 <= top /\ top <= SPA /\
   SPA + 152 <= SP /\ SP <= 2 ^ 47 /\ (S + 7176 <= F \/ F + 256 <= S) /\ S + 136 <= PB <= S + 140 /\ PB mod 4 = 0) /\
  (rng RNG SPA 152 /\ rng RNG F 256 /\ rng RNG S 7176 /\ rng RNG (Z.shiftr S 3 + 2147450880) 897 /\
   rng RNG (Z.shiftr F 3 + 2147450880) 32 /\ rng_aimg RNG /\ rng RNG 2147469532 44) /\
  (shadow_bytes m1 (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0) /\
   shadow_bytes m1 (Z.shiftr F 3 + 2147450880 + 4) (Z.shiftr F 3 + 2147450880 + 8) (fun _ => 0) /\
   shadow_bytes m1 (Z.shiftr F 3 + 2147450880 + 12) (Z.shiftr F 3 + 2147450880 + 16) (fun _ => 0) /\
   it_tabsh m1) /\
  (disjoint_from (itb_W SPA S F PB) (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880)) /\
   disjoint_from (itb_W SPA S F PB) (Z.shiftr F 3 + 2147450880 + 4) (Z.shiftr F 3 + 2147450880 + 8 - (Z.shiftr F 3 + 2147450880 + 4)) /\
   disjoint_from (itb_W SPA S F PB) (Z.shiftr F 3 + 2147450880 + 12) (Z.shiftr F 3 + 2147450880 + 16 - (Z.shiftr F 3 + 2147450880 + 12)) /\
   disjoint_from (itb_W SPA S F PB) 2147469532 44).

Definition itb_inv (SPA S F PB : Z) (m1 m : amem)
    (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word)
    (cnt offs lf wf cf : Z -> Z) (next bitsw : word) : Prop :=
  mem_inv bsegs m /\ munch (itb_W SPA S F PB) m1 m /\ wmono bsegs m1 m /\
  rw_cells bsegs m SPA (frm19 v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144) /\
  f16arr bsegs m (F + 32) 16 cnt /\ f16arr bsegs m (F + 96) 16 offs /\
  f16arr bsegs m (S + 168) 320 lf /\ f16arr bsegs m (S + 808) 288 wf /\ f32arr bsegs m (S + 1384) 1444 cf /\
  rw_cells bsegs m (S + 160) [C8 next] /\ rw_cells bsegs m PB [C4 bitsw].

End CANSEC1.

Ltac open_ctx CX :=
  let CX' := fresh "CXc" in pose proof CX as CX';
  let G1 := fresh "G1" in let G2 := fresh "G2" in let G3 := fresh "G3" in let G4 := fresh "G4" in
  and_elim CX' 4%nat; intros G1 G2 G3 G4;
  and_elim G1 12%nat; intros F8 S8 SLO STOP FLO FTOP TOPS SPAS SPHI SEPFS PBR PB4;
  and_elim G2 7%nat; intros RFRM RF RS RSS RSF RI RTS;
  and_elim G3 4%nat; intros SHS SHC SHO SHT;
  and_elim G4 4%nat; intros DJS DJC DJO DJT;
  unfold itb_W in DJS, DJC, DJO, DJT.
Ltac open_inv H :=
  destruct H as (MI & MU & WM & FRM & CNT & OFFS & LENS & WORK & CDS & NEXT & BITS);
  unfold itb_W in MU; unfold frm19 in FRM.

Lemma fupd_arr_set : forall (a : arr) i v j, 0 <= i < arr_len a -> fupd (arr_get a) i v j = arr_get (arr_set a i v) j.
Proof.
  intros a i v j H. unfold fupd. destruct (Z.eqb_spec j i) as [->|NE].
  - rewrite arr_get_set_same by exact H. reflexivity.
  - rewrite arr_get_set_other by (intros E; apply NE; symmetry; exact E). reflexivity.
Qed.
Ltac close_inv := unfold itb_inv, itb_W, frm19; do 10 (split; [assumption|]); assumption.

Ltac ubg :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then ?a else ?b) _ _ _ _) =>
      replace (if c then a else b) with b
        by (let K := fresh "K" in destruct c eqn:K; [exfalso; zify_cond K; rewrite ?fub_land7, ?fub_land3, ?fub_land1 in K; rewrite ?lnot64 in K by lia; first [ lia | Z.div_mod_to_equations; lia ] | reflexivity])
  | |- _ => idtac
  end.
End ItB_base.

Module ItB_ldefs.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure.
Import ItB_base.
Import STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Definition lowS (z : Z) : Z := if z =? 4294967295 then -1 else z.
(* zlib 1.4's CODES case stores null base / extra (sd zero,48(s1); sd zero,16(s1); 1.3.1 stored the work pointer), and a
   new frame word, XFL, the UBSan "extra is not null" flag (slot 56: sd zero for CODES, sd 1 for LENS / DISTS). CODES
   never reads base / extra (every code-length symbol is below match = 20; as in the ASan text). *)
Definition EXA (ty : codetype) (S : Z) : Z := match ty with CODES => 0 | LENS => 149312 | DISTS => 149504 end.
Definition BSA (ty : codetype) (S : Z) : Z := match ty with CODES => 0 | LENS => 149216 | DISTS => 149408 end.
Definition XFL (ty : codetype) : Z := match ty with CODES => 0 | _ => 1 end.
Definition NE (ty : codetype) : Z := match ty with CODES => 288 | LENS => 31 | DISTS => 32 end.
Definition isL (ty : codetype) : Z := match ty with LENS => 1 | _ => 0 end.
Definition isD (ty : codetype) : Z := match ty with DISTS => 1 | _ => 0 end.

Lemma NE_ext_len : forall ty, NE ty = it_ext_len ty 288.
Proof. destruct ty; reflexivity. Qed.
Lemma ty_cases : forall ty S,
  (ty = CODES /\ cty ty = 0 /\ it_match ty = 20 /\ EXA ty S = 0 /\ BSA ty S = 0 /\ NE ty = 288 /\ isL ty = 0 /\ isD ty = 0)
  \/ (ty = LENS /\ cty ty = 1 /\ it_match ty = 257 /\ EXA ty S = 149312 /\ BSA ty S = 149216 /\ NE ty = 31 /\ isL ty = 1 /\ isD ty = 0)
  \/ (ty = DISTS /\ cty ty = 2 /\ it_match ty = 0 /\ EXA ty S = 149504 /\ BSA ty S = 149408 /\ NE ty = 32 /\ isL ty = 0 /\ isD ty = 1).
Proof. intros ty S. destruct ty; [left | right; left | right; right]; repeat split; reflexivity. Qed.

Lemma pow2_le15 : forall k, 0 <= k <= 15 -> 1 <= 2 ^ k <= 32768.
Proof. intros k Hk. split; [apply (Z.pow_le_mono_r 2 0 k); lia | apply (Z.pow_le_mono_r 2 k 15); lia]. Qed.
Lemma ne_pow : forall ty k, 1 <= k <= 15 ->
  it_not_enough ty (itm_used k) = match ty with CODES => false | _ => negb (k <=? 9) end.
Proof.
  intros ty k Hk. rewrite itm_used_pow2 by lia. unfold it_not_enough, ENOUGH_LENS, ENOUGH_DISTS.
  destruct ty; [reflexivity| |].
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in *. lia.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). change (2 ^ 10) with 1024 in *. lia.
  - destruct (Z.leb_spec k 9); cbn [negb].
    + apply Z.ltb_ge. assert (2 ^ k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in *. lia.
    + apply Z.ltb_lt. assert (2 ^ 10 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). change (2 ^ 10) with 1024 in *. lia.
Qed.

Lemma mxmn_facts_g : forall lf lo codes bits, 1 <= mxA lf lo codes ->
  1 <= mnA lf lo codes <= mxA lf lo codes /\ mxA lf lo codes <= 15 /\ 1 <= rootA lf lo codes bits <= 15 /\
  mnA lf lo codes <= rootA lf lo codes bits /\
  rootA lf lo codes bits = (let r := (if bits <? mxA lf lo codes then bits else mxA lf lo codes) in
                            if mnA lf lo codes <? r then r else mnA lf lo codes).
Proof.
  intros lf lo codes bits H1. pose proof (mx_range (cntA lf lo codes)) as MR.
  pose proof (mn_range (cntA lf lo codes) (mxA lf lo codes) ltac:(unfold mxA in *; lia)) as NR.
  unfold rootA, itm_root. unfold mnA in *. unfold mxA in *.
  set (mxv := itm_max (cntA lf lo codes)) in *. set (mnv := itm_min (cntA lf lo codes) mxv) in *.
  destruct (Z.ltb_spec mxv bits); destruct (Z.ltb_spec bits mxv); try lia;
    destruct (Z.ltb_spec mxv mnv); destruct (Z.ltb_spec bits mnv); destruct (Z.ltb_spec mnv mxv); destruct (Z.ltb_spec mnv bits); cbv zeta; lia.
Qed.
Lemma rt_facts : forall lf lo codes bits, 1 <= mxA lf lo codes ->
  1 <= rootA lf lo codes bits <= 15 /\ mnA lf lo codes <= rootA lf lo codes bits <= mxA lf lo codes /\ 1 <= mnA lf lo codes.
Proof.
  intros lf lo codes bits H. pose proof (mxmn_facts_g lf lo codes bits H) as (A & B & D & E & F). cbv zeta in F.
  destruct (Z.ltb_spec bits (mxA lf lo codes)); [destruct (Z.ltb_spec (mnA lf lo codes) bits) | destruct (Z.ltb_spec (mnA lf lo codes) (mxA lf lo codes))]; lia.
Qed.

Lemma sllw_1 : forall k, 0 <= k <= 15 -> bv_swrap 32 (Z.shiftl 1 (k mod 32)) = 2 ^ k.
Proof.
  intros k Hk. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l. pose proof (pow2_le15 k Hk). apply swrap32_small. lia.
Qed.
Lemma srlw_small : forall a b, 0 <= a < 2147483648 -> 0 <= b < 32 ->
  bv_swrap 32 (Z.shiftr (a mod 4294967296) (b mod 32)) = Z.shiftr a b.
Proof.
  intros a b Ha Hb. rewrite !Z.mod_small by lia.
  assert (0 <= Z.shiftr a b <= a).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; [lia | nia]]. }
  apply swrap32_small. lia.
Qed.
Lemma wrap8_mod : forall z, wrap8 z = z mod 256.
Proof. intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma lowS_small : forall z, 0 <= z < 4294967295 -> lowS z = z.
Proof. intros z Hz. unfold lowS. destruct (Z.eqb_spec z 4294967295); [lia | reflexivity]. Qed.
Lemma sextw_lowS : forall z, (z = 4294967295 \/ 0 <= z < 32768) ->
  Z_to_bv 64 (bv_swrap 32 (lowS z mod 18446744073709551616 + 0)) = Z_to_bv 64 (lowS z).
Proof.
  intros z [->|Hz]; [reflexivity|]. rewrite lowS_small by lia. rewrite Z.mod_small by lia. rewrite Z.add_0_r.
  rewrite swrap32_small by lia. reflexivity.
Qed.

Section CANSEC1. Context {rc : runConstT}.

Definition mst (SP SPA S F PB LP TY : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (rt mx : Z) (st : ItSt)
    (x5 x6 x7 x11 x16 x29 x30 x31 : word) (pc : Z) (m : amem) : machine_state :=
  (* the 1.4 combined table loop keeps drop in t0 (1.3.1 a7: li t0,0), len in t1 (1.3.1 s9: mv t1,a2) and huff in t4
     (1.3.1 t3: li t4,0); the 1.3.1 temporaries t0 / t1 / t2 / t4 / t5 / t6 are a7 / t2 / t3 / t5 / t6 / s9 at 1.4. The
     binders keep their 1.3.1 order and meaning (as the ASan text's mst). *)
  bst SP SPA S F PB LP TY gp tp FR fc (Z_to_bv 64 (S + 1384 + 4 * t_next st)) (Z_to_bv 64 (t_drop st)) (Z_to_bv 64 (t_len st)) x6
      (Z_to_bv 64 (S + 808 + 2 * t_sym st)) x11
      (Z_to_bv 64 (t_len st - t_drop st)) (Z_to_bv 64 (Z.shiftr PB 3 + 2147450880))
      (Z_to_bv 64 rt) (Z_to_bv 64 mx) x16 x5 x31 x7 (Z_to_bv 64 (t_huff st)) x29 x30 pc m.

Definition minv (SPA S F PB : Z) (m1 m : amem) (ty : codetype) (rt nx bits : Z) (lf w1 : Z -> Z) (st : ItSt)
    (v0 v8 v16 v56 v128 v136 : word) (of : Z -> Z) : Prop :=
  (* the 1.4 combined frame: extra in slot 16 (1.3.1 48), base in 48 (1.3.1 64), the flag XFL in 56, and the spill v56
     of 1.3.1's slot 56 in 64 (sd a2,64(s1)). The binder v16 stays (unused: slot 16 is extra). *)
  itb_inv SPA S F PB m1 m v0 v8 (Z_to_bv 64 (EXA ty S)) (Z_to_bv 64 (Z.shiftr (S + 160) 3 + 2147450880))
          (Z_to_bv 64 (2 ^ rt - 1)) (Z_to_bv 64 (t_used st)) (Z_to_bv 64 (BSA ty S)) (Z_to_bv 64 (XFL ty)) v56 (Z_to_bv 64 (it_match ty))
          (Z_to_bv 64 (Z.lxor (S + 808) 18446744073709551615)) (Z_to_bv 64 (lowS (t_low st))) (Z_to_bv 64 (t_curr st)) (Z_to_bv 64 (t_sym st))
          (Z_to_bv 64 (Z.lxor (F + 32) 18446744073709551615)) (Z_to_bv 64 (S + 160)) v128 v136 (Z_to_bv 64 F)
          (arr_get (t_count st)) of lf w1 (arr_get (t_tbl st))
          (Z_to_bv 64 (S + 1384 + 4 * nx)) (Z_to_bv 64 bits).

Definition ret_pre (SP SPA S F PB LP TY : Z) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (m1 : amem)
    (r : Z) (lf wf' cf' : Z -> Z) (next' bits' : word) : machine_state -> Prop :=
  fun ms' => exists (m : amem) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word)
                    (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (cnt of : Z -> Z),
    ms' = bst SP SPA S F PB LP TY gp tp FR fc x1 x5 x6 x7 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 0x97a80 m
    /\ itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cnt of lf wf' cf' next' bits'.

End CANSEC1.

Definition spure (work1 : arr) (rt nx : Z) (st : ItSt) : Prop :=
  t_work st = work1 /\ BOX (t_low st = 4294967295 \/ 0 <= t_low st < 32768) /\ BOX (t_drop st = 0 \/ t_drop st = rt) /\
  0 <= t_next st /\ nx <= t_next st /\
  (forall j, 0 <= j < 16 -> 0 <= arr_get (t_count st) j < 65536) /\
  (forall j, 0 <= j < 1444 -> 0 <= arr_get (t_tbl st) j < 4294967296) /\
  arr_len (t_count st) = 16 /\ arr_len (t_tbl st) = 1444.
Ltac open_spure H :=
  let H' := fresh "SPc" in pose proof H as H';
  destruct H' as (WK & LOWR & DROPR & NX0 & NX1 & HCr & HTr & CL & TL).
End ItB_ldefs.
