(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted, and its full names of the deleted file name its replacement; each AS/ file differs from the deleted
   file of the same name only in a comment and, for CatSim and ExitSim, in loading the AS/ files of this group; its
   module alias of PropExec.v names Common/PropExec.v, which holds the code that PropExec.v loads with Require Export;
   the lemma that equated OP.rdn and rdn is removed, as the two name one function; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkP/RegsFull.v, SHA-256
   1dcd6761ab61b8d67cd7954da4bd26605e33ee04be5cd3ff336f4bc54bb2dc62 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkP/BridgeKit.v, SHA-256
   d3f43cbddb3df510a381c20446084c17f21698d7b3ad40808e040a21a859540b; 2 files joined in one, each a module with its old
   name; the target's name and the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkP/RegsFullAndBridgeKit.v, SHA-256
   6965bd2821ee91a687b475ccc0a449fae12df51c2459d1208891bd1393503dcd; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them RegsFullAndBridgeKit.<module>: RegsFull,
   BridgeKit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec RegsEquivAnd2More MemAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  StoreOkAnd2More
  WalkBasics WalkBasicsAndTraceLemmas_SeqExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.

Module RegsFull.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState
  RegsEquivAnd2More.Frame MemAnd3More.Exec RegsEquivAnd2More.RegsEquiv.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition rfull (R : bvmap 5 word) : Prop :=
  exists x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
    R = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.

Lemma rfull_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
  rfull (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
Proof. intros. unfold rfull. do 31 eexists. reflexivity. Qed.

Lemma rfull_set : forall R (k : reg) v, rfull R -> is_x0 k = false -> rfull (bvmap_set k v R).
Proof.
  intros R k v (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->) Hk.
  destruct (reg_of_nat k) as (n & -> & Hn).
  do 32 (destruct n as [|n];
         [ first [ discriminate Hk
                 | unfold rfull; do 31 eexists;
                   lazymatch goal with |- ?L = _ => let L' := eval vm_compute in L in change L with L' end;
                   unfold mkR; reflexivity ] | ]).
  lia.
Qed.


Definition core_full (c : core) : Prop := rfull (c_regs c).

Inductive eff_full : eff -> Prop :=
| FullDone : forall c, core_full c -> eff_full (EDone c)
| FullIllegal : forall c, eff_full (EIllegal c)
| FullDefIllegal : forall c, eff_full (EDefinedIllegal c)
| FullEcall : forall c, eff_full (EEcall c)
| FullEbreak : forall c, eff_full (EEbreak c)
| FullFault : forall c, eff_full (EFault c)
| FullLoad : forall n a k, (forall v, eff_full (k v)) -> eff_full (ELoad n a k)
| FullStore : forall n a v k, eff_full k -> eff_full (EStore n a v k).

Local Ltac core_tac :=
  unfold core_full, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma core_full_rset : forall r v c, core_full c -> core_full (rset r v c).
Proof.
  intros r v [R F p f s] H. core_tac. destruct (is_x0 r) eqn:E; simpl; [exact H| apply rfull_set; assumption].
Qed.
Lemma core_full_fset : forall r v c, core_full c -> core_full (fset r v c).
Proof. intros r v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_pc : forall v c, core_full c -> core_full (with_pc v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_fcsr : forall v c, core_full c -> core_full (with_fcsr v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_with_resv : forall v c, core_full c -> core_full (with_resv v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_accrue : forall fl c, core_full c -> core_full (accrue fl c).
Proof. intros fl [R F p f s] H. core_tac. exact H. Qed.
Lemma core_full_fwrite : forall fmt r v c, core_full c -> core_full (fwrite fmt r v c).
Proof. intros fmt r v c H. destruct fmt; apply core_full_fset; exact H. Qed.
Lemma core_full_inval_resv : forall a c, core_full c -> core_full (inval_resv a c).
Proof.
  intros a [R F p f s] H. core_tac. destruct s as [r|]; [destruct (Z.eqb _ _)|]; simpl; exact H.
Qed.
Lemma core_full_if : forall (b : bool) c1 c2, core_full c1 -> core_full c2 -> core_full (if b then c1 else c2).
Proof. intros [] c1 c2 H1 H2; assumption. Qed.
Lemma core_full_mk : forall R F pc fc rv, rfull R -> core_full (Core R F pc fc rv).
Proof. intros. exact H. Qed.

Local Ltac solve_core HR :=
  repeat first [ apply core_full_rset | apply core_full_fset | apply core_full_with_pc
               | apply core_full_with_fcsr | apply core_full_with_resv | apply core_full_accrue
               | apply core_full_fwrite | apply core_full_inval_resv | apply core_full_if
               | match goal with |- core_full (match ?X with _ => _ end) => destruct X end ];
  apply (core_full_mk _ _ _ _ _ HR).

Local Ltac full_struct HR :=
  repeat first
    [ apply FullDone; solve_core HR
    | apply FullIllegal | apply FullDefIllegal | apply FullEcall | apply FullEbreak | apply FullFault
    | apply FullLoad; intros ?
    | apply FullStore
    | match goal with |- eff_full (match ?X with _ => _ end) => destruct X end
    | match goal with |- eff_full (match ?X with _ => _ end _) => destruct X end ].

Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

Lemma exec_full_core : forall R F pc fc rv sz i, rfull R -> eff_full (exec sz i (Core R F pc fc rv)).
Proof.
  intros R F pc fc rv sz i HR.
  destruct i; unfold_exec; full_struct HR.
Qed.


Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_accesses_full : forall t, eff_full t -> forall m,
  match interp_eff_accesses segs t m with
  | MachineOk r => core_full (fst (access_value _ r))
  | _ => True
  end.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros t H. induction H; intros m; cbn [interp_eff_accesses access_value fst]; auto.
  - (* a declined load is MachineUnmodeled on the vvar range, as in Lib/RegsEquivAnd2More.RegsEquiv *)
    destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|]; [|destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; cbn [access_value] in *; auto.
  - destruct (store_ok segs m a (width_bytes n)); [|exact I].
    specialize (IHeff_full (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; cbn [access_value] in *; auto.
Qed.

Lemma decode_exec_accesses_full : forall ms w, rfull (ms_regs ms) ->
  match decode_exec_accesses segs ms w with
  | MachineOk r => rfull (ms_regs (access_value _ r))
  | _ => True
  end.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros [R F pc svc rv fc m ro] w HR. cbn [ms_regs] in HR.
  unfold decode_exec_accesses. destruct (is_ecall w).
  - cbn. exact HR.
  - destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. cbn [ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom].
    pose proof (interp_eff_accesses_full _ (exec_full_core R F pc fc rv (Z_to_bv 64 isz) i HR) m) as K.
    destruct (interp_eff_accesses segs (exec _ i (Core R F pc fc rv)) m) as [[[c m1] acc]| |]; cbn in *; auto.
Qed.

Lemma step_accesses_full : forall ms, rfull (ms_regs ms) ->
  match RiscvSemantics.step_accesses segs ms with
  | MachineOk r => rfull (ms_regs (access_value _ r))
  | _ => True
  end.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms HR. unfold RiscvSemantics.step_accesses.
  destruct (fetch_word segs (ms_pc ms)); [apply decode_exec_accesses_full; exact HR|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_accesses_full; exact HR|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc ms)); [apply decode_exec_accesses_full; exact HR|].
  unfold fetch_failure.
  (* a pc in the vDSO text is MachineUnmodeled; split every test, as in
     Lib/RegsEquivAnd2More.RegsEquiv *)
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

Theorem step_rfull : forall ms ms', RiscvSemantics.step segs ms = MachineOk ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' HS HR. pose proof (step_accesses_full ms HR) as K.
  unfold RiscvSemantics.step in HS. destruct (RiscvSemantics.step_accesses segs ms) as [r| |]; cbn in HS; try discriminate.
  injection HS as <-. exact K.
Qed.

Theorem msteps_rfull : forall ms ms', msteps segs ms ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms ms' H. induction H as [ms|ms ms1 ms2 [_ HS] _ IH]; intros HR; [exact HR|].
  apply IH. exact (step_rfull _ _ HS HR).
Qed.

End WithSegs.
End RegsFull.

Module BridgeKit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  RegsEquivAnd2More.Frame MemAnd3More.Exec RegsEquivAnd2More.RegsEquiv.
Import RegsFull.

Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(asan_agrees_alloc_forced_only.PropExec.lia_noncert).
Module OP := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Module OC := AsanTraceLemmas_Writes.CatSim.
Module OS := StoreOkAnd2More.StoreOk.
Module OF := WalkBasics.Frame.
Module OH := StoreOkAnd2More.Hoare.
Module OR := WalkBasics.RefMemcpyLib.

Lemma mkst_MS : forall (R F : bvmap 5 word) (pc : word) (fc : bv 32) (m ro : word -> option byte),
  @OP.mkst (OP.mkFP F fc) R pc m ro = MS R F pc fc None m ro.
Proof. reflexivity. Qed.

Lemma msteps_conv : forall segs a b, OC.msteps segs a b -> msteps segs a b.
Proof.
  intros segs a b H. induction H as [ms|ms ms' ms'' Hsvc Hstep _ IH]; [apply msteps_refl|].
  eapply msteps_cons; [split; [exact Hsvc| exact Hstep]| exact IH].
Qed.

Section GetR.
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
Local Notation RR := (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
Lemma getr_mkR :
  OP.getr RR 1 = x1 /\ OP.getr RR 2 = x2 /\ OP.getr RR 3 = x3 /\ OP.getr RR 4 = x4 /\ OP.getr RR 5 = x5 /\ OP.getr RR 6 = x6
  /\ OP.getr RR 7 = x7 /\ OP.getr RR 8 = x8 /\ OP.getr RR 9 = x9 /\ OP.getr RR 10 = x10 /\ OP.getr RR 11 = x11 /\ OP.getr RR 12 = x12
  /\ OP.getr RR 13 = x13 /\ OP.getr RR 14 = x14 /\ OP.getr RR 15 = x15 /\ OP.getr RR 16 = x16 /\ OP.getr RR 17 = x17 /\ OP.getr RR 18 = x18
  /\ OP.getr RR 19 = x19 /\ OP.getr RR 20 = x20 /\ OP.getr RR 21 = x21 /\ OP.getr RR 22 = x22 /\ OP.getr RR 23 = x23 /\ OP.getr RR 24 = x24
  /\ OP.getr RR 25 = x25 /\ OP.getr RR 26 = x26 /\ OP.getr RR 27 = x27 /\ OP.getr RR 28 = x28 /\ OP.getr RR 29 = x29 /\ OP.getr RR 30 = x30
  /\ OP.getr RR 31 = x31.
Proof using x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
  x30 x31. ltac2:(PinC.pin_clear [@x1; @x2; @x3; @x4; @x5; @x6; @x7; @x8; @x9; @x10; @x11; @x12; @x13; @x14; @x15; @x16;
  @x17; @x18; @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x29; @x30; @x31]). repeat split; reflexivity.
  Qed.
End GetR.

Section WithSegs.
Variable segs : list Segment.

Lemma mem_grows_wmono : forall m m', OS.mem_grows m m' -> wmono segs m m'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m m' HG x Hx. unfold wview in *. destruct (m x) as [b|] eqn:E.
  - specialize (HG x ltac:(rewrite E; discriminate)). destruct (m' x); [discriminate| contradiction].
  - destruct (m' x); [discriminate| exact Hx].
Qed.

Lemma evt_of_msteps_mkR : forall (Q : machine_state -> Prop) (R F : bvmap 5 word) (pc pc' : word) (fc : bv 32) (m m' ro : word -> option byte) (R' : bvmap 5 word),
  rfull R ->
  OC.msteps segs (@OP.mkst (OP.mkFP F fc) R pc m ro) (@OP.mkst (OP.mkFP F fc) R' pc' m' ro) ->
  (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
     R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
     Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F pc' fc None m' ro)) ->
  evt segs Q (MS R F pc fc None m ro).
Proof using segs. ltac2:(PinC.pin_clear [@segs; @x1; @x2; @x3; @x4; @x5; @x6; @x7; @x8; @x9; @x10; @x11; @x12; @x13;
  @x14; @x15; @x16; @x17; @x18; @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x29; @x30; @x31]).
  intros Q R F pc pc' fc m m' ro R' HR HS HQ.
  apply msteps_conv in HS. rewrite !mkst_MS in HS.
  pose proof (msteps_rfull segs _ _ HS HR) as HR'. cbn [ms_regs MS] in HR'.
  destruct HR' as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                   & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E).
  exists (MS R' F pc' fc None m' ro). split; [exact HS|]. rewrite E. apply HQ. exact E.
Qed.
End WithSegs.
End BridgeKit.
