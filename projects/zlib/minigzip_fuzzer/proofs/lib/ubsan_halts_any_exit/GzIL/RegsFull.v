(*         2026-11-02 (HNE-2 plain P5a, gzio; image-free): a register file in Lib.Frame.mkR's full shape keeps that
   shape across machine steps. gzio's call contracts (Gz/GzContracts.gz_post) state the callee's end state as
   `MS (mkR ra sp gp tp ...) ..`, an equation between trees, while a ported line walk only gives the end register file
   by its reads (reg_get). The two meet here: the entry state is MS (mkR ..), every register write of a step is
   Sem.rset (bvmap_set, x0 skipped), and bvmap_set on an mkR tree at a key 1..31 is again an mkR tree. So the end
   file equals `canon` of itself, i.e. mkR of its 31 reads. The proof follows Lib/RegsEquiv's exec_eqv_core /
   interp_eff_eqv / decode_exec_eqv / step_accesses_eqv, with the unary predicate rfull in place of regs_eqv. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Frame Exec RegsEquiv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition canon (R : bvmap 5 word) : bvmap 5 word :=
  mkR (reg_get R 1) (reg_get R 2) (reg_get R 3) (reg_get R 4) (reg_get R 5) (reg_get R 6) (reg_get R 7)
      (reg_get R 8) (reg_get R 9) (reg_get R 10) (reg_get R 11) (reg_get R 12) (reg_get R 13) (reg_get R 14)
      (reg_get R 15) (reg_get R 16) (reg_get R 17) (reg_get R 18) (reg_get R 19) (reg_get R 20) (reg_get R 21)
      (reg_get R 22) (reg_get R 23) (reg_get R 24) (reg_get R 25) (reg_get R 26) (reg_get R 27) (reg_get R 28)
      (reg_get R 29) (reg_get R 30) (reg_get R 31).

(** the file is an mkR tree *)
Definition rfull (R : bvmap 5 word) : Prop := R = canon R.

Lemma rfull_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31,
  rfull (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
             x30 x31).
Proof. intros. reflexivity. Qed.

Lemma rfull_set : forall R (k : reg) v, rfull R -> is_x0 k = false -> rfull (bvmap_set k v R).
Proof.
  intros R k v HR H0. rewrite HR. clear HR.
  destruct (reg_of_nat k) as (n & -> & Hn).
  do 32 (destruct n as [|n]; [first [ (exfalso; vm_compute in H0; discriminate H0) | reflexivity ] |]). lia.
Qed.

(** ** cores *)
Definition cfull (c : core) : Prop := rfull (c_regs c).

Local Ltac core_tac :=
  unfold cfull, rset, fset, with_regs, with_fregs, with_pc, with_fcsr, with_resv,
         accrue, fwrite, inval_resv in *; simpl in *.

Lemma cfull_mk : forall R F pc fc rv, rfull R -> cfull (Core R F pc fc rv).
Proof. intros. exact H. Qed.
Lemma cfull_rset : forall r v c, cfull c -> cfull (rset r v c).
Proof.
  intros r v [R F p f s] H. core_tac. destruct (is_x0 r) eqn:E; simpl; [exact H | apply rfull_set; assumption].
Qed.
Lemma cfull_fset : forall r v c, cfull c -> cfull (fset r v c).
Proof. intros r v [R F p f s] H. core_tac. exact H. Qed.
Lemma cfull_with_pc : forall v c, cfull c -> cfull (with_pc v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma cfull_with_fcsr : forall v c, cfull c -> cfull (with_fcsr v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma cfull_with_resv : forall v c, cfull c -> cfull (with_resv v c).
Proof. intros v [R F p f s] H. core_tac. exact H. Qed.
Lemma cfull_accrue : forall fl c, cfull c -> cfull (accrue fl c).
Proof. intros fl [R F p f s] H. core_tac. exact H. Qed.
Lemma cfull_fwrite : forall fmt r v c, cfull c -> cfull (fwrite fmt r v c).
Proof. intros fmt r v c H. destruct fmt; apply cfull_fset; exact H. Qed.
Lemma cfull_inval_resv : forall a c, cfull c -> cfull (inval_resv a c).
Proof.
  intros a [R F p f s] H. core_tac. destruct s as [r|]; [destruct (Z.eqb _ _)|]; simpl; exact H.
Qed.
Lemma cfull_if : forall (b : bool) c1 c2, cfull c1 -> cfull c2 -> cfull (if b then c1 else c2).
Proof. intros [] c1 c2 H1 H2; assumption. Qed.

(** ** effects *)
Inductive eff_full : eff -> Prop :=
| FullDone : forall c, cfull c -> eff_full (EDone c)
| FullIllegal : forall c, eff_full (EIllegal c)
| FullDefinedIllegal : forall c, eff_full (EDefinedIllegal c)
| FullEcall : forall c, eff_full (EEcall c)
| FullEbreak : forall c, eff_full (EEbreak c)
| FullFault : forall c, eff_full (EFault c)
| FullLoad : forall n a k, (forall v, eff_full (k v)) -> eff_full (ELoad n a k)
| FullStore : forall n a v k, eff_full k -> eff_full (EStore n a v k).

Local Ltac solve_cfull HR :=
  repeat first [ apply cfull_rset | apply cfull_fset | apply cfull_with_pc
               | apply cfull_with_fcsr | apply cfull_with_resv | apply cfull_accrue
               | apply cfull_fwrite | apply cfull_inval_resv | apply cfull_if
               | match goal with |- cfull (match ?X with _ => _ end) => destruct X end ];
  apply (cfull_mk _ _ _ _ _ HR).

Local Ltac full_struct HR :=
  repeat first
    [ apply FullDone; solve_cfull HR
    | apply FullIllegal | apply FullDefinedIllegal | apply FullEcall | apply FullEbreak | apply FullFault
    | apply FullLoad; intros ?
    | apply FullStore
    | match goal with |- eff_full (match ?X with _ => _ end) => destruct X end
    | match goal with |- eff_full (match ?X with _ => _ end _) => destruct X end ].

Local Ltac unfold_exec :=
  cbv beta iota zeta delta [exec rget fget fread c_regs c_fregs c_pc c_fcsr c_resv
                            with_pc load_val store_val exec_csr resolve_rm frm_of].

Lemma exec_full : forall R F pc fc rv sz i, rfull R -> eff_full (exec sz i (Core R F pc fc rv)).
Proof. intros R F pc fc rv sz i HR. destruct i; unfold_exec; full_struct HR. Qed.

Section WithSegs.
Variable segs : list Segment.

Lemma interp_eff_full : forall t, eff_full t -> forall m,
  match interp_eff_accesses segs t m with
  | MachineOk r => cfull (fst (access_value _ r))
  | _ => True
  end.
Proof.
  intros t H. induction H; intros m; cbn [interp_eff_accesses access_value accessed_ranges fst snd]; auto.
  (* at c0dd863a an unread range is Unmodeled when it meets the vDSO vvar page, else a Fault *)
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [| destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H0 (bv_extract 0 n (le_bytes_to_word bs)) m).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; cbn in *; exact H0.
  - destruct (store_ok segs m a (width_bytes n)); [| try (destruct (range_meets_vvar segs a (width_bytes n))); exact I].
    specialize (IHeff_full (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    destruct (interp_eff_accesses segs k _) as [r| |]; cbn in *; exact IHeff_full.
Qed.

Lemma decode_exec_full : forall ms w, rfull (ms_regs ms) ->
  match decode_exec_accesses segs ms w with
  | MachineOk r => rfull (ms_regs (access_value _ r))
  | _ => True
  end.
Proof.
  intros ms w HR. destruct ms as [R F pc svc rv fc m ro]. simpl in HR.
  unfold decode_exec_accesses. destruct (is_ecall w); [exact HR|].
  destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
  pose proof (interp_eff_full _ (exec_full R F pc fc rv (Z_to_bv 64 isz) i HR) m) as K.
  destruct (interp_eff_accesses segs (exec _ i (Core R F pc fc rv)) m) as [[[c m1] rs]| |]; simpl in *; auto.
Qed.

Lemma step_accesses_full : forall ms, rfull (ms_regs ms) ->
  match RiscvSemantics.step_accesses segs ms with
  | MachineOk r => rfull (ms_regs (access_value _ r))
  | _ => True
  end.
Proof.
  intros ms HR. unfold RiscvSemantics.step_accesses, ms_pc.
  destruct (fetch_word segs (ms_pc_val ms)); [apply decode_exec_full; exact HR|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_full; exact HR|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_full; exact HR|].
  (* c0dd863a's fetch_failure answers MachineUnmodeled (a pc in the vDSO text) or MachineFault, never MachineOk *)
  unfold fetch_failure.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; exact I.
Qed.

Lemma step_full : forall ms ms', RiscvSemantics.step segs ms = MachineOk ms' -> rfull (ms_regs ms) -> rfull (ms_regs ms').
Proof.
  intros ms ms' Hst HR. rewrite <- drop_step_accesses in Hst.
  pose proof (step_accesses_full ms HR) as K.
  destruct (RiscvSemantics.step_accesses segs ms) as [r| |]; cbn in Hst; inversion Hst; subst; exact K.
Qed.

Lemma msteps_full : forall a b, Exec.msteps segs a b -> rfull (ms_regs a) -> rfull (ms_regs b).
Proof.
  intros a b H. induction H as [ms | ms ms1 ms2 [_ Hst] _ IH]; intros HR; [exact HR|].
  apply IH. exact (step_full ms ms1 Hst HR).
Qed.

End WithSegs.

(** the end file as mkR of its reads *)
Lemma rfull_mkR_eq : forall R, rfull R -> R = canon R.
Proof. intros R H. exact H. Qed.
