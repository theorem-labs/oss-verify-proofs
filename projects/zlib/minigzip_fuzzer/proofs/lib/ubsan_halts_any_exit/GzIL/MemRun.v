(*         2026-11-02 (HNE-2 plain P5a, gzio; image-free): every machine run keeps gzio's memory invariant
   (Lib/Mem.mem_inv) and never loses a writable byte (Lib/Frame.wmono). gzio's env laws (Gz/GzEnvLaws.law_own_write)
   take both for the memory a callee leaves; a ported line walk gives neither. Each store of a step is
   `write_to_mem` after a passed store_ok (RiscvSemantics.interp_eff_accesses), so Mem.mem_inv_store and
   Frame.wmono_write carry both through it; loads and register effects leave memory as it is. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Exec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithSegs.
Variable segs : list Segment.

Definition mem_ok (m0 m : word -> option byte) : Prop := mem_inv segs m /\ wmono segs m0 m.

Lemma interp_eff_mem : forall t m0 m, mem_ok m0 m ->
  match interp_eff_accesses segs t m with
  | MachineOk r => mem_ok m0 (snd (access_value _ r))
  | _ => True
  end.
Proof.
  induction t; intros m0 m Hm; cbn [interp_eff_accesses access_value accessed_ranges fst snd]; auto.
  (* at c0dd863a an unread range is Unmodeled when it meets the vDSO vvar page, else a Fault *)
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [| destruct (range_meets_vvar segs a (width_bytes n)); exact I].
    specialize (H (bv_extract 0 n (le_bytes_to_word bs)) m0 m Hm).
    destruct (interp_eff_accesses segs (k _) m) as [r| |]; cbn in *; exact H.
  - destruct (store_ok segs m a (width_bytes n)) eqn:Hok;
      [| try (destruct (range_meets_vvar segs a (width_bytes n))); exact I].
    assert (Hm' : mem_ok m0 (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))).
    { destruct Hm as [Hi Hw]. split.
      - apply mem_inv_store; [exact Hi|]. rewrite length_Z_to_le_bytes. exact Hok.
      - apply wmono_write. exact Hw. }
    specialize (IHt m0 _ Hm').
    destruct (interp_eff_accesses segs t _) as [r| |]; cbn in *; exact IHt.
Qed.

Lemma decode_exec_mem : forall ms w, mem_ok (ms_mem ms) (ms_mem ms) ->
  match decode_exec_accesses segs ms w with
  | MachineOk r => mem_ok (ms_mem ms) (ms_mem (access_value _ r))
  | _ => True
  end.
Proof.
  intros ms w Hm. destruct ms as [R F pc svc rv fc m ro]. simpl in Hm |- *.
  unfold decode_exec_accesses. destruct (is_ecall w); [exact Hm|].
  destruct (decode_any w) as [[i isz]|]; [| destruct (is_defined_illegal w); exact I]. simpl.
  pose proof (interp_eff_mem (exec (Z_to_bv 64 isz) i (Core R F pc fc rv)) m m Hm) as K.
  destruct (interp_eff_accesses segs (exec _ i (Core R F pc fc rv)) m) as [[[c m1] rs]| |]; simpl in *; auto.
Qed.

Lemma step_accesses_mem : forall ms, mem_inv segs (ms_mem ms) ->
  match RiscvSemantics.step_accesses segs ms with
  | MachineOk r => mem_ok (ms_mem ms) (ms_mem (access_value _ r))
  | _ => True
  end.
Proof.
  intros ms Hi. assert (Hm : mem_ok (ms_mem ms) (ms_mem ms)) by (split; [exact Hi | apply wmono_refl]).
  unfold RiscvSemantics.step_accesses, ms_pc.
  destruct (fetch_word segs (ms_pc_val ms)); [apply decode_exec_mem; exact Hm|].
  destruct (fetch_word_ov segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_mem; exact Hm|].
  destruct (fetch_tail_any segs (ms_mem ms) (ms_pc_val ms)); [apply decode_exec_mem; exact Hm|].
  (* c0dd863a's fetch_failure answers MachineUnmodeled (a pc in the vDSO text) or MachineFault, never MachineOk *)
  unfold fetch_failure.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; exact I.
Qed.

Lemma step_mem : forall ms ms', RiscvSemantics.step segs ms = MachineOk ms' -> mem_inv segs (ms_mem ms) ->
  mem_ok (ms_mem ms) (ms_mem ms').
Proof.
  intros ms ms' Hst Hi. rewrite <- drop_step_accesses in Hst.
  pose proof (step_accesses_mem ms Hi) as K.
  destruct (RiscvSemantics.step_accesses segs ms) as [r| |]; cbn in Hst; inversion Hst; subst; exact K.
Qed.

Lemma msteps_mem : forall a b, Exec.msteps segs a b -> mem_inv segs (ms_mem a) -> mem_ok (ms_mem a) (ms_mem b).
Proof.
  intros a b H. induction H as [ms | ms ms1 ms2 [_ Hst] _ IH]; intros Hi.
  - split; [exact Hi | apply wmono_refl].
  - destruct (step_mem ms ms1 Hst Hi) as [Hi1 Hw1]. destruct (IH Hi1) as [Hi2 Hw2].
    split; [exact Hi2 | exact (wmono_trans _ _ _ _ Hw1 Hw2)].
Qed.

End WithSegs.
