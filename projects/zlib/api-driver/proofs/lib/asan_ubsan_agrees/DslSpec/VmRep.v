(* [comment removed for export]
















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DState VmCells.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps MallocBlocks.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition zb (b : bool) : Z := if b then 1 else 0.

Section VmRep.
  Context {T H : Type}.
  Variable segs : list Segment.

  (** *** handles *)
  Section Handles.
    Variable hp : option H -> Z -> Prop.
    Definition h_rel (e : handle H) (c : Z * Z * Z) : Prop :=
      let '(k, p, n) := c in k = h_kind e /\ hp (h_p e) p /\ 0 <= p < 2^64 /\ n = h_n e.
    Fixpoint hs_rel (hs : list (handle H)) (cs : list (Z * Z * Z)) : Prop :=
      match hs, cs with
      | [], [] => True
      | e :: hs', c :: cs' => h_rel e c /\ hs_rel hs' cs'
      | _, _ => False
      end.
    Lemma hs_rel_length : forall hs cs, hs_rel hs cs -> length hs = length cs.
    Proof. induction hs as [|e hs IH]; intros [|c cs] R; cbn in *; try tauto. f_equal. apply IH. tauto. Qed.
    Lemma hs_rel_nth : forall hs cs i e0 c0, hs_rel hs cs -> (i < length hs)%nat -> h_rel (nth i hs e0) (nth i cs c0).
    Proof.
      induction hs as [|e hs IH]; intros [|c cs] [|i] e0 c0 R Hi; cbn in *; try tauto; try lia.
      apply IH; [tauto| lia].
    Qed.
  End Handles.

  (** *** V: the model state against the cell record *)
  Definition vm_rel (hp : option H -> Z -> Prop) (PAY CFG : Z) (d : dstate bptr T H) (c : vmc) : Prop :=
    mv_prog c = PAY /\ mv_prog_len c = zlength (d_prog d) /\ mv_pc c = d_pc d /\ mv_op_off c = d_op_off d /\ mv_frame_end c = d_fe d
    /\ mv_cfg c = CFG /\ mv_cfg_len c = zlength (d_cfg d)
    /\ mv_repeats c = d_repeats d /\ mv_terse c = zb (d_terse d) /\ mv_step_max c = d_step_max d
    /\ mv_budget c = d_budget d /\ mv_steps c = d_steps d /\ mv_n_ok c = d_n_ok d /\ mv_n_liberr c = d_n_liberr d /\ mv_n_skip c = d_n_skip d
    /\ mv_saw_liberr c = zb (d_saw_liberr d) /\ mv_last_rc c = d_last_rc d /\ mv_n_chk c = d_n_chk d /\ mv_n_fail c = d_n_fail d
    /\ mv_failed c = zb (d_failed d) /\ mv_alloc_base c = d_alloc_base d
    /\ mv_out_bytes c = d_out_bytes d /\ mv_out_written c = d_out_written d /\ mv_digest c = d_digest d /\ mv_rng c = d_rng d
    /\ mv_live c = d_live d
    /\ hs_rel hp (d_h d) (mv_h c)
    /\ mv_bits c = d_bits d /\ mv_nbits c = d_nbits d.
  (** (mv_arena is constrained by [arena_chain]; mv_scratch and the kind pads are not the model's) *)

  (** *** value ranges of a D-state whose cells are well formed (the counters are bounded far more tightly by the
      spine's own invariant: budget <= step_max <= 2^16, every counter <= budget or <= 239 * budget ...) *)
  Record vm_wf (d : dstate bptr T H) : Prop := VM_WF {
    vw_prog : Forall (fun b => 0 <= b < 256) (d_prog d);  vw_cfg : Forall (fun b => 0 <= b < 256) (d_cfg d);
    vw_prog_len : zlength (d_prog d) < 2^27;  vw_cfg_len : zlength (d_cfg d) < 2^27;   (* cli.c: input < 64 MiB (both slices of it; config_len < 2^15 is not needed by anyone) *)
    vw_cur : 0 <= d_op_off d <= d_pc d /\ d_pc d <= d_fe d /\ d_fe d <= zlength (d_prog d);
    vw_repeats : 1 <= d_repeats d <= 4;  vw_step_max : d_step_max d = 1024 \/ d_step_max d = 4096 \/ d_step_max d = 16384 \/ d_step_max d = 65536;
    vw_budget : 0 <= d_budget d <= d_step_max d;  vw_steps : 0 <= d_steps d <= d_budget d;
    vw_n_ok : 0 <= d_n_ok d <= d_budget d; vw_n_liberr : 0 <= d_n_liberr d <= d_budget d; vw_n_skip : 0 <= d_n_skip d <= d_budget d;
    vw_last_rc : 0 <= d_last_rc d <= 3;  vw_n_chk : 0 <= d_n_chk d < 2^63; vw_n_fail : 0 <= d_n_fail d < 2^63;
    vw_alloc_base : 0 <= d_alloc_base d < 2^32;  vw_out_bytes : 0 <= d_out_bytes d < 2^63; vw_out_written : 0 <= d_out_written d <= 262144;
    vw_digest : 0 <= d_digest d < 2^64;  vw_rng : 0 <= d_rng d < 2^64;  vw_live : 0 <= d_live d <= 4194304;
    vw_h_len : length (d_h d) = 16%nat;  vw_h : Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) (d_h d);
    vw_bits : 0 <= d_bits d < 256;  vw_nbits : 0 <= d_nbits d <= 8;
    vw_sched32 : 0 <= d_sched32 d < 2^32;  vw_alloc_n : 0 <= d_alloc_n d < 2^31 }.

  (** *** the arena chain *)
  Fixpoint arena_chain (m : word -> option byte) (head : Z) (ar : list (bptr * Z)) (LA : list block) : Prop :=
    match ar, LA with
    | [], [] => head = 0
    | (b, t) :: ar', (b', A, sz) :: LA' =>
        b' = b /\ sz = t /\ head = A /\ 0 < A /\ 16 <= t <= 16 + 65536
        /\ exists next, rw_cells segs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] /\ arena_chain m next ar' LA'
    | _, _ => False
    end.

  Definition arena_total (ar : list (bptr * Z)) : Z := fold_right (fun bt acc => snd bt + acc) 0 ar.

  Lemma arena_chain_nil_inv : forall m head LA, arena_chain m head [] LA -> LA = [] /\ head = 0.
  Proof. intros m head [|[[b A] sz] LA] Hc; cbn in Hc; [auto| contradiction]. Qed.
  Lemma arena_chain_length : forall m head ar LA, arena_chain m head ar LA -> length LA = length ar.
  Proof.
    intros m head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] Hc; cbn in Hc; try tauto.
    cbn. f_equal. destruct Hc as (_ & _ & _ & _ & _ & next & _ & Hc'). eapply IH. exact Hc'.
  Qed.

  (** ***             statics (armed) *)
  Definition aef_cells (AEFB AEFX : Z) (m : word -> option byte) (d : dstate bptr T H) : Prop :=
    rw_cells segs m AEFB [C1 (Z_to_bv 8 1)]
    /\ rw_cells segs m (AEFB + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]
    /\ rw_cells segs m (AEFB + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]
    /\ (exists rest, length rest = (4096 - length (sched_ext (d_cfg d)))%nat
                    /\ rw_cells segs m AEFX [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]).

  (** before target_run (what cli.c's target_alloc_init =               leaves): armed, bits32 = bitmap, n = 0, the
      extension not yet installed (ext_len and ext[] arbitrary:                  at the top of target_run sets them) *)
  Definition aef_cells0 (AEFB AEFX : Z) (m : word -> option byte) (bitmap : Z) : Prop :=
    rw_cells segs m AEFB [C1 (Z_to_bv 8 1)]
    /\ rw_cells segs m (AEFB + 4) [C4 (Z_to_bv 64 bitmap); C4 (Z_to_bv 64 0)]
    /\ (exists el, rw_cells segs m (AEFB + 16) [C8 el])
    /\ (exists ext, length ext = 4096%nat /\ rw_cells segs m AEFX [CB 4096 ext]).

  (** after target_run returned: only the counter matters to cli.c (counting mode) *)
  Definition aef_cellsN (AEFB : Z) (m : word -> option byte) (n : Z) : Prop :=
    exists bits, rw_cells segs m (AEFB + 4) [C4 bits; C4 (Z_to_bv 64 n)].
End VmRep.
