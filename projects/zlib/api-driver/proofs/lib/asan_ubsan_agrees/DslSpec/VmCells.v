(* [comment removed for export] *)
(* [comment removed for export]











 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** The record: one Z per scalar cell (unsigned value as stored), the 16 handle triples (kind, p, n), the scratch bytes *)
Record vmc : Type := VMC {
  mv_prog : Z; mv_prog_len : Z; mv_pc : Z; mv_op_off : Z; mv_frame_end : Z; mv_cfg : Z; mv_cfg_len : Z;
  mv_repeats : Z; mv_terse : Z; mv_step_max : Z;
  mv_budget : Z; mv_steps : Z; mv_n_ok : Z; mv_n_liberr : Z; mv_n_skip : Z; mv_saw_liberr : Z; mv_last_rc : Z;
  mv_n_chk : Z; mv_n_fail : Z; mv_failed : Z; mv_alloc_base : Z;
  mv_out_bytes : Z; mv_out_written : Z; mv_digest : Z; mv_rng : Z; mv_arena : Z; mv_live : Z;
  mv_h : list (Z * Z * Z);
  mv_bits : Z; mv_nbits : Z;
  mv_scratch : list byte }.

Definition VSIZE : Z := 648.
Definition VH_OFF : Z := 192.     (** &V.h[0] - &V *)
Definition NHANDLES : nat := 16.


(** one handle slot: [int kind; (4 pad bytes = 0: memset, never written); void *p; size_t n] *)
Definition hcell (e : Z * Z * Z) : list cell :=
  let '(k, p, n) := e in [C4 (Z_to_bv 64 k); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 n)].
Fixpoint hcells (hs : list (Z * Z * Z)) : list cell :=
  match hs with [] => [] | e :: hs' => hcell e ++ hcells hs' end.

(** the cells BEFORE the handle array (offsets 0 .. 192) *)
Definition vcells_lo (v : vmc) : list cell :=
  [C8 (Z_to_bv 64 (mv_prog v)); C8 (Z_to_bv 64 (mv_prog_len v)); C8 (Z_to_bv 64 (mv_pc v)); C8 (Z_to_bv 64 (mv_op_off v)); C8 (Z_to_bv 64 (mv_frame_end v));
   C8 (Z_to_bv 64 (mv_cfg v)); C8 (Z_to_bv 64 (mv_cfg_len v)); C4 (Z_to_bv 64 (mv_repeats v)); C4 (Z_to_bv 64 (mv_terse v)); C8 (Z_to_bv 64 (mv_step_max v));
   C8 (Z_to_bv 64 (mv_budget v)); C8 (Z_to_bv 64 (mv_steps v)); C8 (Z_to_bv 64 (mv_n_ok v)); C8 (Z_to_bv 64 (mv_n_liberr v)); C8 (Z_to_bv 64 (mv_n_skip v));
   C4 (Z_to_bv 64 (mv_saw_liberr v)); C4 (Z_to_bv 64 (mv_last_rc v)); C8 (Z_to_bv 64 (mv_n_chk v)); C8 (Z_to_bv 64 (mv_n_fail v));
   C4 (Z_to_bv 64 (mv_failed v)); C4 (Z_to_bv 64 (mv_alloc_base v)); C8 (Z_to_bv 64 (mv_out_bytes v)); C8 (Z_to_bv 64 (mv_out_written v));
   C8 (Z_to_bv 64 (mv_digest v)); C8 (Z_to_bv 64 (mv_rng v)); C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (mv_live v))].
(** the cells AFTER the handle array (offsets 576 .. 648) *)
Definition vcells_hi (v : vmc) : list cell :=
  [C4 (Z_to_bv 64 (mv_bits v)); C4 (Z_to_bv 64 (mv_nbits v)); CB 64 (mv_scratch v)].

(** the handle array as ONE opaque 384-byte cell: walks that do not index [h] keep it closed, so that every chunk in a
    proof context has LITERAL cell sizes (the step automation decides disjointness by computing sizes); walks that
    index [h] open it with [VAT_hsplit] *)
Definition hbytes (hs : list (Z * Z * Z)) : list byte := cells_bytes (hcells hs).

Definition vcells (v : vmc) : list cell := vcells_lo v ++ CB 384 (hbytes (mv_h v)) :: vcells_hi v.

(** ** Well-formedness: every value fits its cell; 16 handles; 64 scratch bytes *)
Definition zu64 (z : Z) : Prop := 0 <= z < 2^64.
Definition zu32 (z : Z) : Prop := 0 <= z < 2^32.
Definition zi31 (z : Z) : Prop := 0 <= z < 2^31.   (** non-negative [int]s: [lw] loads them unchanged *)
Definition h_wf (e : Z * Z * Z) : Prop := let '(k, p, n) := e in zi31 k /\ zu64 p /\ zu64 n.

Record vmc_wf (v : vmc) : Prop := VWF {
  wf_prog : zu64 (mv_prog v); wf_prog_len : zu64 (mv_prog_len v); wf_pc : zu64 (mv_pc v); wf_op_off : zu64 (mv_op_off v);
  wf_frame_end : zu64 (mv_frame_end v); wf_cfg : zu64 (mv_cfg v); wf_cfg_len : zu64 (mv_cfg_len v);
  wf_repeats : zu32 (mv_repeats v); wf_terse : zi31 (mv_terse v); wf_step_max : zu64 (mv_step_max v);
  wf_budget : zu64 (mv_budget v); wf_steps : zu64 (mv_steps v); wf_n_ok : zu64 (mv_n_ok v); wf_n_liberr : zu64 (mv_n_liberr v);
  wf_n_skip : zu64 (mv_n_skip v); wf_saw_liberr : zi31 (mv_saw_liberr v); wf_last_rc : zi31 (mv_last_rc v);
  wf_n_chk : zu64 (mv_n_chk v); wf_n_fail : zu64 (mv_n_fail v); wf_failed : zi31 (mv_failed v); wf_alloc_base : zu32 (mv_alloc_base v);
  wf_out_bytes : zu64 (mv_out_bytes v); wf_out_written : zu64 (mv_out_written v); wf_digest : zu64 (mv_digest v); wf_rng : zu64 (mv_rng v);
  wf_arena : zu64 (mv_arena v); wf_live : zu64 (mv_live v);
  wf_h_len : length (mv_h v) = NHANDLES; wf_h : Forall h_wf (mv_h v);
  wf_bits : zu32 (mv_bits v); wf_nbits : zu32 (mv_nbits v); wf_scratch : length (mv_scratch v) = 64%nat }.

(** ** Setters (only the fields the VM / helpers write individually) *)
Definition set_pc (v : vmc) (x : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) x (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition set_op_off (v : vmc) (x : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) x (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition set_fe (v : vmc) (x : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) x (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
(** dsl_frame_hdr writes op_off, pc, frame_end *)
Definition set_hdr (v : vmc) (op_off pc fe : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) pc op_off fe (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition set_bits (v : vmc) (b nb : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) b nb (mv_scratch v).
Definition set_h (v : vmc) (hs : list (Z * Z * Z)) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      hs (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition set_arena (v : vmc) (a l : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) a l
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
(** dsl_vnote_v writes out_bytes, out_written, digest *)
Definition set_out (v : vmc) (ob ow dg : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) ob ow dg (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition set_rng (v : vmc) (x : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) x (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

(** ** Size / shape facts *)
Lemma hcells_size : forall hs, cells_size (hcells hs) = (24 * length hs)%nat.
Proof. induction hs as [|[[k p] n] hs IH]; [reflexivity|]. cbn [hcells hcell length]. rewrite cells_size_app, IH. cbn. lia. Qed.

Lemma hcells_app : forall a b, hcells (a ++ b) = hcells a ++ hcells b.
Proof. induction a as [|e a IH]; intros b; [reflexivity|]. cbn [hcells app]. rewrite IH, app_assoc. reflexivity. Qed.

Lemma vcells_lo_size : forall v, cells_size (vcells_lo v) = 192%nat.
Proof. intros v. reflexivity. Qed.

Lemma vcells_size : forall v, Z.of_nat (cells_size (vcells v)) = VSIZE.
Proof. intros v. reflexivity. Qed.

Lemma hcells_wf : forall hs, cells_wf (hcells hs).
Proof. induction hs as [|[[k p] n] hs IH]; [exact I|]. cbn [hcells hcell]. apply cells_wf_app. split; [cbn; tauto| exact IH]. Qed.

Lemma hbytes_length : forall hs, length (hbytes hs) = (24 * length hs)%nat.
Proof. intros hs. unfold hbytes. rewrite cells_bytes_length by apply hcells_wf. apply hcells_size. Qed.

Lemma vcells_wf : forall v, length (mv_h v) = NHANDLES -> length (mv_scratch v) = 64%nat -> cells_wf (vcells v).
Proof.
  intros v L S. unfold vcells. apply cells_wf_app. split; [cbn; tauto|].
  cbn. rewrite hbytes_length, L. split; [reflexivity|]. split; [exact I|]. split; [exact I|]. split; [exact S| exact I].
Qed.

Section WithSegs.
Variable segs : list Segment.

(** ** The chunk: V at address [vA] in memory [m] holds [v] *)
Definition VAT (m : word -> option byte) (vA : Z) (v : vmc) : Prop := rw_cells segs m vA (vcells v).

(** opening the handle array: [vcells_lo] at vA, the 16 handle slots at vA+192, [vcells_hi] at vA+576 *)
Lemma VAT_hsplit : forall m vA v, length (mv_h v) = NHANDLES ->
  VAT m vA v <->
  rw_cells segs m vA (vcells_lo v) /\ rw_cells segs m (vA + 192) (hcells (mv_h v)) /\ rw_cells segs m (vA + 576) (vcells_hi v).
Proof.
  intros m vA v L. unfold VAT, vcells.
  rewrite rw_cells_app, vcells_lo_size. change (Z.of_nat 192) with 192.
  change (CB 384 (hbytes (mv_h v)) :: vcells_hi v) with ([CB 384 (hbytes (mv_h v))] ++ vcells_hi v).
  rewrite rw_cells_app. change (Z.of_nat (cells_size [CB 384 (hbytes (mv_h v))])) with 384.
  rewrite <- Z.add_assoc. change (192 + 384) with 576.
  assert (E : rw_cells segs m (vA + 192) [CB 384 (hbytes (mv_h v))] <-> rw_cells segs m (vA + 192) (hcells (mv_h v))).
  { split; intros H.
    - eapply rw_cells_recast; [exact H| apply hcells_wf| cbn; rewrite app_nil_r; reflexivity| rewrite hcells_size, L; reflexivity].
    - eapply rw_cells_recast; [exact H| | cbn; rewrite app_nil_r; reflexivity| rewrite hcells_size, L; reflexivity].
      cbn. rewrite hbytes_length, L. split; reflexivity. }
  rewrite E. tauto.
Qed.

(** one handle slot out of the array: with [hs = pre ++ e :: post], the slots of [pre] at A, slot [e] at
    A + 24 |pre|, the slots of [post] after it *)
Lemma hcells_split3 : forall m A pre e post,
  rw_cells segs m A (hcells (pre ++ e :: post)) <->
  rw_cells segs m A (hcells pre) /\ rw_cells segs m (A + 24 * Z.of_nat (length pre)) (hcell e)
  /\ rw_cells segs m (A + 24 * Z.of_nat (length pre) + 24) (hcells post).
Proof.
  intros m A pre e post. rewrite hcells_app. cbn [hcells]. rewrite rw_cells_app, hcells_size.
  rewrite rw_cells_app. replace (Z.of_nat (cells_size (hcell e))) with 24 by (destruct e as [[k p] n]; reflexivity).
  rewrite Nat2Z.inj_mul. change (Z.of_nat 24) with 24. tauto.
Qed.

(* [comment removed for export]
 *)
Definition hzero : Z * Z * Z := (0, 0, 0).
Definition vzero_tail (prog prog_len : Z) (scr : list byte) : vmc :=
  VMC prog prog_len 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (repeat hzero 16) 0 0 scr.

Lemma hcells_zero_bytes : forall n, cells_bytes (hcells (repeat hzero n)) = repeat (Z_to_bv 8 0) (24 * n).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [repeat hcells]. rewrite cells_bytes_app, IH.
  replace (24 * S n)%nat with (24 + 24 * n)%nat by lia. rewrite repeat_app. f_equal.
Qed.
End WithSegs.

(** ** Opening / closing the V chunk in a walk: [vat_open V] turns [V : VAT m vA v] into ONE explicit 31-cell [rw_cells]
    chunk (literal sizes; field projections of concrete records reduced); [vat_close] does the same to a [VAT] GOAL. *)
Ltac vmcbn_in H := cbn [app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
  mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
  mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
  set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng] in H.
Ltac vmcbn := cbn [app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
  mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
  mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
  set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng].
Ltac vat_open H := unfold VAT, vcells, vcells_lo, vcells_hi in H; vmcbn_in H.
Ltac vat_close := unfold VAT, vcells, vcells_lo, vcells_hi; vmcbn.
