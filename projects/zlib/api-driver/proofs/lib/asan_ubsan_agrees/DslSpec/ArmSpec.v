(* [comment removed for export]















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep CapsD DslPrimDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(* ------------------------------------------------------------------------- *)
(** ** What a D-state holds ([DslPrimDFacts.held]/[dheld]); its standing invariant  *)
(* ------------------------------------------------------------------------- *)

(** library request sizes: fa blocks 32 + items*size (the faultalloc header is sizeof(max_align_t) = 32 on RV64 musl) with the zlib sizes (state <= 7160, arrays <= 4 * 2^15 ... 2 * 2^16), zcalloc's
    products for compress/uncompress — all below 2^18 — EXCEPT the inflate window: the issued inflate.c adopts a zlib
    header's window size (up to 23) before refusing it and keeps it, so a later window or inflateCopy asks
    1 << 23 bytes (pc-inflate           ,             's decision: follow the C): 32 + 2^23.  The count at an ARM
    BOUNDARY is at most 5 per handle slot *)
Definition LIBREQ_MAX : Z := 8388640.

(** a K_RAW / K_ZBUF payload is a list of BYTES (          , DESIGN_GS 13: the deflate lane's well-formed calls want input bytes
    in 0..255, and the machine cannot represent anything else: [lr_bytes]) *)
Definition hbytes_ok (e : handle zobj) : Prop :=
  forall bs, (h_p e = Some (ZO_raw bs) \/ h_p e = Some (ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs.
Lemma hbytes_ok_empty : hbytes_ok h_empty.
Proof. intros bs [E|E]; discriminate E. Qed.

(** the library's block IDS are past ticks of the allocation counter, pairwise distinct (          , DESIGN_GS 15 (C): the
    concrete representation LibRepU maps an id to ITS heap block; a stream filed by one arm must not shadow another's ids) *)
Definition ids_ok (bl : list (N * (bptr * Z))) (n : Z) : Prop :=
  Forall (fun x => Z.of_N (fst x) < n) bl /\ List.NoDup (map fst bl).   (* List.NoDup, not stdpp's *)
Lemma ids_ok_nil n : ids_ok [] n.
Proof. split; constructor. Qed.
Lemma ids_ok_mono bl n n' : ids_ok bl n -> n <= n' -> ids_ok bl n'.
Proof. intros [F D] Hle. split; [| exact D]. eapply Forall_impl; [| exact F]. cbn. intros x Hx. lia. Qed.

Record dinv (d : DS) : Prop := mkDinv {
  di_wf     : vm_wf d;
  di_live   : d_live d = arena_total (d_arena d);
  di_arena  : Forall (fun bt => 16 <= snd bt <= 16 + 65536) (d_arena d);      (* 16-byte header + n, 0 <= n <= DSL_BUF_MAX *)
  di_h0     : Forall (fun e => h_kind e = 0 -> e = h_empty) (d_h d);     (* a free slot is the all-zero entry (dsl_hclear writes it) *)
  di_bytes  : Forall hbytes_ok (d_h d);                                  (* byte objects hold bytes *)
  di_ids    : ids_ok (d_blocks d) (d_alloc_n d)                          (* block ids: past ticks, distinct *)
}.
(** (the LIBRARY's part of the standing invariant — which blocks [d_blocks] holds for which payloads — is the opaque [libinv] of
    Section [ArmSpec] below, M2's; the spine needs only its laws) *)

(** library payloads (the ones a destructor frees) vs the VM's own byte objects (K_RAW / K_ZBUF live in the arena) *)
Definition lib_payload (p : option zobj) : bool :=
  match p with Some (ZO_def _ _) | Some (ZO_inf _ _) => true | _ => false end.
(** slot [i] cleared (dsl_hclear's store BEFORE the destructor runs) *)
Definition hclr (i : N) (d : DS) : DS := sd_h d (set_nthN i (d_h d) h_empty).
(** what the spine needs to know about the library's blocks at an action boundary (for the caps of DslSpec/CapsD) *)
Definition LIB_BIG_CAP : Z := 80.   (* = LIB_CAP: the concrete invariant (LibInvD) bounds big blocks by the block count *)
Record lib_facts (bl : list (N * (bptr * Z))) : Prop := mkLibFacts {
  lf_sizes : Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bl;
  lf_count : Z.of_nat (length bl) <= LIB_CAP;
  lf_big   : n63X (map snd bl) <= LIB_BIG_CAP }.

(** the caller's side of the heap during target_run: cli.c's input buffer (65536 * 2^j bytes) and nothing else *)
Definition callerX (X : list (bptr * Z)) : Prop :=
  exists b j, X = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat.

(** live-byte assertion of a D-state under caller blocks [X] *)
Definition QD (X : list (bptr * Z)) (d : DS) : assn PState := QI (held d ++ X) Pdsl.

(* ------------------------------------------------------------------------- *)
(** ** What an arm may change                                                 *)
(* ------------------------------------------------------------------------- *)
Definition ARM_NOTES_MAX : Z := 64.          (** lines one arm emits at most (inf_header's report_ihdr is the talkative one: < 10) *)
Definition ARM_OUT_MAX : Z := 239 * ARM_NOTES_MAX.
Definition ARM_TICKS_MAX : Z := 64.          (** schedule ticks of one arm at most (deflateCopy / compress: <= 6) *)

Record arm_frame (d d' : DS) : Prop := mkArmFrame {
  (* VM-private: untouched *)
  af_prog : d_prog d' = d_prog d;          af_cfg : d_cfg d' = d_cfg d;          af_op_off : d_op_off d' = d_op_off d;   af_fe : d_fe d' = d_fe d;
  af_repeats : d_repeats d' = d_repeats d; af_terse : d_terse d' = d_terse d;    af_step_max : d_step_max d' = d_step_max d;
  af_budget : d_budget d' = d_budget d;    af_steps : d_steps d' = d_steps d;
  af_n_ok : d_n_ok d' = d_n_ok d;          af_n_liberr : d_n_liberr d' = d_n_liberr d;   af_n_skip : d_n_skip d' = d_n_skip d;
  af_saw : d_saw_liberr d' = d_saw_liberr d;   af_last_rc : d_last_rc d' = d_last_rc d;
  af_n_chk : d_n_chk d' = d_n_chk d;       af_n_fail : d_n_fail d' = d_n_fail d; af_failed : d_failed d' = d_failed d;
  af_alloc_base : d_alloc_base d' = d_alloc_base d;   af_sched32 : d_sched32 d' = d_sched32 d;
  (* the cursor moves forward inside the frame *)
  af_pc : d_pc d <= d_pc d' <= d_fe d;
  (* output accounting: monotone, bounded per arm; the cap holds *)
  af_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + ARM_OUT_MAX;
  af_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  af_out : exists new, d_out d' = new ++ d_out d;
  (* the arena only grows, at its head; the schedule's tick counter grows by at most [ARM_TICKS_MAX] (so it never wraps:
     cli.c's counting mode reads it as a non-negative int, rl's                      wants n < 2^31) *)
  af_arena : exists new, d_arena d' = new ++ d_arena d;
  af_arena_calls : (d_arena_calls d <= d_arena_calls d')%N;
  af_alloc_n : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ARM_TICKS_MAX
}.

(** what the spine guarantees an arm at entry beyond [dinv]: the cursor is inside the frame, and HEADROOM for the arm's own
    increments of the two unbounded counters it touches (the schedule tick counter must stay a non-negative int for cli.c's
    counting mode; out_bytes stays far below 2^63) — the spine re-derives the headroom from its frame count *)
Definition arm_room (d : DS) : Prop :=
  d_pc d <= d_fe d /\ d_alloc_n d + ARM_TICKS_MAX < 2^31 /\ d_out_bytes d + ARM_OUT_MAX < 2^62.

(** a destructor changes nothing but the library's block registry (it frees), and emits nothing *)
Record kill_frame (d d' : DS) : Prop := mkKillFrame {
  kf_eq : d' = sd_blocks d (d_blocks d');
  kf_sub : incl (d_blocks d') (d_blocks d)
}.

(* ------------------------------------------------------------------------- *)
(** ** The record                                                             *)
(* ------------------------------------------------------------------------- *)
Section ArmSpec.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  (** M2's LIBRARY INVARIANT (opaque to the spine): which request blocks [d_blocks d] the library holds for the payloads of [d_h d]
      (and the                   state [d_t d]); the model-level twin of ArmStmtU's machine-side [librep] *)
  Variable libinv : DS -> Prop.

  Record arm_model : Prop := mkArmModel {
    (** *** laws of the library invariant the spine needs *)
    (* the VM's own updates (cursor, counters, bits, output, digest, rng, arena, schedule counter, ghost fields) are invisible to it *)
    li_vm : forall d d', libinv d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> libinv d';
    (* clearing a slot that holds no library payload (empty / K_RAW / K_ZBUF: dsl_hclear without a destructor call) keeps it *)
    li_clear : forall d i, libinv d -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> libinv (hclr i d);
    (* [comment removed for export] *)
    li_put : forall d i e, libinv d -> nthN i (d_h d) h_empty = h_empty -> lib_payload (h_p e) = false -> h_kind e <> 0 ->
        libinv (sd_h d (set_nthN i (d_h d) e));
    (* once no slot holds a library payload the library holds no block (every destructor frees its stream's blocks) *)
    li_empty : forall d, libinv d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [];
    (* ... and then any scratch state will do (dsl_begin / dsl_end re-initialise it; the repeat head re-creates the empty table) *)
    li_init : forall d, Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [] -> libinv d;
    (* the caps *)
    li_facts : forall d, dinv d -> libinv d -> lib_facts (d_blocks d);   (* [dinv]: 16 slots bound the block count (LibInvD) *)
    (** *** the 27 library arms *)
    (** pruned strong logic (no [Unr] leaf, every node's side condition; Spec/MSafeP) under ModelInv's ownership assertion *)
    am_specP : forall (k : N) (d : DS) (X : list bptr),
        (k < 28)%N -> k <> 27%N -> dinv d -> libinv d -> arm_room d ->
        mspecP (GI (dheld d ++ X)) (zstepD k d)
               (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2);
    (** live-byte logic (every request admitted by the caps [Pdsl], Spec/LB_Logic): the run is never forced.  The post carries the same
        pure facts as [am_specP]'s (the two logics quantify over different path sets, nothing transfers between them; the spine's loop
        invariant needs [dinv]/[arm_frame] in both passes — prove the pure part once as a [Common/Keeps.tall] fact and conjoin) *)
    am_live : forall (k : N) (d : DS) (X : list (bptr * Z)),
        (k < 28)%N -> k <> 27%N -> dinv d -> libinv d -> arm_room d -> callerX X ->
        mspecL LBUDGET (QD X d) (zstepD k d)
               (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2);
    (** *** the two destructors, as dsl_hclear runs them: slot [i] of [d] holds the stream, the action starts from [hclr i d]
        (slot already cleared) and frees exactly that stream's blocks *)
    ak_specP_def : forall z ds (d : DS) (X : list bptr) i, dinv d -> libinv d ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        mspecP (GI (dheld d ++ X)) (zkill_def z ds (hclr i d))
               (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    ak_live_def : forall z ds (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        mspecL LBUDGET (QD X d) (zkill_def z ds (hclr i d))
               (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    ak_specP_inf : forall z st (d : DS) (X : list bptr) i, dinv d -> libinv d ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        mspecP (GI (dheld d ++ X)) (zkill_inf z st (hclr i d))
               (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    ak_live_inf : forall z st (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        mspecL LBUDGET (QD X d) (zkill_inf z st (hclr i d))
               (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r))
  }.
End ArmSpec.
