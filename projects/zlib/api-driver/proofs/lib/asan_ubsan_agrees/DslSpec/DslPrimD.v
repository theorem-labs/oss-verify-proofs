(* [comment removed for export]
















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslMonad.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad STree Malloc Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

(** ** The kit's monad vocabulary on top of [MD] *)
(** the low byte (what a memcpy'd / stored byte cell holds of a model integer) *)
Definition byte_of (b : Z) : Z := Z.land b 255.
Lemma byte_of_range b : 0 <= byte_of b < 256.
Proof. unfold byte_of. split; [apply Z.land_nonneg; right; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma byte_of_id b : 0 <= b < 256 -> byte_of b = b.
Proof. intros Hb. unfold byte_of. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma map_byte_of_id l : Forall (fun b => 0 <= b < 256) l -> map byte_of l = l.
Proof. intros H. induction H as [|b l Hb H IH]; [reflexivity| cbn; rewrite (byte_of_id b Hb), IH; reflexivity]. Qed.
Lemma map_byte_of_bytes l : Forall (fun b => 0 <= b < 256) (map byte_of l).
Proof. induction l as [|b l IH]; cbn; constructor; [apply byte_of_range| exact IH]. Qed.

Section MonadNames.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Definition ret {A} (a : A) : MD T H A := retD a.
  Definition bind {A B} (m : MD T H A) (f : A -> MD T H B) : MD T H B := bindD m f.
  Definition modify (f : dstate ptr T H -> dstate ptr T H) : MD T H unit := modifyD f.
  (** the kit's [get]/[put] are over ITS record; D-level code reads [getD] (a [dstate]) — a project arm never needs them
      (DslZlib.v uses [modify] once, in [hstore], and [tget]/[tput]) *)

  Fixpoint mfor {A B} (l : list A) (f : A -> MD T H B) : MD T H (list B) :=
    match l with
    | [] => ret []
    | x :: t => y <- f x ;; ys <- mfor t f ;; ret (y :: ys)
    end.
  Fixpoint mrep_aux {A} (k : nat) (i : N) (f : N -> MD T H A) (acc : list A) : MD T H (list A) :=
    match k with
    | O => ret (rev' acc)
    | S k' => y <- f i ;; mrep_aux k' (N.succ i) f (y :: acc)
    end.
  (** [f 0; f 1; ...; f (n-1)] in order, results in order *)
  Definition mrep {A} (n : N) (f : N -> MD T H A) : MD T H (list A) := mrep_aux (N.to_nat n) 0 f [].
End MonadNames.

(* ------------------------------------------------------------------------- *)
(** ** The cursor: dsl_u8 .. dsl_bounded, dsl_take  (numeric pc / frame_end over the constant payload)                 *)
(* ------------------------------------------------------------------------- *)
Section Cursor.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable L : dsl_limits.
  Implicit Types (d : dstate ptr T H).

  (** dsl_u8: "if (V->pc >= V->frame_end) return 0; return V->prog[V->pc++];" *)
  Definition dsl_u8 : MD T H Z := pureD (fun d =>
    if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).

  Definition dsl_u16 : MD T H Z := a <- dsl_u8 ;; b <- dsl_u8 ;; ret (a + 256 * b).
  Definition dsl_u32 : MD T H Z := a <- dsl_u16 ;; b <- dsl_u16 ;; ret (a + 65536 * b).
  Definition dsl_u64 : MD T H Z := lo <- dsl_u32 ;; hi <- dsl_u32 ;; ret (lo + 4294967296 * hi).

  (** dsl_flag: "if (V->nbits == 0) { V->bits = dsl_u8(V); V->nbits = 8; } V->nbits--; b = bits & 1; bits >>= 1; return b;" *)
  Definition dsl_flag : MD T H bool :=
    d <- getD ;;
    (if d_nbits d =? 0 then (b <- dsl_u8 ;; modify (fun d => sd_nbits (sd_bits d b) 8)) else ret tt) ;;;
    pureD (fun d => (Z.odd (d_bits d), sd_nbits (sd_bits d (Z.shiftr (d_bits d) 1)) (d_nbits d - 1))).

  (** dsl_choice: "b = dsl_u8(V); return n ? (b % n) : 0u;" *)
  Definition dsl_choice (n : N) : MD T H N :=
    b <- dsl_u8 ;; ret (if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N).

  (** dsl_bounded: "v = dsl_u16(V); if (cap > DSL_BUF_MAX) cap = DSL_BUF_MAX; return v % (cap + 1);" *)
  Definition dsl_bounded (cap : N) : MD T H N :=
    x <- dsl_u16 ;;
    let cap' := if (DSL_BUF_MAX L <? cap)%N then DSL_BUF_MAX L else cap in
    ret (Z.to_N x mod (cap' + 1))%N.

  (** dsl_take: "want = dsl_bounded(V, cap); if (pc >= frame_end) { *out_n = 0; return ""; } avail = frame_end - pc;
      if (want > avail) want = avail; p = prog + pc; pc += want; *out_n = want; return p;"  — the slice; its length is [*out_n] *)
  Definition dsl_take (cap : N) : MD T H (list Z) :=
    want <- dsl_bounded cap ;;
    pureD (fun d =>
      let avail := d_fe d - d_pc d in
      let w := if avail <? Z.of_N want then avail else Z.of_N want in
      let w := if w <? 0 then 0 else w in
      (zslice (d_pc d) (d_pc d + w) (d_prog d), sd_pc d (d_pc d + w))).

  (** operand bytes left in the frame (dsl_expect_need's [frame_end - pc]) *)
  Definition fr_avail : MD T H N := pureD (fun d => (Z.to_N (d_fe d - d_pc d), d)).
  Definition get_cfg : MD T H (list Z) := pureD (fun d => (d_cfg d, d)).
End Cursor.

(* ------------------------------------------------------------------------- *)
(** ** The filler: dsl_rand, dsl_fill (the kit's pure xorshift functions on [d_rng])                                    *)
(* ------------------------------------------------------------------------- *)
Section Filler.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Definition dsl_rand : MD T H Z := pureD (fun d : dstate ptr T H =>
    let x := xorshift_next (d_rng d) in (m64 (x * rand_mult), sd_rng d x)).
  Definition dsl_fill (n : N) : MD T H (list Z) := pureD (fun d : dstate ptr T H =>
    let '(bs, x) := fill_bytes (N.to_nat n) (d_rng d) [] in (bs, sd_rng d x)).
End Filler.

(* ------------------------------------------------------------------------- *)
(** ** The arena: dsl_zalloc, dsl_dup, dsl_cstr, dsl_buf                                                              *)
(* ------------------------------------------------------------------------- *)
Section Arena.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable dmalloc : Z -> Monad.M St (option ptr).      (* malloc in the program monad (instance: Malloc/ProgDeps.raw_malloc) *)
  Variable L : dsl_limits.
  Implicit Types (d : dstate ptr T H).

  (** dsl_zalloc n: "if (n > DSL_BUF_MAX) return NULL; total = 16 + n; if (live + total > DSL_LIVE_MAX) return NULL;
      h =                     (total); if (!h) return NULL; memset(h, 0, total); h->next = arena; h->size = total;
      arena = h; live += total;"  Returns [true] iff granted.  The real malloc = [dmalloc total] (its syscall nodes);
      its refusal is the unreachable leaf (the run is never forced below the budget).  The block goes on [d_arena]. *)
  Definition dsl_zalloc (n : N) : MD T H bool :=
    d <- getD ;;
    if (DSL_BUF_MAX L <? n)%N then ret false
    else let total := (DSL_ARENA_HDR L + n)%N in
         if (DSL_LIVE_MAX L <? Z.to_N (d_live d) + total)%N then ret false
         else r <- liftP (dmalloc (Z.of_N total)) ;;
              match r with
              | None => unrD
              | Some p => modify (fun d => sd_arena_calls (sd_live (sd_arena d ((p, Z.of_N total) :: d_arena d))
                                                                (d_live d + Z.of_N total)) (N.succ (d_arena_calls d))) ;;;
                          ret true
              end.

  (** the model pointer of the newest arena block (what a walker relates the returned address to) *)
  Definition arena_top d : option ptr := match d_arena d with [] => None | (p, _) :: _ => Some p end.

  (** dsl_dup p n extra: "if (n > MAX || extra > MAX || n + extra > MAX) return NULL; q = dsl_zalloc(V, n + extra); memcpy" *)
  (* [comment removed for export]


 *)
  Definition dsl_dup (p : list Z) (extra : N) : MD T H (option (list Z)) :=
    let n := lengthN p in
    if ((DSL_BUF_MAX L <? n) || (DSL_BUF_MAX L <? extra) || (DSL_BUF_MAX L <? n + extra))%N%bool
    then ret None
    else ok <- dsl_zalloc (n + extra) ;;
         ret (if ok then Some (map byte_of p ++ repeatN extra 0) else None).

  (** dsl_cstr cap: "p = dsl_take(V, cap, &n); return dsl_dup(V, p, n, 1);" *)
  Definition dsl_cstr (cap : N) : MD T H (option (list Z)) := p <- dsl_take L cap ;; dsl_dup p 1.

  (** dsl_buf cap: "n = dsl_bounded(V, cap); p = dsl_zalloc(V, n ? n : 1); if (!p) return NULL; if (n) dsl_fill(V, p, n);" *)
  Definition dsl_buf (cap : N) : MD T H (option (list Z)) :=
    n <- dsl_bounded L cap ;;
    ok <- dsl_zalloc (if (n =? 0)%N then 1%N else n) ;;
    if ok then (bs <- dsl_fill n ;; ret (Some bs)) else ret None.

  Definition get_live : MD T H N := pureD (fun d => (Z.to_N (d_live d), d)).
End Arena.

(* ------------------------------------------------------------------------- *)
(** ** The output: dsl_fold, dsl_vnote_v, dsl_note, dsl_vnote, dsl_report, emit_raw                                   *)
(* ------------------------------------------------------------------------- *)
Section Output.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).   (* the stdout-model lens (instance: ps_so / set_so_ps) *)
  Variable L : dsl_limits.
  Implicit Types (d : dstate ptr T H).

  (** emit_bytes(p, n) = fwrite(p, 1, n, stdout): musl [__fwritex(p, n, stdout)] under FLOCK (lock = -1: no-op) *)
  Definition emitD (bs : list Z) : MD T H unit := liftP (stdout_fwritex get_so set_so bs).

  Definition dsl_fold (bs : list Z) : MD T H unit := modify (fun d => sd_digest d (fnv_fold (d_digest d) bs)).

  (** dsl_vnote_v fold line ([line] = the full vsnprintf rendering): "n = r < 239 ? r : 239; out_bytes += n;
      if (fold) dsl_fold(line, n); if (terse) return; if (out_written + n > DSL_OUT_MAX) return; out_written += n; emit_bytes(line, n);" *)
  Definition note_clip (line : list Z) : list Z := ltakeN (N.pred (DSL_LINE_MAX L)) line.

  Definition dsl_vnote_v (fold : bool) (line : list Z) : MD T H unit :=
    let l := note_clip line in
    let n := zlength l in
    d <- getD ;;
    modify (fun d => sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d)) ;;;
    if d_terse d then ret tt
    else if Z.of_N (DSL_OUT_MAX L) <? d_out_written d + n then ret tt
    else modify (fun d => sd_out (sd_out_written d (d_out_written d + n)) (l :: d_out d)) ;;; emitD l.

  Definition dsl_note (line : list Z) : MD T H unit := dsl_vnote_v true line.
  Definition dsl_vnote (line : list Z) : MD T H unit := dsl_vnote_v false line.
  (** dsl_report what rc p n = dsl_note("%s rc=%d n=%lu h=%016llx\n", ...) — the kit's [report_line] renderer *)
  Definition dsl_report (what : list Z) (rc : Z) (p : list Z) : MD T H unit := dsl_note (report_line what rc p).

  (** target_run's summary: "emit_bytes(line, n)" outside dsl_vnote_v (not counted, not capped, not folded) *)
  Definition emit_raw (bs : list Z) : MD T H unit := modify (fun d => sd_out d (bs :: d_out d)) ;;; emitD bs.
End Output.

(* ------------------------------------------------------------------------- *)
(** ** The allocation-failure schedule (               ):               ,                ; project state             *)
(* ------------------------------------------------------------------------- *)
Section Schedule.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  (**                (armed): "i =        ; return        (i);" — the kit's [       ] over (bits32, sched_ext cfg) *)
  Definition aef_alloc_deny : MD T H bool := pureD (fun d : dstate ptr T H =>
    let i := d_alloc_n d in (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) i, sd_alloc_n d (m32 (i + 1)))).
  Definition aef_alloc_count : MD T H Z := pureD (fun d : dstate ptr T H => (d_alloc_n d, d)).
  Definition tget : MD T H T := pureD (fun d : dstate ptr T H => (d_t d, d)).
  Definition tput (t : T) : MD T H unit := modify (fun d : dstate ptr T H => sd_t d t).
End Schedule.

(* ------------------------------------------------------------------------- *)
(** ** The handles: dsl_hclear, dsl_hput, dsl_hget, dsl_hdrop, dsl_hset (kit text over [d_h])                          *)
(* ------------------------------------------------------------------------- *)
Section Handles.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable L : dsl_limits.
  (** the project's destructor dsl_kill(V, kind, p, n): frees only, MUST NOT emit *)
  Variable kill : Z -> option H -> Z -> MD T H unit.
  Implicit Types (d : dstate ptr T H).

  Definition get_handles : MD T H (list (handle H)) := pureD (fun d => (d_h d, d)).
  Definition handle_at (slot : N) : MD T H (handle H) := pureD (fun d => (nthN slot (d_h d) h_empty, d)).

  (** dsl_hclear slot: "if (h[slot].kind != 0) { save; clear the slot; dsl_kill(V, kind, p, n); }" (cleared BEFORE the destructor) *)
  Definition dsl_hclear (slot : N) : MD T H unit :=
    e <- handle_at slot ;;
    if h_kind e =? 0 then ret tt
    else modify (fun d => sd_h d (set_nthN slot (d_h d) h_empty)) ;;; kill (h_kind e) (h_p e) (h_n e).

  (** dsl_hput kind p n: "slot = dsl_choice(V, DSL_HANDLES); dsl_hclear(V, slot); h[slot] = (kind, p, n); return slot;" *)
  Definition dsl_hput (kind : Z) (p : option H) (n : Z) : MD T H N :=
    slot <- dsl_choice (DSL_HANDLES L) ;;
    dsl_hclear slot ;;;
    modify (fun d => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := p; h_n := n |})) ;;;
    ret slot.

  (** dsl_hget kind: "start = dsl_choice(V, DSL_HANDLES); scan; return p (and *out_n = n) or NULL" — kit [hscan] *)
  Definition dsl_hget (kind : Z) : MD T H (option (N * handle H)) :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    pureD (fun d => match hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d) with
                    | None => (None, d)
                    | Some slot => (Some (slot, nthN slot (d_h d) h_empty), d)
                    end).

  (** dsl_hdrop kind: "start = dsl_choice; scan; if found { dsl_hclear; return 1; } return 0;" *)
  Definition dsl_hdrop (kind : Z) : MD T H bool :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    d <- getD ;;
    match hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d) with
    | None => ret false
    | Some slot => dsl_hclear slot ;;; ret true
    end.

  (** dsl_hset kind old newp n — kit [hset_scan] with the project's pointer-identity predicate [is_old] *)
  Definition dsl_hset (kind : Z) (is_old : option H -> bool) (newp : option H) (n : Z) : MD T H bool :=
    pureD (fun d => match hset_scan (d_h d) kind is_old newp n with
                    | None => (false, d)
                    | Some hs => (true, sd_h d hs)
                    end).
End Handles.
