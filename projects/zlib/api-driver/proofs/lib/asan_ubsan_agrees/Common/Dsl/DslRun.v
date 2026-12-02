(* [comment removed for export]




























 *)

From Stdlib Require Import ZArith NArith List Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes DslState.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.
Local Open Scope dslm_scope.

(* ------------------------------------------------------------------------- *)
(** ** The per-project contract                                               *)
(* ------------------------------------------------------------------------- *)

Record DslTarget (T H : Type) := {
  (** the budgets as the driver #defines them (dsl_defaults if it does not) *)
  dt_limits : dsl_limits;
  (**             , printed by the summary line *)
  dt_name : list byte;
  (** dsl_ops(): the modulus; the contract is 1..255 *)
  dt_ops : N;
  (** the project's state when main() starts (file-scope statics after
      C/C++ static initialisation) *)
  dt_init : T;
  (** the effect of target_run's [memset(&V, 0, sizeof V)] on the project:
      V->scratch[] reads zero again.  Identity for a project that keeps
      nothing in scratch. *)
  dt_reset : T -> T;
  (** dsl_begin / dsl_end: [None] = returned; [Some how] = the library
      ended the process (exit/abort) inside *)
  dt_begin : M T H (option death);
  dt_end : M T H (option death);
  (** dsl_step(V, op) with op ALREADY reduced modulo dsl_ops() *)
  dt_step : N -> M T H step_result;
  (** dsl_kill(V, kind, p, n): must not emit *)
  dt_kill : Z -> option H -> Z -> M T H unit;
  (** dsl_serialize(V, kind, p, n, S): Some stream (return 0) or None
      (nonzero: kind not observable).  Without                    always
      None ([fun _ _ _ => ret None]). *)
  dt_serialize : Z -> option H -> Z -> M T H (option (list byte))
}.

Arguments dt_limits {T H} _.    Arguments dt_name {T H} _.
Arguments dt_ops {T H} _.       Arguments dt_init {T H} _.
Arguments dt_reset {T H} _.     Arguments dt_begin {T H} _.
Arguments dt_end {T H} _.       Arguments dt_step {T H} _.
Arguments dt_kill {T H} _.      Arguments dt_serialize {T H} _.

(* ------------------------------------------------------------------------- *)
(** ** Frame headers (dsl_fetch, dsl_frame_hdr)                               *)
(* ------------------------------------------------------------------------- *)

(** dsl_fetch: "pc < prog_len ? prog[pc++] : 0" -- past the end it returns
    0 AND STAYS PUT. *)
Definition fetch (l : list byte) : Z * list byte :=
  match l with
  | [] => (0, [])
  | b :: t => (b, t)
  end.

(** The length part of dsl_frame_hdr, from the byte after the op byte:
    "lenb = fetch; if (lenb == 255) { lo = fetch; flen = lo | (fetch << 8); }
    else flen = lenb;".  Returns (flen, bytes after the header). *)
Definition hdr_len (l : list byte) : N * list byte :=
  let '(lenb, l1) := fetch l in
  if lenb =? 255
  then let '(lo, l2) := fetch l1 in
       let '(hi, l3) := fetch l2 in
       (Z.to_N (lo + 256 * hi), l3)
  else (Z.to_N lenb, l1).

(** One frame at the head of a NON-EMPTY program suffix: (op byte, operand
    bytes clamped to the program's end, the suffix after the frame).
    "frame_end = flen <= prog_len - pc ? pc + flen : prog_len". *)
Definition next_frame (l : list byte) : option (Z * list byte * list byte) :=
  match l with
  | [] => None
  | op :: t => let '(flen, t1) := hdr_len t in
               let '(body, rest) := lsplitN flen t1 in
               Some (op, body, rest)
  end.

(** The VM escape and its sub-ops. *)
Definition DSL_OP_VM : Z := 255.
Definition DSL_VOP_SNAP   : Z := 0.
Definition DSL_VOP_DIGEST : Z := 1.
Definition DSL_VOP_COUNT  : Z := 2.
Definition DSL_VOP_LAST   : Z := 3.
Definition DSL_VOP_LIVE   : Z := 4.
Definition DSL_VOP_SLOT   : Z := 5.
Definition DSL_VOP_OBJ    : Z := 6.
Definition DSL_VOP_ALLOC  : Z := 7.
Definition DSL_VOP_ALLOCS : Z := 8.

(* ------------------------------------------------------------------------- *)
(** ** dsl_unreached's count: a pure function of the remaining bytes          *)
(* ------------------------------------------------------------------------- *)

(** Is the frame at the head of [l] (l non-empty, head = its op byte) a
    CHECK frame?  "raw == 255 && (frame_end == pc || (prog[pc] !=      &&
    prog[pc] != ALLOCS))". *)
Definition is_check_frame (op : Z) (body : list byte) : bool :=
  (op =? DSL_OP_VM) &&
  match body with
  | [] => true
  | sub :: _ => negb ((sub =? DSL_VOP_SNAP) || (sub =? DSL_VOP_ALLOCS))
  end.

(** The header walk, structurally recursive on the byte list: [skip]
    bytes still belong to the previous frame (its header tail and body);
    a byte reached with [skip = 0] is an op byte, whose header is decoded
    by PEEKING at the following bytes exactly as dsl_frame_hdr fetches
    them (a missing byte reads 0 and consumes nothing). *)
Fixpoint unreached_walk (l : list byte) (skip : N) (n : N) : N :=
  match l with
  | [] => n
  | b :: t =>
      if (0 <? skip)%N then unreached_walk t (N.pred skip) n
      else
        (* header bytes present after the op byte, and flen *)
        let '(hdr_extra, flen) :=
          match t with
          | [] => (0%N, 0%N)
          | lenb :: t1 =>
              if lenb =? 255
              then match t1 with
                   | [] => (1%N, 0%N)
                   | lo :: [] => (2%N, Z.to_N lo)
                   | lo :: hi :: _ => (3%N, Z.to_N (lo + 256 * hi))
                   end
              else (1%N, Z.to_N lenb)
          end in
        let body_head := match ldropN hdr_extra t with
                         | [] => []            (* frame_end == pc *)
                         | x :: _ => if (flen =? 0)%N then [] else [x]
                         end in
        let n' := if is_check_frame b body_head then N.succ n else n in
        unreached_walk t (hdr_extra + flen)%N n'
  end.

Definition unreached_count (rest : list byte) : N := unreached_walk rest 0 0.

(* ------------------------------------------------------------------------- *)
(** ** The VM's own frames (dsl_snap, dsl_vop) and dsl_unreached              *)
(* ------------------------------------------------------------------------- *)

Section VM.
  Context {T H : Type}.
  Variable tgt : DslTarget T H.
  Let L := dt_limits tgt.
  Implicit Types (v : vm T H).

  Definition pass_fail (ok : bool) : list byte := if ok then s"pass" else s"FAIL".

  (** this repeat's schedule ticks: "               () - V->alloc_base" in
      [unsigned] arithmetic *)
  Definition alloc_this_repeat v : Z := m32 (v_alloc_n v - v_alloc_base v).

  Definition count_live (hs : list (handle H)) : N :=
    lengthN (filter (fun e => negb (h_kind e =? 0)) hs).

  (** "(unsigned)V->h[slot].kind == kind" *)
  Definition kind_matches_u (hk : Z) (kind : Z) : bool := m32 hk =? kind.

  (** dsl_snap: the state line, then one line per live slot in slot order. *)
  Definition snap_slot (i : N) : M T H unit :=
    e <- handle_at i ;;
    if h_kind e =? 0 then ret tt
    else r <- dt_serialize tgt (h_kind e) (h_p e) (h_n e) ;;
         match r with
         | None =>
             dsl_vnote L (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ (h_kind e) ++ s" ser=-" ++ [10])
         | Some stream =>
             let sr := ser_close L stream in
             dsl_vnote L (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ (h_kind e)
                          ++ s" ser=" ++ udecN (sr_n sr) ++ s"/" ++ hex16 (sr_h sr)
                          ++ (if sr_trunc sr then s" trunc" else []) ++ [10])
         end.

  Definition dsl_snap : M T H unit :=
    v <- get ;;
    dsl_vnote L (s"snap digest=" ++ hex16 (v_digest v) ++ s" steps=" ++ udecN (v_steps v)
                 ++ s" ok=" ++ udecN (v_n_ok v) ++ s" err=" ++ udecN (v_n_liberr v)
                 ++ s" skip=" ++ udecN (v_n_skip v) ++ s" last=" ++ sdecZ (v_last_rc v)
                 ++ s" live=" ++ udecN (count_live (v_h v)) ++ [10]) ;;;
    mrep (DSL_HANDLES L) snap_slot ;;;
    ret tt.

  Definition chk_enter : M T H unit :=
    modify (fun v => set_acct v (v_budget v) (v_steps v) (v_n_ok v) (v_n_liberr v) (v_n_skip v)
                                (v_saw_liberr v) (v_last_rc v) (N.succ (v_n_chk v)) (v_n_fail v) (v_failed v)).
  Definition chk_fail : M T H unit :=
    modify (fun v => set_acct v (v_budget v) (v_steps v) (v_n_ok v) (v_n_liberr v) (v_n_skip v)
                                (v_saw_liberr v) (v_last_rc v) (v_n_chk v) (N.succ (v_n_fail v)) true).

  (** The body of dsl_vop's switch for a CHECK sub (n_chk already bumped);
      returns [ok]. *)
  Definition vop_check (sub : Z) : M T H bool :=
    avail <- fr_avail ;;
    let need k := (k <=? avail)%N in
    if sub =? DSL_VOP_DIGEST then
      (if negb (need 8%N) then dsl_vnote L (s"expect digest short FAIL" ++ [10]) ;;; ret false
       else want <- dsl_u64 ;; v <- get ;;
            let ok := want =? v_digest v in
            dsl_vnote L (s"expect digest want=" ++ hex16 want ++ s" got=" ++ hex16 (v_digest v)
                         ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_COUNT then
      (if negb (need 5%N) then dsl_vnote L (s"expect count short FAIL" ++ [10]) ;;; ret false
       else sel <- dsl_u8 ;; want <- dsl_u32 ;; v <- get ;;
            if 3 <? sel then dsl_vnote L (s"expect count sel=" ++ udecZ sel ++ s" unknown FAIL" ++ [10]) ;;; ret false
            else let got := if sel =? 0 then v_steps v else if sel =? 1 then v_n_ok v
                            else if sel =? 2 then v_n_liberr v else v_n_skip v in
                 let ok := want =? Z.of_N got in
                 dsl_vnote L (s"expect count sel=" ++ udecZ sel ++ s" want=" ++ udecZ want
                              ++ s" got=" ++ udecN got ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_LAST then
      (if negb (need 1%N) then dsl_vnote L (s"expect last short FAIL" ++ [10]) ;;; ret false
       else want <- dsl_u8 ;; v <- get ;;
            if DSL_NONE <? want then dsl_vnote L (s"expect last want=" ++ udecZ want ++ s" unknown FAIL" ++ [10]) ;;; ret false
            else let ok := want =? v_last_rc v in
                 dsl_vnote L (s"expect last want=" ++ udecZ want ++ s" got=" ++ sdecZ (v_last_rc v)
                              ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_LIVE then
      (if negb (need 2%N) then dsl_vnote L (s"expect live short FAIL" ++ [10]) ;;; ret false
       else kind <- dsl_u8 ;; want <- dsl_u8 ;; v <- get ;;
            if DSL_KIND_MAX L <? kind then dsl_vnote L (s"expect live kind=" ++ udecZ kind ++ s" range FAIL" ++ [10]) ;;; ret false
            else let got := lengthN (filter (fun e => negb (h_kind e =? 0) &&
                                                      ((kind =? 0) || kind_matches_u (h_kind e) kind)) (v_h v)) in
                 let ok := (Z.to_N want =? got)%N in
                 dsl_vnote L (s"expect live kind=" ++ udecZ kind ++ s" want=" ++ udecZ want
                              ++ s" got=" ++ udecN got ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_SLOT then
      (if negb (need 2%N) then dsl_vnote L (s"expect slot short FAIL" ++ [10]) ;;; ret false
       else slot <- dsl_u8 ;; kind <- dsl_u8 ;;
            if Z.of_N (DSL_HANDLES L) <=? slot then dsl_vnote L (s"expect slot slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]) ;;; ret false
            else e <- handle_at (Z.to_N slot) ;;
                 let ok := kind_matches_u (h_kind e) kind in
                 dsl_vnote L (s"expect slot slot=" ++ udecZ slot ++ s" want=" ++ udecZ kind
                              ++ s" got=" ++ sdecZ (h_kind e) ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_OBJ then
      (if negb (need 14%N) then dsl_vnote L (s"expect obj short FAIL" ++ [10]) ;;; ret false
       else slot <- dsl_u8 ;; kind <- dsl_u8 ;; want_n <- dsl_u32 ;; want_h <- dsl_u64 ;;
            if Z.of_N (DSL_HANDLES L) <=? slot then dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]) ;;; ret false
            else e <- handle_at (Z.to_N slot) ;;
                 if h_kind e =? 0 then dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" dead FAIL" ++ [10]) ;;; ret false
                 else if negb (kind_matches_u (h_kind e) kind) then
                   dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" want kind=" ++ udecZ kind
                                ++ s" got kind=" ++ sdecZ (h_kind e) ++ s" FAIL" ++ [10]) ;;; ret false
                 else r <- dt_serialize tgt (h_kind e) (h_p e) (h_n e) ;;
                      match r with
                      | None => dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind
                                             ++ s" unsupported FAIL" ++ [10]) ;;; ret false
                      | Some stream =>
                          let sr := ser_close L stream in
                          let ok := ((Z.to_N want_n =? sr_n sr)%N && (want_h =? sr_h sr)) in
                          dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind
                                       ++ s" want=" ++ udecZ want_n ++ s"/" ++ hex16 want_h
                                       ++ s" got=" ++ udecN (sr_n sr) ++ s"/" ++ hex16 (sr_h sr)
                                       ++ (if sr_trunc sr then s" trunc" else [])
                                       ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok
                      end)
    else if sub =? DSL_VOP_ALLOC then
      (v <- get ;;
       let got := alloc_this_repeat v in
       if negb (need 4%N) then dsl_vnote L (s"expect alloc short FAIL" ++ [10]) ;;; ret false
       else want <- dsl_u32 ;;
            let ok := want =? got in
            dsl_vnote L (s"expect alloc want=" ++ udecZ want ++ s" got=" ++ udecZ got
                         ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else
      dsl_vnote L (s"expect unknown sub=" ++ udecZ sub ++ s" FAIL" ++ [10]) ;;; ret false.

  (** dsl_vop: one op-255 frame; [v_fr] holds its operand bytes. *)
  Definition dsl_vop : M T H unit :=
    avail <- fr_avail ;;
    if (avail =? 0)%N then
      chk_enter ;;; chk_fail ;;; dsl_vnote L (s"expect short sub=- FAIL" ++ [10])
    else
      sub <- dsl_u8 ;;
      if sub =? DSL_VOP_SNAP then dsl_snap
      else if sub =? DSL_VOP_ALLOCS then
        (v <- get ;; dsl_vnote L (s"allocs n=" ++ udecZ (alloc_this_repeat v) ++ [10]))
      else
        chk_enter ;;;
        ok <- vop_check sub ;;
        if ok then ret tt else chk_fail.

  (** dsl_unreached over the program suffix the loop left unread. *)
  Definition dsl_unreached (rest : list byte) : M T H unit :=
    let n := unreached_count rest in
    if (n =? 0)%N then ret tt
    else modify (fun v => set_acct v (v_budget v) (v_steps v) (v_n_ok v) (v_n_liberr v) (v_n_skip v)
                                     (v_saw_liberr v) (v_last_rc v) (v_n_chk v + n)%N (v_n_fail v + n)%N true) ;;;
         v <- get ;;
         dsl_vnote L (s"expect unreached n=" ++ udecN n ++ s" budget=" ++ udecN (v_step_max v)
                      ++ s" FAIL" ++ [10]).

  (* ----------------------------------------------------------------------- *)
  (** ** The dispatch loop                                                    *)
  (* ----------------------------------------------------------------------- *)

  Inductive frame_outcome := FO_next | FO_break | FO_died (d : death).

  (** One iteration of target_run's while body, from just after
      dsl_frame_hdr: "V.nbits = 0; V.budget++; if (raw == 255) dsl_vop;
      else { if (nops == 0 || nops > 255) break; V.steps++; r = dsl_step
      (op % nops) [bad_alloc catch]; last_rc = normalise r; fold [op%nops,
      last_rc]; count; }".  ("V.pc = V.frame_end" is the caller's: the
      model's cursor is the body list itself.) *)
  Definition frame_step (op : Z) (body : list byte) : M T H frame_outcome :=
    modify (fun v => set_bits (set_fr v body) (v_bits v) 0%N) ;;;
    modify (fun v => set_acct v (N.succ (v_budget v)) (v_steps v) (v_n_ok v) (v_n_liberr v) (v_n_skip v)
                                (v_saw_liberr v) (v_last_rc v) (v_n_chk v) (v_n_fail v) (v_failed v)) ;;;
    if op =? DSL_OP_VM then (dsl_vop ;;; ret FO_next)
    else
      let nops := dt_ops tgt in
      if ((nops =? 0) || (255 <? nops))%N then ret FO_break
      else
        modify (fun v => set_acct v (v_budget v) (N.succ (v_steps v)) (v_n_ok v) (v_n_liberr v) (v_n_skip v)
                                    (v_saw_liberr v) (v_last_rc v) (v_n_chk v) (v_n_fail v) (v_failed v)) ;;;
        let opn := (Z.to_N op mod nops)%N in
        r <- dt_step tgt opn ;;
        match r with
        | SR_die d => ret (FO_died d)
        | _ =>
            rc <- match r with
                  | SR_bad_alloc => dsl_note L (s"step: allocation refused (bad_alloc)" ++ [10]) ;;; ret DSL_LIBERR
                  | SR_rc x => ret x
                  | SR_die _ => ret DSL_SKIP (* unreachable *)
                  end ;;
            let last := if (rc =? DSL_OK) || (rc =? DSL_LIBERR) then rc else DSL_SKIP in
            dsl_fold [Z.of_N opn; last] ;;;
            modify (fun v =>
              set_acct v (v_budget v) (v_steps v)
                       (if last =? DSL_OK then N.succ (v_n_ok v) else v_n_ok v)
                       (if last =? DSL_LIBERR then N.succ (v_n_liberr v) else v_n_liberr v)
                       (if (last =? DSL_OK) || (last =? DSL_LIBERR) then v_n_skip v else N.succ (v_n_skip v))
                       (if last =? DSL_LIBERR then true else v_saw_liberr v)
                       last (v_n_chk v) (v_n_fail v) (v_failed v)) ;;;
            ret FO_next
        end.

  (** "while (V.pc < V.prog_len && V.budget < V.step_max) { ... }" with
      [fuel = step_max - budget].  Returns the unread program suffix (what
      dsl_unreached walks) and how the loop ended. *)
  Fixpoint run_frames (fuel : nat) (prog : list byte) (v : vm T H)
    : list byte * frame_outcome * vm T H :=
    match prog with
    | [] => ([], FO_next, v)          (* pc == prog_len: decided without looking at the budget *)
    | _ =>
      match fuel with
      | O => (prog, FO_next, v)       (* budget == step_max *)
      | S f =>
          match next_frame prog with
          | None => ([], FO_next, v)
          | Some (op, body, rest) =>
              match frame_step op body v with
              | (FO_next, v') => run_frames f rest v'
              | (FO_break, v') => (body ++ rest, FO_break, v')   (* pc is at the operands *)
              | (FO_died d, v') => (rest, FO_died d, v')
              end
          end
      end
    end.

  Lemma run_frames_nil fuel v : run_frames fuel [] v = ([], FO_next, v).
  Proof. destruct fuel; reflexivity. Qed.

  (* ----------------------------------------------------------------------- *)
  (** ** Teardown, summary, repeats                                           *)
  (* ----------------------------------------------------------------------- *)

  (** "for (k = DSL_KIND_MAX; k >= 1; k--) for (i = 0; i < DSL_HANDLES; i++)
      if (V.h[i].kind == k) dsl_hclear(&V, i);" then "for (i ...)
      dsl_hclear(&V, i);" *)
  Definition clear_kind (k : Z) : M T H unit :=
    mrep (DSL_HANDLES L) (fun i =>
      e <- handle_at i ;;
      if h_kind e =? k then dsl_hclear (dt_kill tgt) i else ret tt) ;;; ret tt.

  Fixpoint clear_kinds_desc (k : nat) : M T H unit :=
    match k with
    | O => ret tt
    | S k' => clear_kind (Z.of_nat k) ;;; clear_kinds_desc k'
    end.

  Definition teardown_handles : M T H unit :=
    clear_kinds_desc (Z.to_nat (DSL_KIND_MAX L)) ;;;
    mrep (DSL_HANDLES L) (fun i => dsl_hclear (dt_kill tgt) i) ;;; ret tt.

  (** The closing summary: "snprintf(line, 240, \"%s rep=%u steps=%lu ok=%lu
      err=%lu skip=%lu chk=%lu fail=%lu out=%lu digest=%016llx\n\", ...);
      n = min(r, 239); emit_bytes(line, n);" -- emitted even in terse mode,
      not counted in out_bytes, not capped, not folded. *)
  Definition summary_line (rep : N) v : list byte :=
    ltakeN (N.pred (DSL_LINE_MAX L))
      (dt_name tgt ++ s" rep=" ++ udecN rep ++ s" steps=" ++ udecN (v_steps v)
       ++ s" ok=" ++ udecN (v_n_ok v) ++ s" err=" ++ udecN (v_n_liberr v)
       ++ s" skip=" ++ udecN (v_n_skip v) ++ s" chk=" ++ udecN (v_n_chk v)
       ++ s" fail=" ++ udecN (v_n_fail v) ++ s" out=" ++ udecN (v_out_bytes v)
       ++ s" digest=" ++ hex16 (v_digest v) ++ [10]).

  (** THE SEED: "rng = 0x9E3779B97F4A7C15 ^ c1; if (rng == 0) rng =
      0x2545F4914F6CDD1D;" *)
  Definition seed_of (c1 : Z) : Z :=
    let r := Z.lxor 0x9E3779B97F4A7C15 c1 in if r =? 0 then 0x2545F4914F6CDD1D else r.

  (** "memset(&V, 0, sizeof V)" plus the field initialisations at the top
      of the repeat loop; the process-global parts (output so far, the
      schedule counter, the oracle, the project's statics) carry over. *)
  Definition fresh_vm (config : list byte) (repeats : N) (terse : bool) (step_max : N)
             (out : list (list byte)) (sched32 alloc_n : Z) (env : dsl_env) (arena_calls : N) (t : T)
    : vm T H :=
    let c1 := nthN 1 config 0 in
    {| v_fr := []; v_cfg := config; v_repeats := repeats; v_terse := terse; v_step_max := step_max;
       v_budget := 0; v_steps := 0; v_n_ok := 0; v_n_liberr := 0; v_n_skip := 0;
       v_saw_liberr := false; v_last_rc := DSL_NONE; v_n_chk := 0; v_n_fail := 0; v_failed := false;
       v_alloc_base := alloc_n;
       v_out_bytes := 0; v_out_written := 0; v_digest := fnv_basis; v_out := out;
       v_rng := seed_of c1; v_live := 0;
       v_h := repeatN (DSL_HANDLES L) h_empty;
       v_bits := 0; v_nbits := 0;
       v_sched32 := sched32; v_alloc_n := alloc_n; v_env := env; v_arena_calls := arena_calls;
       v_t := dt_reset tgt t |}.

  Inductive repeat_outcome := RP_done | RP_died (d : death).

  (** One execution of the program (one iteration of target_run's [for
      (rep ...)] body after [fresh_vm]). *)
  Definition run_repeat (rep : N) (payload : list byte) : M T H repeat_outcome :=
    b <- dt_begin tgt ;;
    match b with
    | Some d => ret (RP_died d)
    | None =>
        v <- get ;;
        let '(rest, fo, v1) := run_frames (N.to_nat (v_step_max v - v_budget v)) payload v in
        put v1 ;;;
        match fo with
        | FO_died d => ret (RP_died d)
        | _ =>
            dsl_unreached rest ;;;
            teardown_handles ;;;
            e <- dt_end tgt ;;
            match e with
            | Some d => ret (RP_died d)
            | None =>
                (* dsl_arena_release: live = 0 *)
                modify (fun v => set_arena v 0%N (v_arena_calls v)) ;;;
                v2 <- get ;;
                emit_raw (summary_line rep v2) ;;;
                ret RP_done
            end
        end
    end.

  (** How target_run ended, as main() sees it. *)
  Inductive run_outcome :=
    | RO_returned (status : Z)   (* target_run returned [status] *)
    | RO_died (d : death).       (* the process ended inside an op *)

  Record run_result := {
    rr_out : list (list byte);   (* emit_bytes chunks, in call order *)
    rr_outcome : run_outcome;
    rr_alloc_n : Z;              (*                () afterwards *)
    rr_t : T                     (* the project's statics afterwards *)
  }.

  Definition rr_stdout (r : run_result) : list byte := List.concat (rr_out r).

  Fixpoint run_repeats (k : nat) (rep : N) (config payload : list byte)
           (repeats : N) (terse : bool) (step_max : N)
           (out : list (list byte)) (sched32 alloc_n : Z) (env : dsl_env) (arena_calls : N) (t : T)
           (status : Z) (any_failed : bool) : run_result :=
    match k with
    | O => {| rr_out := rev' out;
              rr_outcome := RO_returned (if any_failed then 3 else status);
              rr_alloc_n := alloc_n; rr_t := t |}
    | S k' =>
        let v0 := fresh_vm config repeats terse step_max out sched32 alloc_n env arena_calls t in
        let '(o, v1) := run_repeat rep payload v0 in
        match o with
        | RP_died d => {| rr_out := rev' (v_out v1); rr_outcome := RO_died d;
                            rr_alloc_n := v_alloc_n v1; rr_t := v_t v1 |}
        | RP_done =>
            run_repeats k' (N.succ rep) config payload repeats terse step_max
                        (v_out v1) sched32 (v_alloc_n v1) (v_env v1) (v_arena_calls v1) (v_t v1)
                        (if v_saw_liberr v1 then 1 else status)
                        (any_failed || v_failed v1)
        end
    end.

  (** src/dsl.h target_run(config, payload), the schedule armed with
      [bits32] (cli.c: target_alloc_init) and the project's statics [t0]
      (normally [dt_init tgt]).  "c0 = config[0] or 0; repeats = 1 + (c0 &
      3); terse = (c0 >> 2) & 1; scale = (c0 >> 3) & 3; step_max =
      DSL_STEPS << (2 * scale)". *)
  Definition target_run_from (t0 : T) (alloc_n0 : Z) (arena_calls0 : N) (env : dsl_env)
             (bits32 : Z) (config payload : list byte) : run_result :=
    let c0 := nthN 0 config 0 in
    let repeats := (1 + Z.to_N (c0 mod 4))%N in
    let terse := Z.testbit c0 2 in
    let scale := (c0 / 8) mod 4 in
    let step_max := N.shiftl (DSL_STEPS L) (Z.to_N (2 * scale)) in
    run_repeats (N.to_nat repeats) 0 config payload repeats terse step_max
                [] bits32 alloc_n0 env arena_calls0 t0 0 false.

  Definition target_run (env : dsl_env) (bits32 : Z) (config payload : list byte) : run_result :=
    target_run_from (dt_init tgt) 0 0%N env bits32 config payload.

  (* ----------------------------------------------------------------------- *)
  (** ** src/cli.c main()                                                     *)
  (* ----------------------------------------------------------------------- *)

  Inductive cli_outcome :=
    | CO_exit (status : Z)     (* main returned [status]: exit() flushes stdout *)
    | CO_died (d : death).     (* the process ended inside target_run *)

  Record cli_result := {
    cr_stdout : list (list byte);   (* emit_bytes (fwrite) calls, in order *)
    cr_stderr : list byte;          (* cli.c's DIAG text, or the death's *)
    cr_outcome : cli_outcome
  }.

  Definition MAX_INPUT : N := 67108864.
  Definition HDR_MIN : N := 6.
  Definition COUNT_MAX : Z := 251.

  (** main(argc = 2) over the bytes of the file named by argv[1] (the
      open/read error paths and argc != 2 are outside the model: they
      depend on the filesystem, not on the file's bytes).  read_all refuses
      a file of MAX_INPUT bytes or more. *)
  Definition cli_main (env : dsl_env) (file : list byte) : cli_result :=
    let len := lengthN file in
    if (MAX_INPUT <=? len)%N then
      {| cr_stdout := []; cr_stderr := s"cli: input >= 67108864 bytes, refused" ++ [10];
         cr_outcome := CO_exit 2 |}
    else if (len <? HDR_MIN)%N then
      {| cr_stdout := []; cr_stderr := s"cli: input shorter than header" ++ [10];
         cr_outcome := CO_exit 2 |}
    else
      let cfg_word := nthN 0 file 0 + 256 * nthN 1 file 0 in
      let count_allocs := Z.testbit cfg_word 15 in
      let config_len := Z.to_N (cfg_word mod 32768) in
      if (len <? HDR_MIN + config_len)%N then
        {| cr_stdout := []; cr_stderr := s"cli: config_len overruns input" ++ [10];
           cr_outcome := CO_exit 2 |}
      else
        let '(config, p) := lsplitN config_len (ldropN 2 file) in
        let '(bm, payload) := lsplitN 4 p in
        let bits32 := le_value bm in
        let r := target_run env bits32 config payload in
        match rr_outcome r with
        | RO_died d => {| cr_stdout := rr_out r; cr_stderr := d_stderr d; cr_outcome := CO_died d |}
        | RO_returned st =>
            let st' := if count_allocs
                       then (if rr_alloc_n r <? COUNT_MAX then rr_alloc_n r else COUNT_MAX)
                       else st in
            {| cr_stdout := rr_out r; cr_stderr := []; cr_outcome := CO_exit st' |}
        end.
End VM.
