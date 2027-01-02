(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtLoop — the model of compress_roundtrip_full_fuzzer.c's own code (definitions only).  The harness is the
      merged file with md5          

    A line-for-line transcription of the harness's C: the settings decoder (rt_settings.c), plan_decode, oneshot,
    run_init / run_end, expect, inflate_call, inflate_feed, inflate_drain, deflate_step, stream_done, stream_mem,
    stream_file and LLVMFuzzerTestOneInput.

    - The zlib calls are PARAMETERS ([zops]): their state types, deflateInit2 / deflate / deflateEnd,
      inflateInit2 / inflate / inflateEnd, the four total counters, compressBound, compress2 and uncompress2.  So this
      file chooses neither RT nor S5 nor spec/zmodel; each instance does.  A counter accessor returns the C field's
      value (an unsigned 64-bit number), so the comparisons below are the C's.
    - Allocation never fails here (the forced-only reading): a refusal is excluded by the rows' budget premise, so
      rt_zalloc's and rt_xmalloc's NULL paths are not modelled.
    - The file system of streaming-file mode is [rt_fs]: what the bare name resolves to, and an oracle saying which
      of the harness's fs calls fail (any open, read or close may).  A regular file reads deterministically, as lps
      gives it, and a read whose offset plus count passes 2^63 - 1 fails, as lps's -EINVAL does; the binary walks
      bridge lps to this under the premise FS_LEN (RtGlueIface).
    - Every abort() of the C is one constructor of [rt_abort].  The result is [ROk tr] (the harness returned 0, tr
      its fs calls newest first), [RAb a], or [RNoFuel] (the fuel ran out; every loop takes the fuel). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 0. Small things *)

Definition rlen (l : list Z) : Z := Z.of_nat (length l).
Definition leqb (a b : list Z) : bool := if list_eq_dec Z.eq_dec a b then true else false.
Definition is_nil (l : list Z) : bool := match l with [] => true | _ => false end.

(** zlib.h's constants, under local names. *)
Definition RZ_OK : Z := 0.
Definition RZ_STREAM_END : Z := 1.
Definition RZ_DATA_ERROR : Z := -3.
Definition RZ_BUF_ERROR : Z := -5.
Definition RZ_NO_FLUSH : Z := 0.
Definition RZ_PARTIAL_FLUSH : Z := 1.
Definition RZ_SYNC_FLUSH : Z := 2.
Definition RZ_FULL_FLUSH : Z := 3.
Definition RZ_FINISH : Z := 4.
Definition RZ_BLOCK : Z := 5.
Definition RZ_TREES : Z := 6.

(** The harness's constants: RT_PIECE_MAX, rt_mem.h's default RT_INPUT_CAP, RT_STALL_MAX, RT_STEPS. *)
Definition RT_PIECE_MAX : Z := 65536.
Definition RT_INPUT_CAP : Z := 2 ^ 28.
Definition RT_STALL_MAX : Z := 1024.
Definition RT_STEPS : nat := 8.

(** ** 1. The settings decoder (rt_settings.c) and plan_decode.  A read past the end gives 0. *)

Definition rd8 (c : list Z) : Z * list Z := match c with [] => (0, []) | b :: r => (b, r) end.
Definition rd16 (c : list Z) : Z * list Z :=
  let '(lo, c1) := rd8 c in let '(hi, c2) := rd8 c1 in (lo + 256 * hi, c2).

(** format: 0 zlib, 1 raw, 2 gzip (the RT_FMT_ names); strategy: 0 default, 1 filtered, 2 Huffman-only, 3 RLE, 4 fixed. *)
Definition level_of (b : Z) : Z := b mod 11 - 1.
Definition strategy_of (b : Z) : Z := b mod 5.
Definition window_of (fmt b : Z) : Z := if fmt =? 0 then 8 + b mod 8 else 9 + b mod 7.
Definition wbits_of (fmt w : Z) : Z := if fmt =? 1 then - w else if fmt =? 2 then 16 + w else w.
Definition iwbits_of (fmt window b : Z) : Z :=
  let w := if (fmt =? 0) && (window <? 9) then 9 else window in
  let span := 16 - w in
  if fmt =? 1 then - (w + b mod span) else
  let k := b mod (2 * (span + 1)) in
  let '(k', base) := if span <? k then (k - (span + 1), 32) else (k, if fmt =? 2 then 16 else 0) in
  base + (if k' =? 0 then 0 else w + (k' - 1)).

Record rt_settings : Type := mkSet {
  s_level : Z; s_strategy : Z; s_format : Z; s_window : Z; s_wbits : Z; s_mem : Z; s_iwbits : Z }.

Definition settings_decode (c : list Z) : rt_settings * list Z :=
  let '(b0, c) := rd8 c in let '(b1, c) := rd8 c in let '(b2, c) := rd8 c in
  let '(b3, c) := rd8 c in let '(b4, c) := rd8 c in let '(b5, c) := rd8 c in
  let fmt := b2 mod 3 in
  let w := window_of fmt b3 in
  (mkSet (level_of b0) (strategy_of b1) fmt w (wbits_of fmt w) (1 + b4 mod 9) (iwbits_of fmt w b5), c).

Definition dflush_of (b : Z) : Z := nth (Z.to_nat (b mod 5)) [RZ_NO_FLUSH; RZ_PARTIAL_FLUSH; RZ_SYNC_FLUSH;
                                                               RZ_FULL_FLUSH; RZ_BLOCK] RZ_NO_FLUSH.
Definition iflush_of (b : Z) : Z := nth (Z.to_nat (b mod 5)) [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES;
                                                               RZ_FINISH] RZ_NO_FLUSH.
Definition piece_of (c : list Z) (max : Z) : Z * list Z :=
  let '(s, c) := rd8 c in let '(v, c) := rd16 c in
  let p := 1 + Z.shiftr v (s mod 17) in (1 + (p - 1) mod max, c).

(** rt_deflate_room *)
Definition droom (fl room : Z) : Z :=
  if ((fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH)) && (room <? 7) then 7 else room.

Record rt_step : Type := mkStep { st_in : Z; st_out : Z; st_flush : Z }.

Record rt_plan : Type := mkPlan {
  p_set : rt_settings; p_file : bool; p_finlast : bool;
  p_nd : nat; p_d : list rt_step; p_ni : nat; p_i : list rt_step }.

Fixpoint steps_of (n : nat) (fl : Z -> Z) (c : list Z) : list rt_step * list Z :=
  match n with
  | O => ([], c)
  | S n' =>
      let '(i, c) := piece_of c RT_PIECE_MAX in let '(o, c) := piece_of c RT_PIECE_MAX in let '(f, c) := rd8 c in
      let '(rest, c) := steps_of n' fl c in (mkStep i o (fl f) :: rest, c)
  end.

Definition plan_decode (c : list Z) : rt_plan * list Z :=
  let '(s, c) := settings_decode c in
  let '(m, c) := rd8 c in
  let '(bd, c) := rd8 c in
  let '(dsteps, c) := steps_of RT_STEPS dflush_of c in
  let '(bi, c) := rd8 c in
  let '(isteps, c) := steps_of RT_STEPS iflush_of c in
  (mkPlan s (Z.odd m) (Z.odd (Z.shiftr m 1)) (S (Z.to_nat (bd mod 8))) dsteps (S (Z.to_nat (bi mod 8))) isteps, c).

(** ** 2. The zlib calls, as parameters *)

Record zops : Type := mkZops {
  DS : Type;
  IS : Type;
  (** deflateInit2(level, Z_DEFLATED, windowBits, memLevel, strategy): the code and the stream *)
  d_init : Z -> Z -> Z -> Z -> Z * DS;
  (** deflate(flush) with this unread input and this room: the code, the stream, the bytes taken, the bytes written *)
  d_call : DS -> list Z -> Z -> Z -> Z * DS * Z * list Z;
  d_end : DS -> Z;
  d_tin : DS -> Z;
  d_tout : DS -> Z;
  (** inflateInit2(windowBits) *)
  i_init : Z -> Z * IS;
  i_call : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z;
  i_end : IS -> Z;
  i_tin : IS -> Z;
  i_tout : IS -> Z;
  c_bound : Z -> Z;
  (** compress2(dest of this room, source, level): the code and the bytes written *)
  c_compress2 : list Z -> Z -> Z -> Z * list Z;
  (** uncompress2(dest of this room, source): the code, the bytes written, the source bytes used *)
  c_uncompress2 : list Z -> Z -> Z * list Z * Z
}.

(** ** 3. Results, aborts, the file system *)

Inductive rt_abort : Type :=
| A1_compress2 | A2_uncompress2 | A3_oneshot_len | A4_oneshot_cmp
| A5_dinit | A6_iinit | A7_dend | A8_iend
| A9_exp_over | A10_exp_cmp | A11_exp_eof | A12_exp_fcmp
| A13_i_code | A14_feed_end | A15_feed_stall | A16_drain_end | A17_drain_stall | A18_drain_tot
| A19_d_code | A20_d_stall | A21_done_end | A22_done_cnt | A23_done_avail
| A24_mem_off | A25_file_buf | A26_file_long.

Inductive rres (A : Type) : Type := ROk (a : A) | RAb (x : rt_abort) | RNoFuel.
Arguments ROk {A} a.
Arguments RAb {A} x.
Arguments RNoFuel {A}.

Definition rbind {A B : Type} (m : rres A) (f : A -> rres B) : rres B :=
  match m with ROk a => f a | RAb x => RAb x | RNoFuel => RNoFuel end.

(** rt_check *)
Definition chk (ret a b c : Z) (x : rt_abort) : rres unit :=
  if (ret =? a) || (ret =? b) || (ret =? c) then ROk tt else RAb x.

(** The harness's fs calls, for the trace: descriptor 1 feeds deflate, descriptor 2 checks inflate's bytes.  A failed
    read has got = -1. *)
Inductive rt_ev : Type :=
| EvOpen (which : Z) (ok : bool)
| EvRead (which : Z) (want got : Z)
| EvClose (which : Z).

Inductive rt_file : Type := RFNone | RFDir | RFReg (d : list Z).

Record rt_fs : Type := mkFs { fs_file : rt_file; fs_fail : nat -> bool }.

(** What inflate's bytes are checked against: the data and the offset reached (whole-file mode), or the second
    descriptor's offset and its buffered bytes not yet compared, ebuf[e_off, e_have) (streaming-file mode). *)
Inductive esrc : Type := ESWhole (exp : list Z) (off : Z) | ESFile (off2 : Z) (buf : list Z).

Inductive dexit : Type := DXStop | DXEnd | DXBreak.

(** ** 4. The loop *)

Section Loop.
Variable zo : zops.
Variable pl : rt_plan.
Variable fs : rt_fs.

Record rrun : Type := mkRun {
  r_ds : DS zo; r_is : IS zo;
  r_din : list Z;        (* deflate's unread input *)
  r_iin : list Z;        (* inflate's unread input *)
  r_ik : nat;            (* inflate calls so far *)
  r_end : bool;          (* inflate answered Z_STREAM_END *)
  r_es : esrc;
  r_k : nat;             (* fs calls so far: the failure oracle's index *)
  r_tr : list rt_ev }.   (* the fs calls so far, newest first *)

Definition set_din (r : rrun) (x : list Z) : rrun :=
  mkRun (r_ds r) (r_is r) x (r_iin r) (r_ik r) (r_end r) (r_es r) (r_k r) (r_tr r).
Definition set_iin (r : rrun) (x : list Z) : rrun :=
  mkRun (r_ds r) (r_is r) (r_din r) x (r_ik r) (r_end r) (r_es r) (r_k r) (r_tr r).
Definition set_es (r : rrun) (e : esrc) : rrun :=
  mkRun (r_ds r) (r_is r) (r_din r) (r_iin r) (r_ik r) (r_end r) e (r_k r) (r_tr r).
Definition set_ds_din (r : rrun) (d : DS zo) (x : list Z) : rrun :=
  mkRun d (r_is r) x (r_iin r) (r_ik r) (r_end r) (r_es r) (r_k r) (r_tr r).
Definition add_ev (r : rrun) (e : rt_ev) : rrun :=
  mkRun (r_ds r) (r_is r) (r_din r) (r_iin r) (r_ik r) (r_end r) (r_es r) (S (r_k r)) (e :: r_tr r).

Definition dstep (k : nat) : rt_step := nth (Nat.modulo k (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH).
(** The C's inflate call count is an unsigned long, so it picks pl->i[(k mod 2^64) mod ni].  (The deflate count
    needs no wrap: each deflate step reads at least one byte, so it stays below the input's length.) *)
Definition istep (k : nat) : rt_step :=
  nth (Z.to_nat ((Z.of_nat k mod 2 ^ 64) mod Z.of_nat (p_ni pl))) (p_i pl) (mkStep 1 1 RZ_NO_FLUSH).

Definition fs_open (k : nat) : bool :=
  negb (fs_fail fs k) && match fs_file fs with RFNone => false | _ => true end.
(** lps answers a read with -EINVAL when the offset plus the count passes 2^63 - 1 ([rw_pos_einvalb] in
    Sys/Fs/ReadWrite.v, applied by [read_spec]'s FdFile arm to the unclamped count), so the model's read fails there
    too. *)
Definition fs_read (k : nat) (off want : Z) : option (list Z) :=
  if fs_fail fs k then None else
  if 2 ^ 63 - 1 <? off + want then None else
  match fs_file fs with
  | RFReg d => Some (firstn (Z.to_nat want) (skipn (Z.to_nat off) d))
  | _ => None
  end.

(** expect, streaming-file arm *)
Fixpoint expect_file (fuel : nat) (r : rrun) (q : list Z) : rres (bool * rrun) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      match q with
      | [] => ROk (true, r)
      | _ :: _ =>
          match r_es r with
          | ESWhole _ _ => ROk (true, r)
          | ESFile off2 buf =>
              match buf with
              | [] =>
                  let want := Z.min (rlen q) RT_PIECE_MAX in
                  match fs_read (r_k r) off2 want with
                  | None => ROk (false, add_ev r (EvRead 2 want (-1)))
                  | Some bs =>
                      if rlen bs =? 0 then RAb A11_exp_eof
                      else expect_file fuel' (set_es (add_ev r (EvRead 2 want (rlen bs))) (ESFile (off2 + rlen bs) bs)) q
                  end
              | _ :: _ =>
                  let m := Nat.min (length buf) (length q) in
                  if leqb (firstn m q) (firstn m buf)
                  then expect_file fuel' (set_es r (ESFile off2 (skipn m buf))) (skipn m q)
                  else RAb A12_exp_fcmp
              end
          end
      end
  end.

(** expect: check the bytes inflate just gave; false = RT_STOP *)
Definition expect (fuel : nat) (r : rrun) (q : list Z) : rres (bool * rrun) :=
  match r_es r with
  | ESWhole exp off =>
      if rlen exp - off <? rlen q then RAb A9_exp_over
      else if leqb q (firstn (length q) (skipn (Z.to_nat off) exp)) then ROk (true, set_es r (ESWhole exp (off + rlen q)))
      else RAb A10_exp_cmp
  | ESFile _ _ => expect_file fuel r q
  end.

(** inflate_call: (go, moved, run) *)
Definition inflate_call (fuel : nat) (r : rrun) : rres (bool * bool * rrun) :=
  let st := istep (r_ik r) in
  match i_call zo (r_is r) (r_iin r) (st_out st) (st_flush st) with
  | (ret, is1, used, outb) =>
      rbind (chk ret RZ_OK RZ_BUF_ERROR RZ_STREAM_END A13_i_code) (fun _ =>
      let r1 := mkRun (r_ds r) is1 (r_din r) (skipn (Z.to_nat used) (r_iin r)) (S (r_ik r))
                      (r_end r || (ret =? RZ_STREAM_END)) (r_es r) (r_k r) (r_tr r) in
      let moved := negb (rlen outb =? 0) || negb (used =? 0) in
      rbind (expect fuel r1 outb) (fun '(go, r2) => ROk (go, moved, r2)))
  end.

(** inflate_feed: [rest] is the part of deflate's output not yet handed to inflate *)
Fixpoint inflate_feed (fuel : nat) (r : rrun) (rest : list Z) (stall : Z) (last : bool) : rres (bool * rrun) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      let '(r, rest) :=
        match r_iin r, rest with
        | [], _ :: _ =>
            let piece := Z.min (st_in (istep (r_ik r))) (rlen rest) in
            (set_iin r (firstn (Z.to_nat piece) rest), skipn (Z.to_nat piece) rest)
        | _, _ => (r, rest)
        end in
      if is_nil (r_iin r) && is_nil rest && (negb last || r_end r) then ROk (true, r)
      else if r_end r then RAb A14_feed_end
      else
        rbind (inflate_call fuel' r) (fun '(go, moved, r') =>
        if negb go then ROk (false, r')
        else
          let stall' := if moved then 0 else stall + 1 in
          if RT_STALL_MAX <? stall' then RAb A15_feed_stall else inflate_feed fuel' r' rest stall' last)
  end.

(** inflate_drain *)
Fixpoint inflate_drain (fuel : nat) (r : rrun) (stall : Z) : rres (bool * rrun) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      if i_tout zo (r_is r) <? d_tin zo (r_ds r) then
        if r_end r then RAb A16_drain_end
        else
          rbind (inflate_call fuel' r) (fun '(go, moved, r') =>
          if negb go then ROk (false, r')
          else
            let stall' := if moved then 0 else stall + 1 in
            if RT_STALL_MAX <? stall' then RAb A17_drain_stall else inflate_drain fuel' r' stall')
      else if i_tout zo (r_is r) =? d_tin zo (r_ds r) then ROk (true, r)
      else RAb A18_drain_tot
  end.

(** deflate_step's loop *)
Fixpoint dloop (fuel : nat) (r : rrun) (fl room stall : Z) : rres (dexit * rrun) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      match d_call zo (r_ds r) (r_din r) room fl with
      | (ret, ds1, used, made) =>
          rbind (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code) (fun _ =>
          let full := rlen made =? room in
          let moved := negb (rlen made =? 0) || negb (used =? 0) in
          let r1 := set_ds_din r ds1 (skipn (Z.to_nat used) (r_din r)) in
          rbind (inflate_feed fuel' r1 made 0 (ret =? RZ_STREAM_END)) (fun '(go, r2) =>
          if negb go then ROk (DXStop, r2)
          else if ret =? RZ_STREAM_END then ROk (DXEnd, r2)
          else if negb (fl =? RZ_FINISH) && is_nil (r_din r2) && negb full then ROk (DXBreak, r2)
          else
            let stall' := if moved then 0 else stall + 1 in
            if RT_STALL_MAX <? stall' then RAb A20_d_stall else dloop fuel' r2 fl room stall'))
      end
  end.

(** deflate_step: (go, run) *)
Definition deflate_step (fuel : nat) (r : rrun) (p : list Z) (fl room : Z) : rres (bool * rrun) :=
  rbind (dloop fuel (set_din r p) fl (droom fl room) 0) (fun '(x, r') =>
  match x with
  | DXStop => ROk (false, r')
  | DXEnd => ROk (true, r')
  | DXBreak =>
      if (fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH) then inflate_drain fuel r' 0
      else ROk (true, r')
  end).

Definition stream_done (r : rrun) (total : Z) : rres unit :=
  if negb (r_end r) then RAb A21_done_end
  else if negb ((d_tin zo (r_ds r) =? total) && (i_tout zo (r_is r) =? total)
                && (i_tin zo (r_is r) =? d_tout zo (r_ds r))) then RAb A22_done_cnt
  else if negb (is_nil (r_iin r)) then RAb A23_done_avail
  else ROk tt.

Definition run_init (es : esrc) (k : nat) (tr : list rt_ev) : rres rrun :=
  let s := p_set pl in
  match d_init zo (s_level s) (s_wbits s) (s_mem s) (s_strategy s) with
  | (dret, ds0) =>
      rbind (chk dret RZ_OK RZ_OK RZ_OK A5_dinit) (fun _ =>
      match i_init zo (s_iwbits s) with
      | (iret, is0) => rbind (chk iret RZ_OK RZ_OK RZ_OK A6_iinit) (fun _ => ROk (mkRun ds0 is0 [] [] 0%nat false es k tr))
      end)
  end.

Definition run_end (r : rrun) (finished : bool) : rres unit :=
  let dret := d_end zo (r_ds r) in
  rbind (if finished then chk dret RZ_OK RZ_OK RZ_OK A7_dend else chk dret RZ_OK RZ_DATA_ERROR RZ_DATA_ERROR A7_dend)
        (fun _ => chk (i_end zo (r_is r)) RZ_OK RZ_OK RZ_OK A8_iend).

Definition oneshot (data : list Z) : rres unit :=
  let n := rlen data in
  if RT_INPUT_CAP <? n then ROk tt else
  match c_compress2 zo data (c_bound zo n) (s_level (p_set pl)) with
  | (cret, comp) =>
      rbind (chk cret RZ_OK RZ_OK RZ_OK A1_compress2) (fun _ =>
      match c_uncompress2 zo comp n with
      | (uret, outb, slen) =>
          rbind (chk uret RZ_OK RZ_OK RZ_OK A2_uncompress2) (fun _ =>
          if negb ((rlen outb =? n) && (slen =? rlen comp)) then RAb A3_oneshot_len
          else if (n =? 0) || leqb outb data then ROk tt else RAb A4_oneshot_cmp)
      end)
  end.

(** stream_mem's while loop: (run, dk, finished).  deflate_step's answer is ignored, as the C's (void) does. *)
Fixpoint mem_loop (fuel : nat) (r : rrun) (data : list Z) (off : Z) (dk : nat) (finished : bool)
    : rres (rrun * nat * bool) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      let n := rlen data in
      if off <? n then
        let st := dstep dk in
        let piece := Z.min (n - off) (st_in st) in
        let fl := if p_finlast pl && (off + piece =? n) then RZ_FINISH else st_flush st in
        rbind (deflate_step fuel' r (firstn (Z.to_nat piece) (skipn (Z.to_nat off) data)) fl (st_out st))
          (fun '(_, r') => mem_loop fuel' r' data (off + piece) (S dk) (finished || (fl =? RZ_FINISH)))
      else ROk (r, dk, finished)
  end.

Definition stream_mem (fuel : nat) (data : list Z) (tr : list rt_ev) : rres (list rt_ev) :=
  rbind (run_init (ESWhole data 0) 0%nat tr) (fun r0 =>
  rbind (mem_loop fuel r0 data 0 0%nat false) (fun '(r1, dk, finished) =>
  rbind (if finished then ROk r1
         else rbind (deflate_step fuel r1 [] RZ_FINISH (st_out (dstep dk))) (fun '(_, r) => ROk r)) (fun r2 =>
  rbind (stream_done r2 (rlen data)) (fun _ =>
  rbind (match r_es r2 with
         | ESWhole _ off => if off =? rlen data then ROk tt else RAb A24_mem_off
         | ESFile _ _ => ROk tt
         end) (fun _ =>
  rbind (run_end r2 true) (fun _ => ROk (r_tr r2))))))).

(** stream_file's for loop: (go, run, total) *)
Fixpoint file_loop (fuel : nat) (r : rrun) (off1 total : Z) (dk : nat) : rres (bool * rrun * Z) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      let st := dstep dk in
      match fs_read (r_k r) off1 (st_in st) with
      | None => ROk (false, add_ev r (EvRead 1 (st_in st) (-1)), total)
      | Some bs =>
          let r1 := add_ev r (EvRead 1 (st_in st) (rlen bs)) in
          if rlen bs =? 0 then
            rbind (deflate_step fuel' r1 [] RZ_FINISH (st_out st)) (fun '(go, r2) => ROk (go, r2, total))
          else
            rbind (deflate_step fuel' r1 bs (st_flush st) (st_out st)) (fun '(go, r2) =>
            if go then file_loop fuel' r2 (off1 + rlen bs) (total + rlen bs) (S dk)
            else ROk (false, r2, total + rlen bs))
      end
  end.

(** after the loop, when it ended GO: stream_done, the second descriptor's buffer empty, and one more read of it at
    end of file *)
Definition file_tail (r : rrun) (total : Z) : rres (bool * rrun) :=
  rbind (stream_done r total) (fun _ =>
  match r_es r with
  | ESFile off2 buf =>
      if negb (is_nil buf) then RAb A25_file_buf
      else
        match fs_read (r_k r) off2 RT_PIECE_MAX with
        | Some bs =>
            if 0 <? rlen bs then RAb A26_file_long else ROk (true, add_ev r (EvRead 2 RT_PIECE_MAX (rlen bs)))
        | None => ROk (true, add_ev r (EvRead 2 RT_PIECE_MAX (-1)))
        end
  | ESWhole _ _ => ROk (true, r)
  end).

Definition stream_file (fuel : nat) (name : list Z) (tr : list rt_ev) : rres (list rt_ev) :=
  if (rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name then ROk tr else
  if negb (fs_open 0%nat) then ROk (EvOpen 1 false :: tr) else
  if negb (fs_open 1%nat) then ROk (EvClose 1 :: EvOpen 2 false :: EvOpen 1 true :: tr) else
  rbind (run_init (ESFile 0 []) 2%nat (EvOpen 2 true :: EvOpen 1 true :: tr)) (fun r0 =>
  rbind (file_loop fuel r0 0 0 0%nat) (fun '(go, r1, total) =>
  rbind (if go then file_tail r1 total else ROk (false, r1)) (fun '(finished, r2) =>
  rbind (run_end r2 finished) (fun _ => ROk (EvClose 2 :: EvClose 1 :: r_tr r2))))).

End Loop.

(** ** 5. LLVMFuzzerTestOneInput: [ROk tr] is "returned 0", with the fs calls tr (newest first) *)
Definition rtl_entry (zo : zops) (fs : rt_fs) (fuel : nat) (inp : list Z) : rres (list rt_ev) :=
  let '(pl, rest) := plan_decode inp in
  if p_file pl then stream_file zo pl fs fuel rest []
  else rbind (oneshot zo pl rest) (fun _ => stream_mem zo pl fs fuel rest []).
