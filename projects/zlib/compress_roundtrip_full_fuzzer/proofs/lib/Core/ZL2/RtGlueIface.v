(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueIface —       's glue interface: what each half delivers about the zlib calls, and the glue's
      statement (          ,           ;           s1).  r4, STATEMENTS ONLY, co-signed (at r3) by mmap-port
      (DH, the deflate half) and pc-inflate (IH, the inflate half), as J1 was.  r1 takes mmap-port's       
      amendments: (a) the states whole harness steps reach are ONE opaque predicate [dh_reach] of DH's own, so the
      glue never sees its content (J2's open-state invariant, widened by D1 / D3); (c) deflateEnd as it is.
      r2 (          ,                  ) changes two numbers, nothing else: IH3's K is at most 1022, not 1024 (the
      C counts a call that takes and gives no byte as a stall even when it answers Z_STREAM_END, which IH3 counts as
      progress, and a run of such calls can begin with the call that hands inflate a new piece, which IH3's [more]
      does not cover: so the harness's run is at most 1 + K + 1 and must stay at most RT_STALL_MAX = 1024); and
      RT_GLUE takes [rlen inp < 2 ^ 63] (whole-file mode: the driver refuses 2^29 bytes or more; the C counters are
      64-bit).
      r3 (          ,                  ): r2, with J1's erratum 1 (ZL2/J1FrameE1, pc-inflate, after g-residue's
             finding) read at the three places a flush point appears: DH_STEP's marker clause, [ictx] (iii) and IH4
      now say [J1FlushPoint1] (blocks decoded in place, inside B ++ T) where r2 said [J1FlushPoint].  Nothing else.
      r4 (          ,                  ): r3, with FS_LEN also saying that a regular file holds bytes ([bytes d]).
      Without it RT_GLUE is false: the harness hands each piece it reads to deflate unchanged, and DH says nothing
      about deflate on a value outside 0..255.  lps's file contents are lists of 8-bit bytes ([byte = bv 8]), so the
      new clause is discharged from the model.  DH and IH are r3's, unchanged.
      r5 (DRAFT by pc-inflate,           ,                  1; for           's review and freeze): r4, with the
      harness's feeding discipline [ifeed_ok] (each piece at most RT_PIECE_MAX bytes, handed only when the unread
      input is empty) appended as the LAST premise of IH2, IH3 and IH4.  Without it IH2 and IH3 are false in the model
      once enc passes 2^32 - 4 bytes: a session can pile one call's input past 2^32 - 4 bytes, and that call answers
      Z_STREAM_ERROR (IRealS.izc_ok), which IH2's code clause forbids and which moves nothing in IH3's [more] calls
      (                   s2).  IH4 stays true without it; it is added there too so that one proof covers all three.
      inflate_feed (RtLoop) only hands a piece when r_iin = [], and RtGlueFeed's LI invariant tracks r_iin as irun's
      unread input, so the consumers can supply it.  Nothing else changes.
      r6 (          ,           , after pc-inflate's        finding): r5, with IHC's two counter equations guarded by
      the codes the harness accepts (Z_OK, Z_BUF_ERROR, Z_STREAM_END).  zlib's inflate answers Z_NEED_DICT from its
      DICT state without updating total_in (inflate.c: RESTORE(), then return Z_NEED_DICT; the totals are updated only
      at inf_leave), and the model does the same, so r5's unguarded clause is false for a faithful inflate
      (pc-inflate's        a zlib header with the preset-dictionary flag answers Z_NEED_DICT having used 6 bytes,
      total_in still 0).  The harness never accepts Z_NEED_DICT, and IH2 says a harness session's codes are the
      accepted ones, so the glue keeps its counters.  The bounds clause is unchanged.  Nothing else changes.
      r7 (          ,           ,                 , after pc-inflate's        finding): r6, with DH_STEP's marker
      clause, ictx (iii) and IH4 reading [J1FlushPoint2] (ZL2.J1FrameE2) where r6 reads [J1FlushPoint1].
      J1FlushPoint1 lets the bits T after the decoded blocks hold a whole empty block and then the start of the next
      one, so a decoder fed up to such a point can output past it, and r6's IH4 is false for a faithful inflate
      (pc-inflate's        "A", a partial flush, "B", Z_FINISH).  J1FlushPoint2 asks T to be a prefix of the
      10-bit marker a partial flush writes, which is what deflate's flush points are.  Nothing else changes.
      r8 (          ,           , after pc-inflate's        finding): r7, with ictx (iii) also saying
      [(t <= length X)%nat], right after its J1FlushPoint2 conjunct.  Without it IH3 is false: take a frame with a
      sync flush after all its data and then Z_FINISH, n the end of the sync block and t = length X + 1, so that
      [firstn t X = X]; one call on the n bytes writes all of X without ending, so [length outs < t], and every later
      call with no new input waits for the next block header and moves nothing.  The one producer of (iii),
      RtGlueFeed's drain loop, already has the bound as a premise.  Nothing else changes.
      r9 (          ,           ,           s1(c) /        s2: the 64 inflate tops): ADDITIVE, r8's definitions are
      unchanged.  NEW: DH_LEN (while fewer than 2^32 bytes are fed, the stream written is at most 2^64 - 6 bytes;
                    's OBud potential gives it) and DH64 (DH with DH_LEN at the same dh_reach); IH2P / IH3P / IH4P
      (IH2 / IH3 / IH4 at a size class P of the stream, with the frame's data bound rlen X + RT_PIECE_MAX < 2^64,
      both appended after the last premise), at enc64 (rlen enc <= 2^64 - 6, the 64 tops' bound) and enclong (the
      long streams); IH64 (IH at enc64: the instance proves it from the 64 tops with no named premise) and IHL (the
      long streams: every-size file mode's named open premise until pc-inflate's route); RT_GLUE64, the glue's
      statement over DH64, IH64 and IHL, on inputs below 2^32 (the graded driver refuses 2^29 bytes or more:    
      cli.c l.175 under the target pin                   =29).  Memory mode needs no IHL: its stream is written from
      fewer than 2^32 bytes, so DH_LEN puts it in enc64.
      r10 (          ,           ,           s2 /        s1, pc-inflate's design): one appended conjunct and one
      appended premise, nothing else.  DH5's conclusion ends with [rlen c <= c_bound zo (rlen X)]: compress2 writes
      into a room of c_bound bytes, so the frame it returns is no longer (producers D5Compress2.dh5_of_rt and
      DhRt14b.dh14_5, unit-d).  IH6 takes the same bound as its last premise: a J1 frame may carry any number of empty
      stored blocks, so without it IH6 quantified frames above 4 GiB that the harness never builds, and uncompress2's
      one inflate call does not cover them.  oneshot_glue hands DH5's bound to IH6.  Every input X stays in RT_GLUE.

    Over ZL2.RtLoop's model of the harness and J1 (ZL2.J1Frame, frozen 7edc0ed7, Required from live).
    - DH: deflate's facts, for a [zops] instance, about the harness's steps (see [dstep_only]), over [dh_reach]:
      DH_INIT the start; DH_STEP (D4a + D4d, with D1 + D2 + D4b + D6 at the end and D4c at a flush) a step ends, a
      break lands in [dh_reach], a partial / sync / full break is a J1 flush point of the stream so far, and the
      finish step wrote a J1 frame; DH_CNT the counters; DH_END deflateEnd mid-step; DH5 (D5) compress2.
    - IH: inflate's facts about sessions on a prefix of a J1 frame ([irun], Z1's shape).  IH1 (I1) init; IH2 (I2, I3,
      I4a-c) Z1 at every window, format, flush and handle; IH3 (I5) progress, K <= 1022; IH4 (I5) the drain bound;
      IHC the call shape and the counters; IH6 (I8) uncompress2; IH7 inflateEnd.
    - FS_LEN: every file holds bytes and is shorter than 2^63 bytes (Linux's s_maxbytes).  lps (   ) has no such
      length bound and its file offset wraps at 2^64, which makes the halts rows false without it (note        s0).
    - RT_GLUE: with DH, IH and FS_LEN, LLVMFuzzerTestOneInput returns 0 on every input shorter than 2^63 bytes.

    Counters are the C fields' values: unsigned 64-bit, so they are stated modulo 2^64.  PARAMETER ORDER AND CLAUSE
    ORDER ARE LOAD-BEARING once co-signed; later clauses are appended after the clause they extend. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.J1FrameE2 Core.ZL2.RtLoop.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Settings in J1's terms *)

Definition bytes (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Definition j1f_of (fmt : Z) : j1_fmt := if fmt =? 1 then J1Raw else if fmt =? 2 then J1Gzip else J1Zlib.

(** The inflate windows the harness's decoder picks for a stream deflateInit2(j1_wbits f w) writes. *)
Definition rt_iwb_ok (f : j1_fmt) (w iwb : Z) : Prop :=
  match f with
  | J1Zlib => iwb = 0 \/ (j1_weff w <= iwb <= 15) \/ iwb = 32 \/ (32 + j1_weff w <= iwb <= 47)
  | J1Gzip => iwb = 16 \/ (16 + w <= iwb <= 31) \/ iwb = 32 \/ (32 + w <= iwb <= 47)
  | J1Raw => -15 <= iwb <= - w
  end.

Definition harness_set (s : rt_settings) : Prop :=
  -1 <= s_level s <= 9 /\ 0 <= s_strategy s <= 4 /\ 0 <= s_format s <= 2
  /\ j1_window_ok (j1f_of (s_format s)) (s_window s)
  /\ s_wbits s = j1_wbits (j1f_of (s_format s)) (s_window s)
  /\ 1 <= s_mem s <= 9
  /\ rt_iwb_ok (j1f_of (s_format s)) (s_window s) (s_iwbits s).

(** G2 (          's): the decoder only picks such settings. *)
Definition G2_settings : Prop := forall c, harness_set (fst (settings_decode c)).

(** ** 2. The deflate half (mmap-port) *)

Definition dinit_of (zo : zops) (s : rt_settings) : Z * DS zo :=
  d_init zo (s_level s) (s_wbits s) (s_mem s) (s_strategy s).

(** One harness step's calls, without inflate: deflate_step's loop with its code check and stall guard, up to its
    exit.  [DXEnd]: Z_STREAM_END.  [DXBreak]: not finish, the unread input empty, the room not filled (the C's break,
    l.521).  inflate_feed between the calls does not touch deflate's state, so the harness's deflate calls are
    exactly these. *)
Fixpoint dstep_only (zo : zops) (fuel : nat) (s : DS zo) (din : list Z) (fl room stall : Z)
    : rres (dexit * DS zo * list Z) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      match d_call zo s din room fl with
      | (ret, s1, used, made) =>
          rbind (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code) (fun _ =>
          let din1 := skipn (Z.to_nat used) din in
          if ret =? RZ_STREAM_END then ROk (DXEnd, s1, made)
          else if negb (fl =? RZ_FINISH) && is_nil din1 && negb (rlen made =? room) then ROk (DXBreak, s1, made)
          else
            let moved := negb (rlen made =? 0) || negb (used =? 0) in
            let stall' := if moved then 0 else stall + 1 in
            if RT_STALL_MAX <? stall' then RAb A20_d_stall
            else rbind (dstep_only zo fuel' s1 din1 fl room stall') (fun '(x, s2, more) => ROk (x, s2, made ++ more)))
      end
  end.

(** A harness step: (piece, room before rt_deflate_room, flush). *)
Definition harness_dstep (p : list Z) (room fl : Z) : Prop :=
  bytes p /\ 1 <= room <= RT_PIECE_MAX
  /\ ((In fl [RZ_NO_FLUSH; RZ_PARTIAL_FLUSH; RZ_SYNC_FLUSH; RZ_FULL_FLUSH; RZ_BLOCK] /\ 1 <= rlen p <= RT_PIECE_MAX)
      \/ (fl = RZ_FINISH /\ rlen p <= RT_PIECE_MAX)).

Definition is_marker (fl : Z) : Prop := fl = RZ_PARTIAL_FLUSH \/ fl = RZ_SYNC_FLUSH \/ fl = RZ_FULL_FLUSH.

(** [dh_reach st s fed out]: s is a state whole harness steps reach from deflateInit2 at st, having taken the bytes
    fed and written the bytes out.  Its content is DH's (amendment (a)). *)
Definition DH_REACH (zo : zops) : Type := rt_settings -> DS zo -> list Z -> list Z -> Prop.

(** DH_INIT: deflateInit2 accepts every harness setting, in [dh_reach] with nothing fed or written. *)
Definition DH_INIT (zo : zops) (dh_reach : DH_REACH zo) : Prop :=
  forall st, harness_set st -> exists s0, dinit_of zo st = (RZ_OK, s0) /\ dh_reach st s0 [] [].

(** DH_STEP (D4a + D4d; D4c at a marker break; D1 + D2 + D4b + D6 at the finish step): from [dh_reach], a harness
    step ends (every code allowed, the model never declines, no 1,025 calls in a row move nothing).  A break lands in
    [dh_reach]; a marker's break is a J1 flush point of the stream so far; the finish step (its only exit is
    Z_STREAM_END) wrote a J1 frame of all the bytes fed, deflateEnd then answers Z_OK, and the counters are the
    lengths. *)
Definition DH_STEP (zo : zops) (dh_reach : DH_REACH zo) : Prop :=
  forall st s fed out p room fl,
    harness_set st -> dh_reach st s fed out -> harness_dstep p room fl ->
    exists fuel x s' o,
      dstep_only zo fuel s p fl (droom fl room) 0 = ROk (x, s', o)
      /\ (x = DXBreak ->
            dh_reach st s' (fed ++ p) (out ++ o)
            /\ (is_marker fl -> J1FlushPoint2 (j1f_of (s_format st)) (out ++ o) (length (out ++ o)) (fed ++ p)))
      /\ (x = DXEnd ->
            J1Frame (j1f_of (s_format st)) (s_window st) (out ++ o) (fed ++ p)
            /\ d_end zo s' = RZ_OK
            /\ d_tin zo s' = rlen (fed ++ p) mod 2 ^ 64 /\ d_tout zo s' = rlen (out ++ o) mod 2 ^ 64).

(** DH_CNT: at a [dh_reach] state the counters are the lengths. *)
Definition DH_CNT (zo : zops) (dh_reach : DH_REACH zo) : Prop :=
  forall st s fed out, dh_reach st s fed out -> d_tin zo s = rlen fed mod 2 ^ 64 /\ d_tout zo s = rlen out mod 2 ^ 64.

(** Any state harness-shaped calls reach: a STOP can come after any call, mid-step. *)
Inductive dreach (zo : zops) (s0 : DS zo) : DS zo -> Prop :=
| DR0 : dreach zo s0 s0
| DRs : forall s inb room fl ret s' used out,
    dreach zo s0 s -> bytes inb -> 1 <= room <= RT_PIECE_MAX -> In fl [0; 1; 2; 3; 4; 5] ->
    d_call zo s inb room fl = (ret, s', used, out) -> dreach zo s0 s'.

(** DH_END (amendment (c): on S5, deflateStateCheck passes and status is BUSY or not): deflateEnd at any reachable
    state answers Z_OK or Z_DATA_ERROR. *)
Definition DH_END (zo : zops) : Prop :=
  forall st s0 s, harness_set st -> dinit_of zo st = (RZ_OK, s0) -> dreach zo s0 s ->
    d_end zo s = RZ_OK \/ d_end zo s = RZ_DATA_ERROR.

(** DH5 (D5): compress2 at the harness's levels, up to RT_INPUT_CAP, the empty data included. *)
Definition DH5 (zo : zops) : Prop :=
  forall X level, bytes X -> -1 <= level <= 9 -> rlen X <= RT_INPUT_CAP ->
    exists c, c_compress2 zo X (c_bound zo (rlen X)) level = (RZ_OK, c) /\ J1Frame J1Zlib 15 c X
      /\ rlen c <= c_bound zo (rlen X).

Definition DH (zo : zops) : Prop :=
  (exists dh_reach : DH_REACH zo, DH_INIT zo dh_reach /\ DH_STEP zo dh_reach /\ DH_CNT zo dh_reach)
  /\ DH_END zo /\ DH5 zo.

(** r9: DH_LEN: after any harness step from a [dh_reach] state, with fewer than 2^32 bytes fed in all, the stream
    written so far is at most 2^64 - 6 bytes (the 64 inflate tops' bound on a stream).                's OBud
    potential gives it at the instance (obc_bound: total_out + room + 2^17 < 2^64 at every call while fewer than
    2^32 bytes are fed; a call writes at most its room). *)
Definition DH_LEN (zo : zops) (dh_reach : DH_REACH zo) : Prop :=
  forall st s fed out p room fl fuel x s' o,
    harness_set st -> dh_reach st s fed out -> harness_dstep p room fl -> rlen (fed ++ p) < 2 ^ 32 ->
    dstep_only zo fuel s p fl (droom fl room) 0 = ROk (x, s', o) ->
    rlen (out ++ o) <= 2 ^ 64 - 6.

(** r9: DH with DH_LEN at the same [dh_reach] *)
Definition DH64 (zo : zops) : Prop :=
  (exists dh_reach : DH_REACH zo,
     DH_INIT zo dh_reach /\ DH_STEP zo dh_reach /\ DH_CNT zo dh_reach /\ DH_LEN zo dh_reach)
  /\ DH_END zo /\ DH5 zo.

(** ** 3. The inflate half (pc-inflate) *)

(** One inflate call: new bytes put after the unread input, the room, the flush (Z1's [ziop] with the flush). *)
Record iop : Type := mkIop { io_extra : list Z; io_ao : Z; io_fl : Z }.

(** The session: the last state, the unread input, each call's (code, bytes taken, bytes given), the output. *)
Fixpoint irun (zo : zops) (s : IS zo) (u : list Z) (ops : list iop) : IS zo * list Z * list (Z * Z * Z) * list Z :=
  match ops with
  | [] => (s, u, [], [])
  | o :: ops' =>
      let inb := u ++ io_extra o in
      match i_call zo s inb (io_ao o) (io_fl o) with
      | (rc, s1, used, outb) =>
          match irun zo s1 (skipn (Z.to_nat used) inb) ops' with
          | (s2, u2, obs, outs) => (s2, u2, (rc, used, rlen outb) :: obs, outb ++ outs)
          end
      end
  end.

Definition ifed (ops : list iop) : list Z := concat (map io_extra ops).
Definition harness_iop (o : iop) : Prop :=
  bytes (io_extra o) /\ 1 <= io_ao o <= RT_PIECE_MAX
  /\ In (io_fl o) [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES; RZ_FINISH].

(** r5: the harness's feeding discipline (inflate_feed, RtLoop): a piece has at most RT_PIECE_MAX bytes, and inflate
    is handed a new piece only when the unread input is empty, so no call's input passes RT_PIECE_MAX bytes. *)
Definition ifeed_ok (zo : zops) (s0 : IS zo) (ops : list iop) : Prop :=
  Forall (fun o => rlen (io_extra o) <= RT_PIECE_MAX) ops
  /\ (forall ops1 o ops2, ops = ops1 ++ o :: ops2 -> io_extra o <> [] ->
        snd (fst (fst (irun zo s0 [] ops1))) = []).
Definition obs_code (o : Z * Z * Z) : Z := let '(c, _, _) := o in c.
Definition obs_moved (o : Z * Z * Z) : bool :=
  let '(c, used, nout) := o in negb (used =? 0) || negb (nout =? 0) || (c =? RZ_STREAM_END).

Inductive ireach (zo : zops) (s0 : IS zo) : IS zo -> Prop :=
| IR0 : ireach zo s0 s0
| IRs : forall s inb ao fl ret s' used out,
    ireach zo s0 s -> bytes inb -> 1 <= ao <= RT_PIECE_MAX -> In fl [0; 2; 4; 5; 6] ->
    i_call zo s inb ao fl = (ret, s', used, out) -> ireach zo s0 s'.

(** IH1 (I1) *)
Definition IH1 (zo : zops) : Prop :=
  forall f w iwb, j1_window_ok f w -> rt_iwb_ok f w iwb -> fst (i_init zo iwb) = RZ_OK.

(** IH2 (I2, I3, I4a-c): Z1 at every window, format, flush and handle.  No bound on the length of enc. *)
Definition IH2 (zo : zops) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs,
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ifeed_ok zo s0 ops ->
    Forall (fun c => c = RZ_OK \/ c = RZ_BUF_ERROR \/ c = RZ_STREAM_END) (map obs_code obs)
    /\ (exists y, outs ++ y = X)
    /\ (In RZ_STREAM_END (map obs_code obs) -> outs = X /\ u = [] /\ ifed ops = enc).

(** The harness's three calling contexts: (i) unread input left; (ii) all of enc fed; (iii) exactly a flush point's
    stream bytes fed, with less output than its data bytes (the flush point's data bytes being a prefix of X). *)
Definition ictx (f : j1_fmt) (enc X : list Z) (ops : list iop) (u outs : list Z) : Prop :=
  u <> []
  \/ ifed ops = enc
  \/ (exists t n, J1FlushPoint2 f enc n (firstn t X) /\ (t <= length X)%nat /\ ifed ops = firstn n enc
                  /\ (length outs < t)%nat).

(** IH3 (I5, progress): in those contexts, K + 1 more calls with no new input include one that takes or gives a
    byte, or answers Z_STREAM_END. *)
Definition IH3 (zo : zops) (K : nat) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs more s' u' obs' outs',
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ~ In RZ_STREAM_END (map obs_code obs) ->
    ictx f enc X ops u outs ->
    length more = S K -> Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    irun zo s u more = (s', u', obs', outs') -> ifeed_ok zo s0 ops ->
    existsb obs_moved obs' = true.

(** IH4 (I5, the drain bound): fed exactly a flush point's stream bytes, the output is at most its data bytes. *)
Definition IH4 (zo : zops) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs t n,
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> J1FlushPoint2 f enc n (firstn t X) -> ifed ops = firstn n enc ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ifeed_ok zo s0 ops -> (length outs <= t)%nat.

(** IHC: a call takes at most its input and gives at most its room; the counters start at 0 and, on every code
    the harness accepts, count (r6). *)
Definition IHC (zo : zops) : Prop :=
  (forall f w iwb s0, j1_window_ok f w -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
     i_tin zo s0 = 0 /\ i_tout zo s0 = 0)
  /\ (forall f w iwb s0 s inb ao fl ret s' used out,
        j1_window_ok f w -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) -> ireach zo s0 s ->
        bytes inb -> 1 <= ao <= RT_PIECE_MAX -> In fl [0; 2; 4; 5; 6] ->
        i_call zo s inb ao fl = (ret, s', used, out) ->
        0 <= used <= rlen inb /\ bytes out /\ rlen out <= ao
        /\ ((ret = RZ_OK \/ ret = RZ_BUF_ERROR \/ ret = RZ_STREAM_END) ->
            i_tin zo s' = (i_tin zo s + used) mod 2 ^ 64 /\ i_tout zo s' = (i_tout zo s + rlen out) mod 2 ^ 64)).

(** IH6 (I8): uncompress2 into exactly the data's size, the empty data included. *)
Definition IH6 (zo : zops) : Prop :=
  forall c X, J1Frame J1Zlib 15 c X -> rlen X <= RT_INPUT_CAP -> rlen c <= c_bound zo (rlen X) ->
    c_uncompress2 zo c (rlen X) = (RZ_OK, X, rlen c).

(** IH7: inflateEnd *)
Definition IH7 (zo : zops) : Prop :=
  forall f w iwb s0 s, j1_window_ok f w -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) -> ireach zo s0 s ->
    i_end zo s = RZ_OK.

Definition IH (zo : zops) : Prop :=
  IH1 zo /\ IH2 zo /\ (exists K, (K <= 1022)%nat /\ IH3 zo K) /\ IH4 zo /\ IHC zo /\ IH6 zo /\ IH7 zo.

(** r9: the inflate facts at a size class [P] of the stream.  IH2P / IH3P / IH4P are IH2 / IH3 / IH4 with two
    premises appended after their last one: [P enc], and the frame's data bound [rlen X + RT_PIECE_MAX < 2 ^ 64]
    (the 64 tops' [zlength x + zf_ao o < 2 ^ 64] at [zf_ao o <= RT_PIECE_MAX]).  The 64 tops give them at [enc64];
    the long streams [enclong] are every-size file mode's named open premise. *)
Definition enc64 (enc : list Z) : Prop := rlen enc <= 2 ^ 64 - 6.
Definition enclong (enc : list Z) : Prop := 2 ^ 64 - 6 < rlen enc.

Definition IH2P (P : list Z -> Prop) (zo : zops) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs,
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ifeed_ok zo s0 ops ->
    P enc -> rlen X + RT_PIECE_MAX < 2 ^ 64 ->
    Forall (fun c => c = RZ_OK \/ c = RZ_BUF_ERROR \/ c = RZ_STREAM_END) (map obs_code obs)
    /\ (exists y, outs ++ y = X)
    /\ (In RZ_STREAM_END (map obs_code obs) -> outs = X /\ u = [] /\ ifed ops = enc).

Definition IH3P (P : list Z -> Prop) (zo : zops) (K : nat) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs more s' u' obs' outs',
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> (exists rest, ifed ops ++ rest = enc) ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ~ In RZ_STREAM_END (map obs_code obs) ->
    ictx f enc X ops u outs ->
    length more = S K -> Forall (fun o => io_extra o = [] /\ harness_iop o) more ->
    irun zo s u more = (s', u', obs', outs') -> ifeed_ok zo s0 ops ->
    P enc -> rlen X + RT_PIECE_MAX < 2 ^ 64 ->
    existsb obs_moved obs' = true.

Definition IH4P (P : list Z -> Prop) (zo : zops) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs t n,
    J1Frame f w enc X -> rt_iwb_ok f w iwb -> i_init zo iwb = (RZ_OK, s0) ->
    Forall harness_iop ops -> J1FlushPoint2 f enc n (firstn t X) -> ifed ops = firstn n enc ->
    irun zo s0 [] ops = (s, u, obs, outs) -> ifeed_ok zo s0 ops ->
    P enc -> rlen X + RT_PIECE_MAX < 2 ^ 64 ->
    (length outs <= t)%nat.

(** r9: IH at the 64 tops' class: the instance proves it from them, with no named premise *)
Definition IH64 (zo : zops) : Prop :=
  IH1 zo /\ IH2P enc64 zo /\ (exists K, (K <= 1022)%nat /\ IH3P enc64 zo K) /\ IH4P enc64 zo /\ IHC zo
  /\ IH6 zo /\ IH7 zo.

(** r9: the long streams: every-size file mode's named open premise (          s1, pc-inflate's route) *)
Definition IHL (zo : zops) : Prop :=
  IH2P enclong zo /\ (exists K, (K <= 1022)%nat /\ IH3P enclong zo K) /\ IH4P enclong zo.

(** ** 4. The file-size premise and the glue's statement *)

Definition FS_LEN (fs : rt_fs) : Prop :=
  match fs_file fs with RFReg d => bytes d /\ rlen d < 2 ^ 63 | _ => True end.

Definition RT_GLUE : Prop :=
  forall zo : zops, DH zo -> IH zo ->
  forall fs : rt_fs, FS_LEN fs ->
  forall inp, bytes inp -> rlen inp < 2 ^ 63 -> exists fuel tr, rtl_entry zo fs fuel inp = ROk tr.

(** r9: the glue's statement at the 64 inflate tops: DH64 and IH64 from the instance, IHL the named long-stream
    premise (file mode only), and the fuzz input below 2^32 (the graded driver refuses 2^29 bytes or more). *)
Definition RT_GLUE64 : Prop :=
  forall zo : zops, DH64 zo -> IH64 zo -> IHL zo ->
  forall fs : rt_fs, FS_LEN fs ->
  forall inp, bytes inp -> rlen inp < 2 ^ 32 -> exists fuel tr, rtl_entry zo fs fuel inp = ROk tr.
