(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of                     (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(* BridgeW twin of                     (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IInv — group I (inflate): the loop invariant and the per-trip obligation.

           plan item 2.2, part C, group I.  Owned by the inflate group (agent pc-inflate).

    The lead's [IRelInfl.iw_rel] relates S5's loop state ([ubsan_halts.ZlibSpec.zmodel.InflateState.iw]: state + call +
    registers) to RT's ([UB.Spec.PngModel.Inflate.InfSt]).  A trip of S5's [InflateArms.dispatch] and a trip of RT's
    [Inflate.inf_step] are compared under [inv] = [icore] + [imode]:

    - [icore]: [iw_rel], plus the facts every arm needs and that hold for the whole of the
      harness's one uncompress call (windowBits 15, fresh state, no dictionary, the window
      never allocated inside the call, the C's unsigned counters never wrap);
    - [imode]: what the next trip needs, by RT mode (the decoding tables for the block
      modes, ranges of [length]/[offset]).

    [step_ok] is the obligation of one trip.  Only the outcomes a successful call can take
    are compared: an [InfCont] into any mode but BAD, and an [InfLeave] that returns
    [Z_STREAM_END].  That is enough because RT's [zr_inflate] is [Some] only at
    [Z_STREAM_END]: a BAD state always leaves with [Z_DATA_ERROR], every other [InfLeave]
    carries [q_ret = Z_OK], and every [InfRet] code differs from [Z_STREAM_END].

    The decoding tables are compared through [tview]: on every index a decode can form, S5's
    packed table is RT's [code_enc], and the entries have the shape [inflate_table] builds
    (bits within the root, one level of sub-tables, length codes at most 258). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** The flush both models are called with in the harness's uncompress call. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition FL : Z := ZIface.Z_NO_FLUSH.

(* ------------------------------------------------------------------------- *)
(* 1.  Decoding tables                                                       *)
(* ------------------------------------------------------------------------- *)

(** An RT table entry with byte-sized [op]/[bits] and a short [val], so that S5's packed
    form [code_enc] decodes back to it. *)
Definition code_rng (e : Base.Code) : Prop :=
  0 <= Base.c_op e < 256 /\ 0 <= Base.c_bits e < 256 /\ 0 <= Base.c_val e < 65536.

Inductive tkind : Set := KCodes | KLens | KDists.

(** Does a root entry point at a sub-table?  LEN tests [op && (op & 0xf0) == 0]
    ([inflate.c:1041]); DIST tests [(op & 0xf0) == 0] ([:1090]); CODELENS never follows
    one (a code-length table has no sub-tables). *)
Definition tsub (k : tkind) (op : Z) : bool :=
  match k with
  | KDists => Z.land op 240 =? 0
  | _ => negb (op =? 0) && (Z.land op 240 =? 0)
  end.

(** Entry facts by table kind, all true of [inflate_table]'s output (ops 0, 16..29, 64, 96,
    the links 1..15, and two invalid length slots with bit 64 set):
    - a length code is at most 258 with at most 5 extra bits, a distance code at most 32768
      with at most 13, and no distance entry has [op = 0] (so [inflate_fast] never writes past
      the output buffer and never reads past the 6 input bytes [in < last] guarantees);
    - every entry [inffast.c] chains on ([op & 16 = 0], [op & 64 = 0], and [op <> 0] for
      lengths) is one the slow path also treats as a link ([op & 0xf0 = 0]). *)
Definition tent (k : tkind) (e : Z) : Prop :=
  let op := ubsan_halts.ZlibSpec.zmodel.InflateState.code_op e in
  match k with
  | KCodes => True
  | KLens => (Z.land op 16 <> 0 -> Z.land op 15 <= 5 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.code_val e + 2 ^ Z.land
    op 15 <= 259)
             /\ (op <> 0 -> Z.land op 16 = 0 -> Z.land op 64 = 0 -> Z.land op 240 = 0)
  | KDists => op <> 0
              /\ (Z.land op 16 <> 0 ->
                    Z.land op 15 <= 13 /\ 1 <= ubsan_halts.ZlibSpec.zmodel.InflateState.code_val e /\
                      ubsan_halts.ZlibSpec.zmodel.InflateState.code_val e + 2 ^ Z.land op 15 <= 32769)
              /\ (Z.land op 16 = 0 -> Z.land op 64 = 0 -> Z.land op 240 = 0)
  end.

(** [f] is S5's table as a decode reads it ([ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p], indices relative to
    the table's base), [g] RT's ([UB.Spec.PngModel.Inflate.tbl_of st r]).  [root] is [lenbits]/[distbits]. *)
Definition tview (f : Z -> Z) (g : Z -> Base.Code) (root : Z) (k : tkind) : Prop :=
  1 <= root <= 15 /\
  forall x, 0 <= x < 2 ^ root ->
    f x = Base.code_enc (g x) /\ code_rng (g x) /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (f x) <= root /\ tent k (f x) /\
    (tsub k (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x)) = true ->
       ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (f x) = root /\ 1 <=
         ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x) /\ root +
         ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x) <= 15 /\
       forall y, 0 <= y < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x) ->
         let z := ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (f x) + y in
         f z = Base.code_enc (g z) /\ code_rng (g z) /\
         ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits (f z) <= 15 - root /\ tsub k
           (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f z)) = false /\ tent k (f z)).

(** The two tables of a Huffman block (LEN_ .. LIT). *)
Definition tviews_blk (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in let st := UB.Spec.PngModel.Inflate.q_st q in
  tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s))
    (UB.Spec.PngModel.Inflate.tbl_of st (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab st)))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s) KLens
  /\ tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode s))
    (UB.Spec.PngModel.Inflate.tbl_of st (UB.Spec.PngModel.Inflate.t_distcode (UB.Spec.PngModel.Inflate.s_tab st)))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits s) KDists.

(* ------------------------------------------------------------------------- *)
(* 2.  The invariant                                                         *)
(* ------------------------------------------------------------------------- *)

(**         (R2 B1): the header frame.  A zlib stream (wrap 5): past HEAD, no gzip flags and the Adler-32 at its
    start.  A gzip stream (wrap 6, inflateInit2 at windowBits 31): no header record ([head = Z_NULL]); the flags
    are inflateReset's -1 until the gzip FLAGS field is read, and from then on minigzip's (CM 8, FLG 0) with the
    CRC-32 at its start (HCRC resets it in the same trip).  The gzip part reads no mode, so a block arm keeps it as
    it stands.  [icore] spells the same formula out, so that the split tactics see its parts. *)
(* I3a stage 3 (pc-inflate           ): auto-detect (wrap 7) is zlib or gzip by the stream. Past HEAD a zlib stream
   has flags 0 and a gzip one has inflateReset's -1 or minigzip's 8, so at wrap 7 the flags pick the clause; at
   wrap 5 / 6 the clauses read as before. *)
Definition fclause (s : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state) : Prop :=
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s <> ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD ->
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 5 \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 7
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = 0)) ->
     ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = 0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s = 1)
  /\ ((ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 6 \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 7
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s <> 0)) ->
        ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s = 0 /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s
          <> -1 -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = 8 /\
          ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s = 0)).

(** A block arm keeps the frame: past HEAD, with wrap / head / flags / check unchanged. *)
Lemma fclause_keep : forall s s', fclause s -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s <>
  ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s ->
    fclause s'.
Proof.
  intros s s' [Hz Hg] Hh E1 E2 E3 E4. split.
  - intros _ Hw. rewrite E3, E4. apply Hz; [exact Hh | rewrite <- E1, <- E3; exact Hw].
  - intros Hw. rewrite E1, E3 in Hw. rewrite E2, E3, E4. exact (Hg Hw).
Qed.

(** I3a: the window's range, one atom (so that icore keeps its conjunct count). *)
Definition wb_rng (x : Z) : Prop := 0 <= x <= 15.

Definition icore (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in
    let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
  let st := UB.Spec.PngModel.Inflate.q_st q in let b := UB.Spec.PngModel.Inflate.q_br q in let o :=
    UB.Spec.PngModel.Inflate.q_ob q in
  iw_rel w q
  (* between trips nothing has set [ret]: only DONE and BAD do, and both leave *)
  /\ UB.Spec.PngModel.Inflate.q_ret q = Base.Z_OK
  (* the accumulator holds exactly [bits] bits, at most 39 ([NEEDBITS(32)] from 31), all of
     them read from input already consumed *)
  /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r <= 39 /\ 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold r < 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r <= 8 * ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r
  (* the input agrees at every nonnegative index (past its end both models read 0), and is bytes *)
  /\ (forall i, 0 <= i -> arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c) i = ZBitsIn.br_in b i /\ 0 <=
    ZBitsIn.br_in b i < 256)
  (* the output buffer agrees on its unwritten tail too (both start zeroed) *)
  /\ arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf c) (UB.Spec.PngModel.Inflate.o_buf o)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)
  (* the C's unsigned counters never wrap in the harness's call *)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r < 2 ^ 64 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r < rt_bud
  (* [out] is the entry          of [avail_out] until CHECK; nothing is counted out yet *)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c = 0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s
    = 0
  (* windowBits 15, no dictionary, [sane], the window never allocated inside the call *)
  (* I3a (pc-inflate           ): every harness window for raw (wrap 0, stage 2), zlib (wrap 5) and gzip (wrap 6):
     wbits 0 (set at HEAD) or the window. Stage 3 adds auto-detect (wrap 7). A raw stream never meets HEAD inside the
     lockstep ([imode] at HEAD asks wrap <> 0): its HEAD trip is taken before the lockstep starts. *)
  /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 0 \/ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 5
    \/ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 6 \/ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 7)
    /\ wb_rng (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits s)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict s = 0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane s =
    1
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize s = 0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave s = 0
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext s = 0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk
    s = None
  (* past the header: zlib or minigzip's gzip frame (       , R2 B1; [fclause] spelled out) *)
  /\ ((ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s <> ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD ->
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 5 \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 7
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = 0)) ->
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = 0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s
           = 1)
      /\ ((ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 6 \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s
        = 7 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s <> 0)) ->
            ubsan_halts.ZlibSpec.zmodel.InflateState.is_head s = 0 /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags
              s <> -1 -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = 8 /\
              ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s = 0)))
  (* RT's table memory holds packed-[code]-ranged entries *)
  /\ (forall i, code_rng (UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab st) i))
  (* RT's window and output buffer hold bytes (both start zeroed and only bytes are written):
     the Adler-32 fold at CHECK needs them *)
  /\ (forall i, 0 <= UB.Spec.PngModel.Inflate.w_win (UB.Spec.PngModel.Inflate.s_win st) i < 256)
  /\ (forall i, 0 <= UB.Spec.PngModel.Inflate.o_buf o i < 256).

(** Bytes stay bytes under RT's output writes. *)
Definition zbytes (a : Base.zarr) : Prop := forall i, 0 <= a i < 256.

Lemma zbytes_zset : forall a k v, zbytes a -> 0 <= v < 256 -> zbytes (Base.zset a k v).
Proof.
  intros a k v Ha Hv i. unfold Base.zset. destruct (Z.eqb i k); [exact Hv | apply Ha].
Qed.

Lemma zbytes_zcopy : forall n dst di src si, zbytes dst -> (forall i, si <= i -> 0 <= src i < 256) ->
  zbytes (UB.Spec.PngModel.Inflate.zcopy n dst di src si).
Proof.
  induction n as [|n IH]; intros dst di src si Hd Hs; cbn [UB.Spec.PngModel.Inflate.zcopy]; [exact Hd|].
  apply IH; [apply zbytes_zset; [exact Hd | apply Hs; lia] | intros i Hi; apply Hs; lia].
Qed.

Lemma zbytes_ob_copyn : forall n win o r, zbytes win -> zbytes (UB.Spec.PngModel.Inflate.o_buf o) ->
  zbytes (UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.ob_copyn n win o r)).
Proof.
  induction n as [|n IH]; intros win o r Hw Ho; cbn [UB.Spec.PngModel.Inflate.ob_copyn]; [exact Ho|].
  apply IH; [exact Hw|]. unfold UB.Spec.PngModel.Inflate.ob_write. cbn [UB.Spec.PngModel.Inflate.o_buf].
  apply zbytes_zset; [exact Ho|]. destruct r as [i|i]; cbn [UB.Spec.PngModel.Inflate.os_read]; [apply Hw | apply Ho].
Qed.

(** What the next trip needs, by RT mode.  These are the modes a trip of a successful call
    can end in (and the two entry-only modes TYPEDO and COPY_); any other mode is [False]. *)
Definition imode (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in
  match UB.Spec.PngModel.Inflate.q_mode q with
  | UB.Spec.PngModel.Inflate.M_DICTID | UB.Spec.PngModel.Inflate.M_TYPE | UB.Spec.PngModel.Inflate.M_TYPEDO |
    UB.Spec.PngModel.Inflate.M_STORED | UB.Spec.PngModel.Inflate.M_TABLE | UB.Spec.PngModel.Inflate.M_CHECK => True
  (*         (R2 B1): a gzip stream starts with an empty accumulator, and its bytes 2 and 3 are minigzip's CM 8 and
     FLG 0 (the magic is checked by HEAD itself) *)
  | UB.Spec.PngModel.Inflate.M_HEAD => ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s <> 0
                 /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 6 ->
                     ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
                       0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = -1
                     /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
                       w) + 2) = 8
                     /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
                       w) + 3) = 0)
                 (* I3a stage 3: at auto-detect the same facts, behind the magic *)
                 /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 7 ->
                     ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
                       0 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s = -1
                     /\ (arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                       (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
                       w)) = 31 ->
                         arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 1) = 139 ->
                         arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 2) = 8
                         /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                           (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 3) = 0))
  (* after the magic, the accumulator is empty and the next two input bytes are CM 8 and FLG 0 *)
  | UB.Spec.PngModel.Inflate.M_FLAGS => ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) = 0 /\ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 6 \/
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s = 7 /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s <>
    0))
                  /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) = 8
                  /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 1) = 0
  | UB.Spec.PngModel.Inflate.M_COPY_ | UB.Spec.PngModel.Inflate.M_COPY => 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_length s < 65536
  | UB.Spec.PngModel.Inflate.M_LEN_ | UB.Spec.PngModel.Inflate.M_LEN | UB.Spec.PngModel.Inflate.M_LIT => tviews_blk w q
  | UB.Spec.PngModel.Inflate.M_MATCH => tviews_blk w q /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.is_length s <=
    258 /\ 1 <= ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset s <= 32768
  | _ => False
  end.

Definition inv (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop := icore w
  q /\ imode w q.

(** The state a successful call leaves the loop in (DONE, after CHECK): what [inf_leave]
    needs to return RT's bytes and [Z_STREAM_END].  I3a stage 2 (pc-inflate           ): [ifin_out] is CHECK's
    accounting at zlib / gzip ([out] restarted at [left], [total_out] counted) OR no accounting at raw (CHECK skips
    it: [out] is still the entry         , [total_out] 0), so the leave may ask for the window. *)
Definition ifin_out (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) : Prop :=
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
  (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)
  \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c = 0).

Definition ifin (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
  iw_rel w q
  /\ ifin_out w
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r < 2 ^ 64.

(* ------------------------------------------------------------------------- *)
(* 3.  One trip                                                              *)
(* ------------------------------------------------------------------------- *)

(** The obligation of one trip (or of one arm, entered by fallthrough): S5's result [sr]
    against RT's [rr], on the outcomes a successful call can take; and a trip never
    returns [Z_STREAM_END] past the epilogue (the [InfRet] codes are NEED_DICT, MEM and
    STREAM_ERROR). *)
Definition step_ok (sr : ubsan_halts.ZlibSpec.zmodel.InflateState.ares unit) (rr : UB.Spec.PngModel.Inflate.InfStep) :
  Prop :=
  match rr with
  | UB.Spec.PngModel.Inflate.InfCont q' => UB.Spec.PngModel.Inflate.q_mode q' <> UB.Spec.PngModel.Inflate.M_BAD ->
    exists w', sr = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w' /\ inv w' q'
  | UB.Spec.PngModel.Inflate.InfLeave q' => UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_STREAM_END -> exists w', sr =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave w' /\ ifin w' q'
  | UB.Spec.PngModel.Inflate.InfRet _ rc => rc <> Base.Z_STREAM_END
  | UB.Spec.PngModel.Inflate.InfDead _ | UB.Spec.PngModel.Inflate.InfFuel => True
  end.

(** I3a stage 3 (pc-inflate           ): drop the frame clauses and the wrap's case list (the hypotheses that are
    a disjunction or an implication and read the wrap), and the boolean test results. Arithmetic side goals read
    none of them, and since auto-detect widened them they make lia's case split explode: run lia after this. *)
End RtBudS.
Ltac clear_wrapcl :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch A with context [ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap _] => clear H end
  | H : ?A -> ?B |- _ => lazymatch B with context [ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap _] => clear H end
  | H : _ \/ _ |- _ => lazymatch type of H with context [ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap _] => clear H
    end
  | H : (_ =? _) = _ |- _ => clear H
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
