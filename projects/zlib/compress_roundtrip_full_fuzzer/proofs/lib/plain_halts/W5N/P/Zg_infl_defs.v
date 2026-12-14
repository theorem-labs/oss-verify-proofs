(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                      md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                      md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* w5-carry r2 (unit-d): P/Zg_infl_defs.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Z_infl_c_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zn_head0_pure.   (* [N4] hd_len0, qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZProg asan_agrees.Z.ZIface asan_agrees.Z.InflateState asan_agrees.Z.InflateArms asan_agrees.Z.Inflate asan_agrees.Z.RefInflateSafeD asan_agrees.Z.RefInflateSafeTY asan_agrees.Z.RefInflateArmLib asan_agrees.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** [N6] gzip and auto-detect: a gzip header's flags as inflate.c keeps them (state->flags = the header's first two
    bytes: CM 8 in the low byte, no reserved FLG bit), the flags of a stream past its header (FL0: 0 for zlib, a gzip
    header's for gzip), and the wraps of zlib (5), gzip (6) and auto-detect (7) *)
Definition GZF (f : Z) : Prop := 0 < f < 65536 /\ Z.land f 255 = 8 /\ Z.land f 57344 = 0.
Definition GZS (f k : Z) : Prop := GZF f /\ 0 <= k < 2^32.   (* [N6] the check of a gzip stream is a crc32 value *)
Definition FL0 (f k : Z) : Prop := f = 0 \/ GZS f k.
Definition WRAPOK (v : Z) : Prop := v = 5 \/ v = 6 \/ v = 7.
(* [N6] a new check value in range keeps FL0 (a zlib stream's adler32 resets, a gzip stream's crc32 updates) *)
Lemma FL0_check : forall f k k', FL0 f k -> 0 <= k' < 2^32 -> FL0 f k'.
Proof. intros f k k' [E|(G & _)] R; [left; exact E| right; split; [exact G| exact R]]. Qed.
(** [N7] raw (inflateInit2_ windowBits -15..-9, wrap 0): HEAD at wrap 0 goes straight to TYPEDO, so the flags stay -1
    for the whole stream (pc-inflate's ZG: WFL w f = (W567 w /\ f <> -1) \/ (w = 0 /\ f = -1)). WRAPR: the wraps of
    PATG, raw's 0 with zlib / gzip / auto-detect's (PATG0 and PATGz keep 5..7 / 6..7) *)
Definition FLW (w f k : Z) : Prop := FL0 f k \/ (w = 0 /\ f = -1).
Definition WRAPR (v : Z) : Prop := v = 0 \/ WRAPOK v.
Lemma FLW_check : forall w f k k', FLW w f k -> 0 <= k' < 2^32 -> FLW w f k'.
Proof. intros w f k k' [H|H] R; [left; exact (FL0_check f k k' H R)| right; exact H]. Qed.
Lemma FL0_FLW : forall w f k, FL0 f k -> FLW w f k.
Proof. intros w f k H. left. exact H. Qed.

Definition PATG (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  WRAPR (is_wrap s) /\ is_wbits s = ix_wb X /\ is_head s = 0   (* [N4] was is_wbits s = 15; [N6] was is_wrap s = 5; [N7] WRAPR *)
  /\ (FLW (is_wrap s) (is_flags s) (is_check s)   (* [N7] FLW, was FL0 *)
      \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ ~ (FLAGS <= is_mode s <= HCRC)
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w.

(* [N4] the wbits link from PATG, for the window-frame side conditions (Z_infl_defs.iwsz_fix) *)
Lemma PATG_wb : forall X w, PATG X w -> is_wbits (w_s w) = ix_wb X.
Proof. intros X w H. exact (proj1 (proj2 H)). Qed.
Ltac iwsz_from_pat ::=
  match goal with
  | P : PATI ?X (mkW ?s _ _) |- context [iwsz ?s] =>
      let E := fresh "EWB" in pose proof (PATI_wb X _ P) as E; cbn [w_s] in E
  | P : PATG ?X (mkW ?s _ _) |- context [iwsz ?s] =>
      let E := fresh "EWB" in pose proof (PATG_wb X _ P) as E; cbn [w_s] in E
  end.

(** [N4] the header window 0 (inflateInit2_ with windowBits 0). PATG0: a call that starts before its zlib header with
    wbits 0, or a stream whose header failed with wbits 0 or with the header's own 16..23. No window, no output yet,
    flags -1. The call's window bits ix_wb X are the header's own (Zn_head0_pure.hd_len0, read off the model's
    NEEDBITS), so the header's wbits := len lands in PATG. LINV is the loop's invariant: PATG or PATG0. *)
Definition HDR0 (X : ictx) (w : iw) : Prop :=
  match NEEDBITS 16 w with ARun _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5N.P.Zn_head0_pure.hd_len0 w = ix_wb X | _ => True end.

Definition PATG0 (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  WRAPOK (is_wrap s) /\ is_head s = 0 /\ is_flags s = -1 /\ ir_put r = 0 /\ ir_out r = ir_left r   (* [N4b] was is_wrap s = 5 *)
  /\ is_window_blk s = None /\ ix_hasw X = false /\ is_wsize s = 0
  /\ ((is_mode s = HEAD /\ is_wbits s = 0 /\ HDR0 X w) \/ (is_mode s = BAD /\ (is_wbits s = 0 \/ 16 <= is_wbits s <= 23)))
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w.

(** [N6] PATGz: a gzip stream inside its header (FLAGS..HCRC), or failed there (BAD). wrap 6 or 7 (inflate.c takes the
    gzip branch only with wrap & 2), no gz_header, no output yet, the check a crc32 value; the flags are the header's
    (GZF) past FLAGS, anything at FLAGS (the arm sets them first) and at BAD (FLAGS fails after setting them) *)
Definition PATGz (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  (is_wrap s = 6 \/ is_wrap s = 7) /\ is_wbits s = ix_wb X /\ is_head s = 0
  /\ ((FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
  /\ (is_mode s = FLAGS \/ is_mode s = BAD \/ GZF (is_flags s))
  /\ 0 <= is_check s < 2^32
  /\ ir_put r = 0 /\ ir_out r = ir_left r
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w
  (* [N6] at FLAGS the bit count is 0 or 8 (HEAD's INITBITS, or a NEEDBITS 16 that ran out after one byte), so
     FLAGS's NEEDBITS 16 ends at exactly 16 bits and the flags word (hold) is below 2^16 (GZF) *)
  /\ (is_mode s = FLAGS -> ir_bits r = 0 \/ ir_bits r = 8).

(** [N6] the loop's invariant: PATG, the header window 0's PATG0, or a gzip header's PATGz *)
Definition LINV (X : ictx) (w : iw) : Prop := PATG X w \/ PATG0 X w \/ PATGz X w.

(** what the leave reads of LINV: PATG's shape with the wbits link guarded by the window, and the window size bound *)
Lemma LINV_leave : forall X w, ix_ok X -> WINV w -> LINV X w ->
  let s := w_s w in let r := w_r w in
  WRAPR (is_wrap s) /\ (is_window_blk s <> None -> is_wbits s = ix_wb X) /\ is_head s = 0   (* [N6] WRAPOK, FL0; [N7] WRAPR, FLW *)
  /\ (FLW (is_wrap s) (is_flags s) (is_check s)
      \/ ((is_flags s = -1 \/ (FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
          /\ (is_mode s = HEAD \/ is_mode s = BAD \/ (FLAGS <= is_mode s <= HCRC)) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ (~ (FLAGS <= is_mode s <= HCRC) \/ ir_put r = 0)   (* [N6] a gzip header leaves with no output *)
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w
  /\ 0 <= is_wsize s <= 32768.
Proof.
  intros X [s c r] XO HW [HP|[HP|HP]]; cbv zeta; cbn [w_s w_c w_r] in *.
  - pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    pose proof HW as (HCORE & _). cbn [w_s] in HCORE.
    assert (RWS : 0 <= is_wsize s <= 32768).
    { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
      pose proof (xo_wb _ XO) as XWB0. rewrite (C3 NE), Pwb, shl32_1_pow by lia. pose proof (pow_wb_range _ XWB0). lia. }
    split; [exact Pw|]. split; [intros _; exact Pwb|]. split; [exact Phd|].
    split. { destruct Pfl as [F|(F1 & F2 & F3 & F4)]; [left; exact F| right].
             split; [left; exact F1|]. split; [destruct F2 as [E|E]; [left| right; left]; exact E|]. split; assumption. }
    split; [left; exact Pgz|].
    split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY| exact RWS].
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    split; [right; exact P1|]. split; [intros NE; exfalso; exact (NE P6)|]. split; [exact P2|].   (* [N4b]; [N7] WRAPR *)
    split. { right. split; [left; exact P3|]. split; [destruct P9 as [(M & _)|(M & _)]; [left| right; left]; exact M|]. split; assumption. }
    split. { left. destruct P9 as [(M & _)|(M & _)]; rewrite M; unfold HEAD, BAD, FLAGS, HCRC; lia. }
    split; [intros NE; exfalso; exact (NE P6)|].
    split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY| rewrite P8; lia].
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & _). cbn [w_s w_c w_r] in *.
    pose proof HW as (HCORE & _). cbn [w_s] in HCORE.
    assert (RWS : 0 <= is_wsize s <= 32768).
    { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
      pose proof (xo_wb _ XO) as XWB0. rewrite (C3 NE), P2, shl32_1_pow by lia. pose proof (pow_wb_range _ XWB0). lia. }
    split; [unfold WRAPR, WRAPOK; lia|]. split; [intros _; exact P2|]. split; [exact P3|].
    split. { right. split; [destruct P4 as [M|M]; [right; left| right; right]; exact M|].
             split; [destruct P4 as [M|M]; [right; right| right; left]; exact M|]. split; assumption. }
    split; [right; exact P7|].
    split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY| exact RWS].
Qed.

Lemma LINV_of_PATG : forall X w, PATG X w -> LINV X w.
Proof. intros X w H. left. exact H. Qed.

(** PATG after a zlib header read at the header window 0: the header's len is the call's window bits *)
Lemma PATG_of_PATG0 : forall X s c r s' c' r', PATG0 X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = ix_wb X -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW))
    E1 E2 E3 E4 NG E6 E7 E8 E9 E10 E11 E12 HN HI.
  unfold PATG, OBYT. cbn [w_s w_c w_r] in *.
  split; [rewrite E1; right; exact P1|]. split; [exact E2|]. split; [rewrite E3; exact P2|]. split; [left; left; left; exact E4|].   (* [N4b]; [N7] *)
  split; [exact NG|]. split; [rewrite E6, P6; intros NE; exfalso; apply NE; reflexivity|].
  split; [rewrite E7; exact Pin|]. split; [exact Pin1|]. split; [rewrite E8; exact Pout|]. split; [exact Pout1|].
  split; [exact HI|].
  split; [rewrite E9, P4; intros i Hi; lia|]. split; [rewrite E10; exact POW|].
  split; [rewrite E9, E11, E12, P4, P5; lia|]. split; [exact HN|].
  rewrite P7. intros E; discriminate E.
Qed.

(** PATG0 after a failed header (BAD): wbits 0, or the header's len above 15 *)
Lemma PATG0_bad : forall X s c r s' c' r', PATG0 X (mkW s c r) ->
  is_wrap s' = is_wrap s -> (is_wbits s' = 0 \/ 16 <= is_wbits s' <= 23) -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s -> is_wsize s' = is_wsize s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> PATG0 X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW))
    E1 EW E3 E4 EM E6 E7 E8 E9 E10 E11 E12 E13 HI.
  unfold PATG0, OBYT. cbn [w_s w_c w_r] in *.
  split; [rewrite E1; exact P1|]. split; [rewrite E3; exact P2|]. split; [rewrite E4; exact P3|].
  split; [rewrite E10; exact P4|]. split; [rewrite E12, E13; exact P5|]. split; [rewrite E6; exact P6|]. split; [exact P7|].
  split; [rewrite E7; exact P8|]. split; [right; split; [exact EM| exact EW]|].
  split; [rewrite E8; exact Pin|]. split; [exact Pin1|]. split; [rewrite E9; exact Pout|]. split; [exact Pout1|].
  split; [exact HI|].
  split; [rewrite E10, P4; intros i Hi; lia|]. split; [rewrite E11; exact POW|].
  split; [rewrite E10, E12, E13, P4, P5; lia|]. split; [rewrite EM, E10, P4; reflexivity|].
  rewrite P7. intros E; discriminate E.
Qed.

Lemma PATG_regs : forall X s c r r1, PATG X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> PATG X (mkW s c r1).
Proof. intros X s c r r1 H E1 E2 E3. unfold PATG, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3. exact H. Qed.

Lemma PATG_noput : forall X s c r, PATG X (mkW s c r) -> NOPUTb (is_mode s) (ir_put r) = false.
Proof. intros X s c r (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & H & _)). exact H. Qed.

Lemma PATG_step_out : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FLW (is_wrap s') (is_flags s') (is_check s') ->   (* [N6] FL0; [N7] FLW *)
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & _ & _ & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & _ & _ & P16)) E1 E2 E3 E4 NG E6 E7 E8 E9 E10 HO HN HI.
  unfold PATG, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1 in E4. rewrite E1, E2, E3, E6, E7, E8, E10. rewrite E9 in *.   (* [N7] *)
  repeat (split; [first [assumption | left; assumption]|]). assumption.
Qed.

Lemma PATG_step : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FLW (is_wrap s') (is_flags s') (is_check s') ->   (* [N6] FL0; [N7] FLW *)
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP E1 E2 E3 E4 NG E6 E7 E8 E9 E10 E11 E12 HN HI.
  eapply PATG_step_out; try eassumption. rewrite E9, E11, E12.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & H & _)). exact H.
Qed.

Lemma PATG_step_put : forall X s c r s' c' r' v, PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FLW (is_wrap s') (is_flags s') (is_check s') ->   (* [N6] FL0; [N7] FLW *)
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = arr_set (ic_outbuf c) (ir_put r) v -> 0 <= v < 256 -> 0 <= ir_put r < arr_len (ic_outbuf c) ->
  ir_put r' = ir_put r + 1 -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' v (P1 & P2 & P3 & _ & _ & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & _ & _ & P16)) E1 E2 E3 E4 NG E6 E7 E8 Hv Hp E9 E10 HO HN HI.
  unfold PATG, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1 in E4. rewrite E1, E2, E3, E6, E7, E8, E9, E10. rewrite E9 in HO. rewrite arr_len_set.   (* [N7] *)
  repeat (split; [first [assumption | left; assumption]|]).
  split; [|split; [exact P13| split; [exact HO| split; [rewrite <- E9; exact HN| exact P16]]]].
  intros i Hi. destruct (Z.eq_dec i (ir_put r)) as [->|NE].
  - rewrite arr_get_set_same by lia. exact Hv.
  - rewrite arr_get_set_other by lia. apply P12. lia.
Qed.

Lemma PATG_step_bad : forall X s c r s' c' r', PATG X (mkW s c r) -> is_mode s = HEAD ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s -> is_check s' = is_check s ->   (* [N6] the check (FL0 reads it) *)
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & _ & (P12 & P13 & P14 & P15 & P16)) HM E1 E2 E3 E4 E4c EM E6 E7 E8 E9 E10 E11 E12 HI.
  unfold PATG, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E4, E4c, E6, E7, E8, E9, E10, E11, E12, EM.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split. { destruct P4 as [F0|(F1 & _ & F3 & F4)]; [left; exact F0| right; split; [exact F1|]; split; [right; reflexivity|]; split; assumption]. }
  split; [unfold BAD, FLAGS, HCRC; lia|]. split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact P10|].
  split; [exact HI|]. split; [exact P12|]. split; [exact P13|]. split; [exact P14|]. split; [reflexivity| exact P16].
Qed.

Definition arm_stmtg (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt psegs (fun ms' => IPOST X (arm w) ms' /\ PATG X (wof (arm w))) ms.

(** [N6] an arm at PATG whose post is LINV (HEAD: the gzip magic goes to a header mode, PATGz) *)
Definition arm_stmtgL (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt psegs (fun ms' => IPOST X (arm w) ms' /\ LINV X (wof (arm w))) ms.

(** [N6] an arm at a gzip header (PATGz: FLAGS..HCRC, or BAD there), post LINV *)
Definition arm_stmtz (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATGz X w -> is_mode (w_s w) = M ->
  evt psegs (fun ms' => IPOST X (arm w) ms' /\ LINV X (wof (arm w))) ms.

Definition NBG (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscr -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPg X (mkW s c r1) pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Definition NBGo (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (x8 : word) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 x12, RES = ARun tt (mkW s c r1) /\ ILOOP X (mkW s c r1) pcj x8 x12 ms')
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Definition NBG27 (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (x8 : word) (x26 : iregs -> word) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 x12, RES = ARun tt (mkW s c r1) /\ ILOOP27 X (mkW s c r1) pcj x8 x12 (x26 r1) ms')
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Definition NBGh (X : ictx) (s : inflate_state) (c : icall) (r0 : iregs) (RES : ares unit) (n : Z) (pcj : Z) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1)
                  /\ ILOOPh X (mkW s c r0) pcj q ms'
                  /\ h12 q = wz (ir_have r1) /\ h13 q = wz n /\ h14 q = wz (ir_bits r1) /\ h15 q = wz (il_NI (ix_L X) + ir_next r1)
                  /\ h22 q = wz (ir_hold r1) /\ h29 q = wz 30 /\ h31 q = wz (-16180))
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Lemma NBG_run_facts : forall c n s r r1, REGS c r -> 0 <= n <= 48 ->
  NEEDBITS n (mkW s c r) = ARun tt (mkW s c r1) ->
  REGS c r1 /\ pulled r r1 /\ n <= ir_bits r1 /\ (ir_bits r1 = ir_bits r \/ ir_bits r1 < n + 8).
Proof.
  intros c n s r r1 HR Hn E.
  destruct (NEEDBITS_spec c n s r HR Hn) as [(r' & E' & H1 & H2 & H3 & H4)|(r' & E' & _)]; rewrite E in E'; [|discriminate E'].
  injection E' as <-. exact (conj H1 (conj H2 (conj H3 H4))).
Qed.
Lemma NBG_leave_facts : forall c n s r r1, REGS c r -> 0 <= n <= 48 ->
  NEEDBITS n (mkW s c r) = ALeave (mkW s c r1) ->
  REGS c r1 /\ pulled r r1 /\ ir_bits r1 < n /\ ir_have r1 = 0.
Proof.
  intros c n s r r1 HR Hn E.
  destruct (NEEDBITS_spec c n s r HR Hn) as [(r' & E' & _)|(r' & E' & H1 & H2 & H3 & H4)]; rewrite E in E'; [discriminate E'|].
  injection E' as <-. exact (conj H1 (conj H2 (conj H3 H4))).
Qed.

Lemma pulled_eqs : forall r r1, pulled r r1 ->
  ir_put r1 = ir_put r /\ ir_left r1 = ir_left r /\ ir_in r1 = ir_in r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r.
Proof. intros r r1 (k & _ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.

Lemma pulled_cursor : forall r r1, pulled r r1 ->
  ir_next r1 + ir_have r1 = ir_next r + ir_have r /\ ir_bits r1 + 8 * ir_have r1 = ir_bits r + 8 * ir_have r
  /\ ir_next r <= ir_next r1 /\ 0 <= ir_have r1 <= ir_have r /\ ir_bits r <= ir_bits r1.
Proof. intros r r1 (k & Hk & E1 & E2 & H0 & E3 & _). rewrite E1, E2, E3. lia. Qed.

Lemma nbG_r1_facts : forall c r r1 n, REGS c r1 -> pulled r r1 -> n <= ir_bits r1 ->
  ir_in r1 = ir_in r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_put r1 = ir_put r /\ ir_left r1 = ir_left r
  /\ n <= ir_bits r1 <= 63 /\ 0 <= ir_hold r1 < 2^64 /\ 0 <= ir_have r1 < 2^32 /\ 0 <= ir_next r1.
Proof.
  intros c r r1 n (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo) HP Hn.
  destruct (pulled_eqs _ _ HP) as (E1 & E2 & E3 & E4 & E5).
  assert (RH64 : 0 <= ir_hold r1 < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  repeat split; try assumption; lia.
Qed.

Lemma PATG_pulled : forall X s c r r1, PATG X (mkW s c r) -> pulled r r1 -> PATG X (mkW s c r1).
Proof. intros X s c r r1 HP HQ. destruct (pulled_eqs _ _ HQ) as (E1 & E2 & _ & E4 & _). eapply PATG_regs; [exact HP| assumption..]. Qed.

(** [N6] PATGz across a register change, a header step (to a header mode or BAD), and out of the header (PATG) *)
Lemma PATGz_regs : forall X s c r r1, PATGz X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r ->
  (is_mode s = FLAGS -> ir_bits r1 = 0 \/ ir_bits r1 = 8) -> PATGz X (mkW s c r1).
Proof.
  intros X s c r r1 H E1 E2 E3 EF. unfold PATGz, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & _).
  repeat (split; [assumption|]). exact EF.
Qed.

Lemma PATGz_pulled : forall X s c r r1, PATGz X (mkW s c r) -> pulled r r1 ->
  (is_mode s = FLAGS -> ir_bits r1 = 0 \/ ir_bits r1 = 8) -> PATGz X (mkW s c r1).
Proof. intros X s c r r1 HP HQ EF. destruct (pulled_eqs _ _ HQ) as (E1 & E2 & _ & E4 & _). eapply PATGz_regs; [exact HP| assumption..]. Qed.

(** [N6] a NEEDBITS 16 that ran out keeps FLAGS's 0 / 8 bits *)
Lemma PATGz_pulled16 : forall X s c r r1, PATGz X (mkW s c r) -> pulled r r1 -> ir_bits r1 < 16 -> PATGz X (mkW s c r1).
Proof.
  intros X s c r r1 HP HQ HB. pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PF). cbn [w_s w_r] in PF.
  pose proof HQ as (k & Hk & _ & _ & _ & EB & _).
  apply (PATGz_pulled X s c r r1 HP HQ).
  intros EF. destruct (PF EF) as [B|B]; rewrite EB, B; lia.
Qed.

Lemma PATGz_step : forall X s c r s' c' r', PATGz X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s ->
  ((FLAGS < is_mode s' <= HCRC) \/ is_mode s' = BAD) -> (is_mode s' = FLAGS \/ is_mode s' = BAD \/ GZF (is_flags s')) ->
  0 <= is_check s' < 2^32 -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> PATGz X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB)
    E1 E2 E3 M1 F1 K1 E6 E7 E8 E9 E10 E11 E12 HI.
  unfold PATGz, OBYT. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E6, E7, E8, E9, E10, E11, E12.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [destruct M1 as [M|M]; [left; lia| right; exact M]|].
  split; [exact F1|]. split; [exact K1|].
  split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|].
  split; [exact Pout1|]. split; [exact HI|]. split.
  2:{ intros EF. exfalso. rewrite EF in M1. unfold FLAGS, HCRC, BAD in M1. lia. }
  split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [| exact PHW].
  unfold NOPUTb. rewrite P7. cbn [Z.eqb negb]. apply Bool.andb_false_r.
Qed.

Lemma PATG_of_PATGz : forall X s c r s' c' r', PATGz X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FL0 (is_flags s') (is_check s') ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & _)
    E1 E2 E3 F1 NG E6 E7 E8 E9 E10 E11 E12 HI.
  unfold PATG, OBYT. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E6, E7, E8, E9, E10, E11, E12.
  split; [unfold WRAPR, WRAPOK; lia|]. split; [exact P2|]. split; [exact P3|]. split; [left; left; exact F1|].   (* [N7] *)
  split; [exact NG|]. split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
  split; [exact HI|]. split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [| exact PHW].
  unfold NOPUTb. rewrite P7. cbn [Z.eqb negb]. apply Bool.andb_false_r.
Qed.

Lemma pullr_SafeH : RefInflateSafeH.pullr = RefInflateArmLib.pullr.
Proof. reflexivity. Qed.

Lemma pull_step : forall c r0 r, REGS c r -> 0 <= ir_bits r0 -> pulled r0 r -> 0 < ir_have r -> ir_bits r <= 55 ->
  let r' := RefInflateArmLib.pullr c r in
  REGS c r' /\ pulled r0 r'
  /\ ir_next r' = ir_next r + 1 /\ ir_have r' = ir_have r - 1
  /\ ir_hold r' = ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r /\ ir_bits r' = ir_bits r + 8
  /\ ir_put r' = ir_put r /\ ir_left r' = ir_left r
  /\ ir_in r' = ir_in r /\ ir_out r' = ir_out r /\ ir_ret r' = ir_ret r
  /\ 0 <= ir_hold r' < 2 ^ (ir_bits r + 8).
Proof.
  intros c r0 r HR HB0 HP Hh Hb. rewrite <- pullr_SafeH. cbv zeta.
  pose proof HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (REGS_pullr c r HR Hh Hb) as (HR1 & HP1 & EB & EH).
  destruct (pullr_facts c r Hh ltac:(lia) Rli ltac:(lia) RH (Rin _)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  split; [exact HR1|]. split; [exact (pulled_trans r0 r (pullr c r) HB0 HP HP1)|].
  split; [exact E1|]. split; [exact E2|]. split; [exact E5|]. split; [exact E6|]. split; [exact E3|]. split; [exact E4|].
  split; [exact E7|]. split; [exact E8|]. split; [exact E9| exact E10].
Qed.

Lemma NB_dry : forall f n s c r, ir_bits r < n -> ir_have r = 0 -> NEEDBITS_k (S f) n (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros f n s c r Hb Hh. rewrite NEEDBITS_k_S.
  rewrite (proj2 (Z.ltb_lt _ _) Hb), (proj2 (Z.eqb_eq _ _) Hh). reflexivity.
Qed.
Lemma NB_pull : forall f n s c r, ir_bits r < n -> ir_have r <> 0 ->
  NEEDBITS_k (S f) n (mkW s c r) = NEEDBITS_k f n (mkW s c (RefInflateArmLib.pullr c r)).
Proof.
  intros f n s c r Hb Hh. rewrite RefInflateArmLib.NEEDBITS_k_S.
  rewrite (proj2 (Z.ltb_lt _ _) Hb), (proj2 (Z.eqb_neq _ _) Hh). reflexivity.
Qed.
Lemma NB_done : forall f n s c r, n <= ir_bits r -> NEEDBITS_k f n (mkW s c r) = ARun tt (mkW s c r).
Proof. intros. apply NEEDBITS_k_done. assumption. Qed.
Lemma NB_top : forall n w, NEEDBITS n w = NEEDBITS_k 8 n w.
Proof. reflexivity. Qed.

Lemma nbG_pull_ok : forall n s c r, 0 < ir_have r -> 0 <= ir_bits r <= 56 -> ir_bits r < n <= ir_bits r + 8 ->
  NEEDBITS n (mkW s c r) = ARun tt (mkW s c (RefInflateArmLib.pullr c r)).
Proof.
  intros n s c r Hh Hb Hn. rewrite NB_top, (NB_pull 7 n s c r) by lia. apply NB_done.
  unfold RefInflateArmLib.pullr. cbn [ir_bits]. rewrite wrap32_id by lia. lia.
Qed.

Lemma zx32_small : forall x, 0 <= x < 2^32 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

Lemma REGS_hold64 : forall c r, REGS c r -> 0 <= ir_hold r < 2^64.
Proof.
  intros c r (_ & _ & _ & _ & _ & _ & [RB RH] & _).
  split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia.
Qed.
