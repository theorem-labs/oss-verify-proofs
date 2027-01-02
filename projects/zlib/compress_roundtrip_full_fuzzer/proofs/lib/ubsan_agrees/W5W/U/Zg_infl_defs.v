(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (pc-inflate           , DEV, route Z): the W layer's change replayed on route Z. Mine = my route Z
   W5U/U/Zg_infl_defs.v md5                                  (zl14lu's 1.4 U kit carried to the round trip, REGS_byte
   stated locally); the change = the world's W5U/U/Zg_infl_defs.v md5                                  (the W5V copy's
   base) -> the world's W5W/U/Zg_infl_defs.v md5                                  (N4: PATGz and its lemmas, the U
   PATG's bk_ok). Normalised 3-way merge                             ; conflicts resolved by
                                  no KReplay (mine has none; the one KReplay proof the W layer kept takes mine's tactic
   proof), the W layer's N4 hand proofs and new lemmas. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_head0_pure.   (* [N4] hd_len0, qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_side | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* [N4->U] definition: diff3 conflict, W5V text kept *)
Local Notation wz := (Z_to_bv 64).
(* kitfix4 alias stage: Module GP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs expanded *)
(* [N4->U] new in W5N *)
Definition GZF (f : Z) : Prop := 0 < f < 65536 /\ Z.land f 255 = 8 /\ Z.land f 57344 = 0.
(* [N4->U] new in W5N *)
Definition GZS (f k : Z) : Prop := GZF f /\ 0 <= k < 2^32.   (* [N6] the check of a gzip stream is a crc32 value *)
(* [N4->U] new in W5N *)
Definition FL0 (f k : Z) : Prop := f = 0 \/ GZS f k.
(* [N4->U] new in W5N *)
Definition WRAPOK (v : Z) : Prop := v = 5 \/ v = 6 \/ v = 7.
(* [N6] a new check value in range keeps FL0 (a zlib stream's adler32 resets, a gzip stream's crc32 updates) *)
(* [N4->U] new in W5N *)
Lemma FL0_check : forall f k k', FL0 f k -> 0 <= k' < 2^32 -> FL0 f k'.
Proof. intros f k k' [E|(G & _)] R; [left; exact E| right; split; [exact G| exact R]]. Qed.
(** [N7] raw (inflateInit2_ windowBits -15..-9, wrap 0): HEAD at wrap 0 goes straight to TYPEDO, so the flags stay -1
    for the whole stream (pc-inflate's ZG: WFL w f = (W567 w /\ f <> -1) \/ (w = 0 /\ f = -1)). WRAPR: the wraps of
    PATG, raw's 0 with zlib / gzip / auto-detect's (PATG0 and PATGz keep 5..7 / 6..7) *)
(* [N4->U] new in W5N *)
Definition FLW (w f k : Z) : Prop := FL0 f k \/ (w = 0 /\ f = -1).
(* [N4->U] new in W5N *)
Definition WRAPR (v : Z) : Prop := v = 0 \/ WRAPOK v.
(* [N4->U] new in W5N *)
Lemma FLW_check : forall w f k k', FLW w f k -> 0 <= k' < 2^32 -> FLW w f k'.
Proof. intros w f k k' [H|H] R; [left; exact (FL0_check f k k' H R)| right; exact H]. Qed.
(* [N4->U] new in W5N *)
Lemma FL0_FLW : forall w f k, FL0 f k -> FLW w f k.
Proof. intros w f k H. left. exact H. Qed.
(* [N4->U] definition merged *)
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
  /\ OBYT X w
  /\ bk_ok s.
(* [N4] the wbits link from PATG, for the window-frame side conditions (Z_infl_defs.iwsz_fix) *)
(* [N4->U] new in W5N *)
Lemma PATG_wb : forall X w, PATG X w -> is_wbits (w_s w) = ix_wb X.
Proof. intros X w H. exact (proj1 (proj2 H)). Qed.
(* [N4->U] new in W5N *)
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
(* [N4->U] new in W5N *)
Definition HDR0 (X : ictx) (w : iw) : Prop :=
  match NEEDBITS 16 w with ARun _ _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_head0_pure.hd_len0 w = ix_wb X | _ => True end.
(* [N4->U] new in W5N *)
Definition PATG0 (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  WRAPOK (is_wrap s) /\ is_head s = 0 /\ is_flags s = -1 /\ ir_put r = 0 /\ ir_out r = ir_left r   (* [N4b] was is_wrap s = 5 *)
  /\ is_window_blk s = None /\ ix_hasw X = false /\ is_wsize s = 0
  /\ ((is_mode s = HEAD /\ is_wbits s = 0 /\ HDR0 X w) \/ (is_mode s = BAD /\ (is_wbits s = 0 \/ 16 <= is_wbits s <= 23)))
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w
  /\ bk_ok s.   (*         (U): state->back's range, as the U PATG's last conjunct *)
(** [N6] PATGz: a gzip stream inside its header (FLAGS..HCRC), or failed there (BAD). wrap 6 or 7 (inflate.c takes the
    gzip branch only with wrap & 2), no gz_header, no output yet, the check a crc32 value; the flags are the header's
    (GZF) past FLAGS, anything at FLAGS (the arm sets them first) and at BAD (FLAGS fails after setting them) *)
(* [N4->U] new in W5N *)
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
  /\ (is_mode s = FLAGS -> ir_bits r = 0 \/ ir_bits r = 8)
  /\ bk_ok s.   (*         (U): state->back's range, as the U PATG's last conjunct *)
(** [N6] the loop's invariant: PATG, the header window 0's PATG0, or a gzip header's PATGz *)
(* [N4->U] new in W5N *)
Definition LINV (X : ictx) (w : iw) : Prop := PATG X w \/ PATG0 X w \/ PATGz X w.
(** what the leave reads of LINV: PATG's shape with the wbits link guarded by the window, and the window size bound *)
(* [N4->U] new in W5N, hand proof (       ) *)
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
    split; [exact Pisr|]. split; [exact (proj1 POBY)| exact RWS].
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    split; [right; exact P1|]. split; [intros NE; exfalso; exact (NE P6)|]. split; [exact P2|].   (* [N4b]; [N7] WRAPR *)
    split. { right. split; [left; exact P3|]. split; [destruct P9 as [(M & _)|(M & _)]; [left| right; left]; exact M|]. split; assumption. }
    split. { left. destruct P9 as [(M & _)|(M & _)]; rewrite M; unfold HEAD, BAD, FLAGS, HCRC; lia. }
    split; [intros NE; exfalso; exact (NE P6)|].
    split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact (proj1 POBY)| rewrite P8; lia].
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
(* [N4->U] new in W5N *)
Lemma LINV_of_PATG : forall X w, PATG X w -> LINV X w.
Proof. intros X w H. left. exact H. Qed.
(** PATG after a zlib header read at the header window 0: the header's len is the call's window bits *)
(* [N4->U] new in W5N;         (U,           ): W5N's proof over the U PATG / PATG0 (bk_ok last), the U statement
   takes (bk_ok s -> bk_ok s') as PATG_step does *)
Lemma PATG_of_PATG0 : forall X s c r s' c' r', PATG0 X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = ix_wb X -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK)
    E1 E2 E3 E4 NG E6 E7 E8 E9 E10 E11 E12 HN HI HB.
  unfold PATG, OBYT. cbn [w_s w_c w_r] in *.
  split; [rewrite E1; right; exact P1|]. split; [exact E2|]. split; [rewrite E3; exact P2|]. split; [left; left; left; exact E4|].   (* [N4b]; [N7] *)
  split; [exact NG|]. split; [rewrite E6, P6; intros NE; exfalso; apply NE; reflexivity|].
  split; [rewrite E7; exact Pin|]. split; [exact Pin1|]. split; [rewrite E8; exact Pout|]. split; [exact Pout1|].
  split; [exact HI|]. split; [|exact (HB PBK)].
  split; [rewrite E9, P4; intros i Hi; lia|]. split; [rewrite E10; exact POW|].
  split; [rewrite E9, E11, E12, P4, P5; lia|]. split; [exact HN|].
  rewrite P7. intros E; discriminate E.
Qed.
(* [N4->U] new in W5N;         (U,           ): + (bk_ok s -> bk_ok s') for PATG0's bk_ok *)
Lemma PATG0_bad : forall X s c r s' c' r', PATG0 X (mkW s c r) ->
  is_wrap s' = is_wrap s -> (is_wbits s' = 0 \/ 16 <= is_wbits s' <= 23) -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s -> is_wsize s' = is_wsize s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATG0 X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK)
    E1 EW E3 E4 EM E6 E7 E8 E9 E10 E11 E12 E13 HI HB.
  unfold PATG0, OBYT. cbn [w_s w_c w_r] in *.
  split; [rewrite E1; exact P1|]. split; [rewrite E3; exact P2|]. split; [rewrite E4; exact P3|].
  split; [rewrite E10; exact P4|]. split; [rewrite E12, E13; exact P5|]. split; [rewrite E6; exact P6|]. split; [exact P7|].
  split; [rewrite E7; exact P8|]. split; [right; split; [exact EM| exact EW]|].
  split; [rewrite E8; exact Pin|]. split; [exact Pin1|]. split; [rewrite E9; exact Pout|]. split; [exact Pout1|].
  split; [exact HI|]. split; [|exact (HB PBK)].
  split; [rewrite E10, P4; intros i Hi; lia|]. split; [rewrite E11; exact POW|].
  split; [rewrite E10, E12, E13, P4, P5; lia|]. split; [rewrite EM, E10, P4; reflexivity|].
  rewrite P7. intros E; discriminate E.
Qed.
(* [N4->U] image-free: W5V statement, W5N proof *)
Lemma PATG_regs : forall X s c r r1, PATG X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> PATG X (mkW s c r1).
Proof. intros X s c r r1 H E1 E2 E3. unfold PATG, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3. exact H. Qed.
Lemma PATG_noput : forall X s c r, PATG X (mkW s c r) -> NOPUTb (is_mode s) (ir_put r) = false.
Proof. intros X s c r (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & H & _) & _). exact H. Qed.
Lemma PATG_bk : forall X s c r, PATG X (mkW s c r) -> bk_ok s.
Proof.
  (*          bk_ok is the U PATG's 13th conjunct *)
  intros X s c r H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H). exact H.
Qed.
(* [N4->U] hand proof (       ) *)
Lemma PATG_step_out : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FLW (is_wrap s') (is_flags s') (is_check s') ->   (* [N6] FL0; [N7] FLW *)
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  (*          W5N's proof over the U PATG (13 conjuncts, bk_ok last) and the U statement's (bk_ok s -> bk_ok s') *)
  intros X s c r s' c' r' HP E1 E2 E3 E4 NG E6 E7 E8 E9 E10 HO HN HI HB.
  unfold PATG, OBYT in HP |- *. cbv zeta in HP |- *. cbn [w_s w_c w_r] in HP |- *.
  destruct HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & (O1 & O2 & O3 & O4 & O5) & P13).
  rewrite E9 in HO, HN |- *. rewrite E1 in E4. rewrite E1, E2, E3, E6, E7, E8, E10.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [left; exact E4|].
  split; [exact NG|]. split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|].
  split; [exact P10|]. split; [exact HI|]. split; [|exact (HB P13)].
  split; [exact O1|]. split; [exact O2|]. split; [exact HO|]. split; [exact HN|]. exact O5.
Qed.
(* [N4->U] hand proof (       ) *)
Lemma PATG_step : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FLW (is_wrap s') (is_flags s') (is_check s') ->   (* [N6] FL0; [N7] FLW *)
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  (*          W5N's proof with the U statement's last hypothesis introduced and the U PATG's 13-conjunct pattern *)
  intros X s c r s' c' r' HP E1 E2 E3 E4 NG E6 E7 E8 E9 E10 E11 E12 HN HI HB.
  eapply PATG_step_out; try eassumption. rewrite E9, E11, E12.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & H & _) & _). exact H.
Qed.
(* [N4->U] hand proof (       ) *)
Lemma PATG_step_bad : forall X s c r s' c' r', PATG X (mkW s c r) -> is_mode s = HEAD ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s -> is_check s' = is_check s ->   (* [N6] the check (FL0 reads it) *)
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  (*          W5N's proof over the U PATG (13 conjuncts, bk_ok last) and the U statement's (bk_ok s -> bk_ok s') *)
  intros X s c r s' c' r' HP HM E1 E2 E3 E4 E4c EM E6 E7 E8 E9 E10 E11 E12 HI HB.
  unfold PATG, OBYT in HP |- *. cbv zeta in HP |- *. cbn [w_s w_c w_r] in HP |- *.
  destruct HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & (P12 & P13 & P14 & P15 & P16) & P17).
  rewrite E1, E2, E3, E4, E4c, E6, E7, E8, E9, E10, E11, E12, EM.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split. { destruct P4 as [F0|(F1 & _ & F3 & F4)]; [left; exact F0| right; split; [exact F1|]; split; [right; reflexivity|]; split; assumption]. }
  split; [unfold BAD, FLAGS, HCRC; lia|]. split; [exact P6|]. split; [exact P7|]. split; [exact P8|]. split; [exact P9|].
  split; [exact P10|]. split; [exact HI|]. split; [|exact (HB P17)].
  split; [exact P12|]. split; [exact P13|]. split; [exact P14|]. split; [reflexivity| exact P16].
Qed.
(* [N4->U] definition merged *)
Definition arm_stmtg (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt usegs (fun ms' => IPOST X (arm w) ms' /\ PATG X (wof (arm w))) ms.
(** [N6] an arm at PATG whose post is LINV (HEAD: the gzip magic goes to a header mode, PATGz) *)
(* [N4->U] new in W5N *)
Definition arm_stmtgL (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt usegs (fun ms' => IPOST X (arm w) ms' /\ LINV X (wof (arm w))) ms.
(** [N6] an arm at a gzip header (PATGz: FLAGS..HCRC, or BAD there), post LINV *)
(* [N4->U] new in W5N *)
Definition arm_stmtz (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATGz X w -> is_mode (w_s w) = M ->
  evt usegs (fun ms' => IPOST X (arm w) ms' /\ LINV X (wof (arm w))) ms.
Definition NBGq (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh X (mkW s c r1) pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').
Definition NBGh (X : ictx) (s : inflate_state) (c : icall) (r0 : iregs) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh X (mkW s c r0) pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').
Definition NBGo (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (x26 : word) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 x12, RES = ARun tt (mkW s c r1) /\ ILOOP X (mkW s c r1) pcj x26 x12 ms')
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').
Definition NBG_run_facts := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.NBG_run_facts.
Definition NBG_leave_facts := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.NBG_leave_facts.
Definition pulled_eqs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.pulled_eqs.
Definition pulled_cursor := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.pulled_cursor.
Definition nbG_r1_facts := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.nbG_r1_facts.
Definition pullr_SafeH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.pullr_SafeH.
Definition pull_step := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.pull_step.
Definition NB_dry := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.NB_dry.
Definition NB_pull := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.NB_pull.
Definition NB_done := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.NB_done.
Definition NB_top := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.NB_top.
Definition nbG_pull_ok := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.nbG_pull_ok.
Definition zx32_small := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.zx32_small.
(* pc-inflate            route Z (DEV): the round trip's W5R/P/Zg_infl_defs has no REGS_byte (zl14lu's P edition
   does); stated here with zl14lu's P proof, over the same Z/RefInflateSafeD.REGS (8th conjunct: the input bytes) *)
Lemma REGS_byte : forall c r i, REGS c r -> 0 <= arr_get (ic_input c) i < 256.
Proof. intros c r i (_ & _ & _ & _ & _ & _ & _ & Rin & _). apply Rin. Qed.
Definition REGS_hold64 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Zg_infl_defs.REGS_hold64.
Lemma land_ones32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. change (2^32) with 4294967296. lia. Qed.
Lemma shl3 : forall x, Z.shiftl x 3 = 8 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8. lia. Qed.
Lemma PATG_pulled : forall X s c r r1, PATG X (mkW s c r) -> pulled r r1 -> PATG X (mkW s c r1).
Proof. intros X s c r r1 HP HQ. destruct (pulled_eqs _ _ HQ) as (E1 & E2 & _ & E4 & _). eapply PATG_regs; [exact HP| assumption..]. Qed.
(* [N4->U] new in W5N *)
Lemma PATGz_regs : forall X s c r r1, PATGz X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r ->
  (is_mode s = FLAGS -> ir_bits r1 = 0 \/ ir_bits r1 = 8) -> PATGz X (mkW s c r1).
Proof.
  intros X s c r r1 H E1 E2 E3 EF. unfold PATGz, OBYT in *. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & _ & H17).
  repeat (split; [assumption|]). first [exact H17 | split; [exact EF| exact H17]].   (*         (U): + bk_ok *)
Qed.
(* [N4->U] new in W5N *)
Lemma PATGz_pulled : forall X s c r r1, PATGz X (mkW s c r) -> pulled r r1 ->
  (is_mode s = FLAGS -> ir_bits r1 = 0 \/ ir_bits r1 = 8) -> PATGz X (mkW s c r1).
Proof. intros X s c r r1 HP HQ EF. destruct (pulled_eqs _ _ HQ) as (E1 & E2 & _ & E4 & _). eapply PATGz_regs; [exact HP| assumption..]. Qed.
(** [N6] a NEEDBITS 16 that ran out keeps FLAGS's 0 / 8 bits *)
(* [N4->U] new in W5N *)
Lemma PATGz_pulled16 : forall X s c r r1, PATGz X (mkW s c r) -> pulled r r1 -> ir_bits r1 < 16 -> PATGz X (mkW s c r1).
Proof.
  intros X s c r r1 HP HQ HB. pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PF & _). cbn [w_s w_r] in PF.
  pose proof HQ as (k & Hk & _ & _ & _ & EB & _).
  apply (PATGz_pulled X s c r r1 HP HQ).
  intros EF. destruct (PF EF) as [B|B]; rewrite EB, B; lia.
Qed.
(* [N4->U] new in W5N *)
Lemma PATGz_step : forall X s c r s' c' r', PATGz X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s ->
  ((FLAGS < is_mode s' <= HCRC) \/ is_mode s' = BAD) -> (is_mode s' = FLAGS \/ is_mode s' = BAD \/ GZF (is_flags s')) ->
  0 <= is_check s' < 2^32 -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATGz X (mkW s' c' r').
Proof.
  (*         (U,           ): + (bk_ok s -> bk_ok s') for PATGz's bk_ok *)
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB & PBK)
    E1 E2 E3 M1 F1 K1 E6 E7 E8 E9 E10 E11 E12 HI HB.
  unfold PATGz, OBYT. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E6, E7, E8, E9, E10, E11, E12.
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [destruct M1 as [M|M]; [left; lia| right; exact M]|].
  split; [exact F1|]. split; [exact K1|].
  split; [exact P7|]. split; [exact P8|]. split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|].
  split; [exact Pout1|]. split; [exact HI|]. split.
  2:{ split; [intros EF; exfalso; rewrite EF in M1; unfold FLAGS, HCRC, BAD in M1; lia| exact (HB PBK)]. }
  split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [| exact PHW].
  unfold NOPUTb. rewrite P7. cbn [Z.eqb negb]. apply Bool.andb_false_r.
Qed.
(* [N4->U] new in W5N;         (U,           ): W5N's proof over the U PATG / PATGz (bk_ok last), the U statement
   takes (bk_ok s -> bk_ok s') as PATG_step does *)
Lemma PATG_of_PATGz : forall X s c r s' c' r', PATGz X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> FL0 (is_flags s') (is_check s') ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & _ & PBK)
    E1 E2 E3 F1 NG E6 E7 E8 E9 E10 E11 E12 HI HB.
  unfold PATG, OBYT. cbn [w_s w_c w_r] in *. rewrite E1, E2, E3, E6, E7, E8, E9, E10, E11, E12.
  split; [unfold WRAPR, WRAPOK; lia|]. split; [exact P2|]. split; [exact P3|]. split; [left; left; exact F1|].   (* [N7] *)
  split; [exact NG|]. split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
  split; [exact HI|]. split; [|exact (HB PBK)].
  split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [| exact PHW].
  unfold NOPUTb. rewrite P7. cbn [Z.eqb negb]. apply Bool.andb_false_r.
Qed.
