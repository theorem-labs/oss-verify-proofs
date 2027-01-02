(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRealP — the pure side of gzio's real inflate (       , HNE-1 H1b; DRAFT in        's stage twin)

    What GzI/IReal's monadic wrappers run, and the facts they rest on.  Z's allocation hooks live in Z's own
    program monad, so the wrappers run Z's model on the allocation's answer:
    - [iinit_of j]: inflateInit2(strm, 31) under [dhooks], the state block's fresh bytes [j] as its junk;
      [iinit_of_eq]: it always succeeds, with [is_init31 j]: mode HEAD, no window, wbits 15, wrap 6 (gzip,
      check) ([is_init31_fields]);
    - inflate is [Z.HarnessSmall.inflate_p ans]: inflate_m at [ivar_ref] with [ans] as updatewindow's answer,
      and whether the call asked for it.  [inflate_p_asked]: whether a call asks does not depend on the
      answer; [inflate_p_noask]: a call that does not ask gives one result for every answer;
      [inflate_p_none_mem]: a call that asks and gets NULL returns Z_MEM_ERROR;
    - [imsg]: the bytes of the C string strm->msg points to, by Z's message code (zlib 1.3.1's inflate.c /
      inffast.c / zutil.c; generated and checked against the source by                         ). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateArms
  ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefZApi
  ubsan_halts.Z.RefInflateRel ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflateInit1 ubsan_halts.Z.RefInflateInit_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.InflateCall.
Import ListNotations.
Local Open Scope Z_scope.

(** inflateInit2's windowBits in gz_look: 15 + 16 (gzip only). *)
Definition GI_WBITS : Z := 31.

(** A fresh allocation's bytes as Z's junk oracle (Z reads them through [init_u8], mod 256). *)
Definition jorc (j : list Z) (i : Z) : Z := nth (Z.to_nat i) j 0.

(** Z's names for the two blocks (the RT campaign's: Z/ZTaintI's state 5 and window 6, so its hook lemmas apply);
    the gz layer's handles are kept beside them (GzI/IReal's [istate]). *)
Definition IB_STATE : blk := 5%N.
Definition IB_WINDOW : blk := 6%N.

(** The z_stream fields before inflateInit2.  inflateResetKeep sets the totals, adler and msg; data_type keeps
    what malloc left in the gz_state, which nothing reads before inflate's inf_leave writes it (0 here). *)
Definition iz0 : zstrm := zstrm0.

Definition iinit_of (j : list Z) : option (option inflate_state * ZRet) :=
  dpure (inflateInit2_m ivar_ref dhooks (zc_none iz0) GI_WBITS) [Some (IB_STATE, jorc j)].

(** The state inflateInit2(strm, 31) leaves over the block's fresh bytes [j]. *)
Definition is_init31 (j : list Z) : inflate_state := ireset_s (s_pre (jorc j) IB_STATE GI_WBITS).

Lemma iinit_of_eq : forall j, iinit_of j = Some (Some (is_init31 j), zret0 iz0 Z_OK).
Proof.
  intros j. unfold iinit_of, dpure. rewrite inflateInit2_m_eq. unfold sbind.
  cbn [zalloc dhooks mbind fst snd]. change (ir2_bad GI_WBITS) with false. cbv iota. unfold sret. cbn [fst].
  reflexivity.
Qed.

Lemma is_init31_fields : forall j, is_mode (is_init31 j) = HEAD /\ is_window_blk (is_init31 j) = None
  /\ is_wbits (is_init31 j) = 15 /\ is_wrap (is_init31 j) = 6 /\ is_self_blk (is_init31 j) = IB_STATE.
Proof. intros j. repeat split; reflexivity. Qed.

Lemma inflate_p_asked : forall a b s zc flush, snd (inflate_p a s zc flush) = snd (inflate_p b s zc flush).
Proof.
  intros a b s zc flush. destruct (inflateStateCheck s) eqn:Hc.
  - rewrite !(inflate_p_check _ s zc flush Hc). reflexivity.
  - unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
    destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct stop as [|rc].
    2:{ unfold sret. cbn [fst snd]. reflexivity. }
    rewrite !inf_leave_eq. unfold sbind. destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
    2:{ unfold sret. cbn [mbind fst snd]. reflexivity. }
    rewrite !updatewindow_dh. cbn [mbind fst snd]. unfold uw_pure.
    destruct (is_window_blk (s_rest s' r')) as [b0|].
    + unfold sret. cbn [fst snd]. reflexivity.
    + destruct a as [[ba ga]|], b as [[bb gb]|]; unfold sret; cbn [fst snd]; reflexivity.
Qed.

Lemma inflate_p_noask : forall a b s zc flush, snd (inflate_p a s zc flush) = false ->
  fst (inflate_p a s zc flush) = fst (inflate_p b s zc flush).
Proof.
  intros a b s zc flush. destruct (inflateStateCheck s) eqn:Hc.
  - rewrite !(inflate_p_check _ s zc flush Hc). intros _. reflexivity.
  - unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
    destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct stop as [|rc].
    2:{ unfold sret. cbn [fst snd]. intros _. reflexivity. }
    rewrite !inf_leave_eq. unfold sbind. destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
    2:{ unfold sret. cbn [mbind fst snd]. intros _. reflexivity. }
    rewrite !updatewindow_dh. cbn [mbind fst snd]. unfold uw_pure.
    destruct (is_window_blk (s_rest s' r')) as [b0|].
    + unfold sret. cbn [fst snd]. intros _. reflexivity.
    + destruct a as [[ba ga]|]; unfold sret; cbn [fst snd]; intros H; discriminate H.
Qed.

Lemma inflate_p_none_mem : forall s zc flush, snd (inflate_p None s zc flush) = true ->
  zr_rc (snd (fst (inflate_p None s zc flush))) = Z_MEM_ERROR.
Proof.
  intros s zc flush H. apply (inflate_p_refused IB_WINDOW (fun _ => 0)).
  rewrite (inflate_p_asked _ None). exact H.
Qed.

Definition imsg (code : Z) : option (list Z) :=
  match code with
  | 0 => Some [110; 101; 101; 100; 32; 100; 105; 99; 116; 105; 111; 110; 97; 114; 121]  (* "need dictionary" *)
  | 1 => Some [115; 116; 114; 101; 97; 109; 32; 101; 110; 100]  (* "stream end" *)
  | 2 => Some []  (* "" *)
  | 3 => Some [102; 105; 108; 101; 32; 101; 114; 114; 111; 114]  (* "file error" *)
  | 4 => Some [115; 116; 114; 101; 97; 109; 32; 101; 114; 114; 111; 114]  (* "stream error" *)
  | 5 => Some [100; 97; 116; 97; 32; 101; 114; 114; 111; 114]  (* "data error" *)
  | 6 => Some [105; 110; 115; 117; 102; 102; 105; 99; 105; 101; 110; 116; 32; 109; 101; 109; 111; 114; 121]  (* "insufficient memory" *)
  | 7 => Some [98; 117; 102; 102; 101; 114; 32; 101; 114; 114; 111; 114]  (* "buffer error" *)
  | 8 => Some [105; 110; 99; 111; 109; 112; 97; 116; 105; 98; 108; 101; 32; 118; 101; 114; 115; 105; 111; 110]  (* "incompatible version" *)
  | 9 => Some []  (* "" *)
  | 10 => Some [105; 110; 99; 111; 114; 114; 101; 99; 116; 32; 104; 101; 97; 100; 101; 114; 32; 99; 104; 101; 99; 107]  (* "incorrect header check" *)
  | 11 => Some [117; 110; 107; 110; 111; 119; 110; 32; 99; 111; 109; 112; 114; 101; 115; 115; 105; 111; 110; 32; 109; 101; 116; 104; 111; 100]  (* "unknown compression method" *)
  | 12 => Some [105; 110; 118; 97; 108; 105; 100; 32; 119; 105; 110; 100; 111; 119; 32; 115; 105; 122; 101]  (* "invalid window size" *)
  | 13 => Some [117; 110; 107; 110; 111; 119; 110; 32; 104; 101; 97; 100; 101; 114; 32; 102; 108; 97; 103; 115; 32; 115; 101; 116]  (* "unknown header flags set" *)
  | 14 => Some [104; 101; 97; 100; 101; 114; 32; 99; 114; 99; 32; 109; 105; 115; 109; 97; 116; 99; 104]  (* "header crc mismatch" *)
  | 15 => Some [105; 110; 118; 97; 108; 105; 100; 32; 98; 108; 111; 99; 107; 32; 116; 121; 112; 101]  (* "invalid block type" *)
  | 16 => Some [105; 110; 118; 97; 108; 105; 100; 32; 115; 116; 111; 114; 101; 100; 32; 98; 108; 111; 99; 107; 32; 108; 101; 110; 103; 116; 104; 115]  (* "invalid stored block lengths" *)
  | 17 => Some [116; 111; 111; 32; 109; 97; 110; 121; 32; 108; 101; 110; 103; 116; 104; 32; 111; 114; 32; 100; 105; 115; 116; 97; 110; 99; 101; 32; 115; 121; 109; 98; 111; 108; 115]  (* "too many length or distance symbols" *)
  | 18 => Some [105; 110; 118; 97; 108; 105; 100; 32; 99; 111; 100; 101; 32; 108; 101; 110; 103; 116; 104; 115; 32; 115; 101; 116]  (* "invalid code lengths set" *)
  | 19 => Some [105; 110; 118; 97; 108; 105; 100; 32; 98; 105; 116; 32; 108; 101; 110; 103; 116; 104; 32; 114; 101; 112; 101; 97; 116]  (* "invalid bit length repeat" *)
  | 20 => Some [105; 110; 118; 97; 108; 105; 100; 32; 99; 111; 100; 101; 32; 45; 45; 32; 109; 105; 115; 115; 105; 110; 103; 32; 101; 110; 100; 45; 111; 102; 45; 98; 108; 111; 99; 107]  (* "invalid code -- missing end-of-block" *)
  | 21 => Some [105; 110; 118; 97; 108; 105; 100; 32; 108; 105; 116; 101; 114; 97; 108; 47; 108; 101; 110; 103; 116; 104; 115; 32; 115; 101; 116]  (* "invalid literal/lengths set" *)
  | 22 => Some [105; 110; 118; 97; 108; 105; 100; 32; 100; 105; 115; 116; 97; 110; 99; 101; 115; 32; 115; 101; 116]  (* "invalid distances set" *)
  | 23 => Some [105; 110; 118; 97; 108; 105; 100; 32; 108; 105; 116; 101; 114; 97; 108; 47; 108; 101; 110; 103; 116; 104; 32; 99; 111; 100; 101]  (* "invalid literal/length code" *)
  | 24 => Some [105; 110; 118; 97; 108; 105; 100; 32; 100; 105; 115; 116; 97; 110; 99; 101; 32; 99; 111; 100; 101]  (* "invalid distance code" *)
  | 25 => Some [105; 110; 118; 97; 108; 105; 100; 32; 100; 105; 115; 116; 97; 110; 99; 101; 32; 116; 111; 111; 32; 102; 97; 114; 32; 98; 97; 99; 107]  (* "invalid distance too far back" *)
  | 26 => Some [105; 110; 99; 111; 114; 114; 101; 99; 116; 32; 100; 97; 116; 97; 32; 99; 104; 101; 99; 107]  (* "incorrect data check" *)
  | 27 => Some [105; 110; 99; 111; 114; 114; 101; 99; 116; 32; 108; 101; 110; 103; 116; 104; 32; 99; 104; 101; 99; 107]  (* "incorrect length check" *)
  | _ => None
  end.
