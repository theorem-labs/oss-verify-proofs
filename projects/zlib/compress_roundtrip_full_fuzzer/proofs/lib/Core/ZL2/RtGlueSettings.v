(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueSettings — G2: the harness's settings decoder only picks harness settings (          ,           ).
    [settings_ok : G2_settings]: every byte string decodes to a level, strategy, format, window, windowBits, memory
    level and inflate window inside RtGlueIface's [harness_set] (in J1's terms: [j1_window_ok], [j1_wbits],
    [rt_iwb_ok]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface.
Local Open Scope Z_scope.

(** literal comparisons only: Z.le / Z.add stay folded for lia *)
Ltac zlit := cbv beta iota delta [window_of wbits_of j1f_of j1_window_ok j1_wbits Z.eqb Pos.eqb].

Lemma window_ok_of : forall fmt b, 0 <= fmt <= 2 -> j1_window_ok (j1f_of fmt) (window_of fmt b).
Proof.
  intros fmt b Hf.
  assert (Hc : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct Hc as [Hc|[Hc|Hc]]; subst fmt; zlit.
  - pose proof (Z.mod_pos_bound b 8 ltac:(lia)). lia.
  - pose proof (Z.mod_pos_bound b 7 ltac:(lia)). lia.
  - pose proof (Z.mod_pos_bound b 7 ltac:(lia)). lia.
Qed.

Lemma wbits_ok_of : forall fmt w, 0 <= fmt <= 2 -> wbits_of fmt w = j1_wbits (j1f_of fmt) w.
Proof.
  intros fmt w Hf.
  assert (Hc : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct Hc as [Hc|[Hc|Hc]]; subst fmt; zlit; reflexivity.
Qed.

(** The inflate window's two-way choice: with span = 16 - w' (1..7) and k = b mod (2 (span + 1)), the result is base
    + 0 or base + (w'..15), where base is the format's (0 zlib, 16 gzip) or 32. *)
Lemma iwb_choice : forall w' b base,
  9 <= w' <= 15 ->
  let r := match (if 16 - w' <? b mod (2 * (16 - w' + 1))
                  then (b mod (2 * (16 - w' + 1)) - (16 - w' + 1), 32)
                  else (b mod (2 * (16 - w' + 1)), base)) with
           | (k', base') => base' + (if k' =? 0 then 0 else w' + (k' - 1))
           end in
  r = base \/ (base + w' <= r <= base + 15) \/ r = 32 \/ (32 + w' <= r <= 47).
Proof.
  intros w' b base Hw r. subst r.
  pose proof (Z.mod_pos_bound b (2 * (16 - w' + 1)) ltac:(lia)) as Hk.
  destruct (Z.ltb_spec (16 - w') (b mod (2 * (16 - w' + 1)))) as [Hs|Hs]; cbv beta iota.
  - destruct (Z.eqb_spec (b mod (2 * (16 - w' + 1)) - (16 - w' + 1)) 0); lia.
  - destruct (Z.eqb_spec (b mod (2 * (16 - w' + 1))) 0); lia.
Qed.

Lemma iwb_ok_of : forall fmt window b,
  0 <= fmt <= 2 -> j1_window_ok (j1f_of fmt) window -> rt_iwb_ok (j1f_of fmt) window (iwbits_of fmt window b).
Proof.
  intros fmt window b Hf Hw.
  assert (Hc : fmt = 0 \/ fmt = 1 \/ fmt = 2) by lia.
  destruct Hc as [Hc|[Hc|Hc]]; subst fmt.
  - (* zlib: the decoder's w' is j1_weff window *)
    unfold j1f_of in Hw. change (0 =? 1) with false in Hw. change (0 =? 2) with false in Hw.
    cbv beta iota delta [j1_window_ok] in Hw.
    unfold j1f_of, iwbits_of, rt_iwb_ok, j1_weff. cbv zeta.
    change (0 =? 1) with false. change (0 =? 2) with false. change (0 =? 0) with true. cbv beta iota.
    assert (E : (if true && (window <? 9) then 9 else window) = (if window =? 8 then 9 else window)).
    { destruct (Z.ltb_spec window 9); destruct (Z.eqb_spec window 8); cbn [andb]; lia. }
    rewrite E. set (w' := if window =? 8 then 9 else window).
    assert (Hw' : 9 <= w' <= 15) by (subst w'; destruct (Z.eqb_spec window 8); lia).
    pose proof (iwb_choice w' b 0 Hw') as Hc. cbv zeta in Hc. lia.
  - (* raw *)
    unfold j1f_of in Hw. change (1 =? 1) with true in Hw. cbv beta iota delta [j1_window_ok] in Hw.
    unfold j1f_of, iwbits_of, rt_iwb_ok. cbv zeta.
    change (1 =? 1) with true. change (1 =? 0) with false. cbv beta iota delta [andb].
    pose proof (Z.mod_pos_bound b (16 - window) ltac:(lia)). lia.
  - (* gzip *)
    unfold j1f_of in Hw. change (2 =? 1) with false in Hw. change (2 =? 2) with true in Hw.
    cbv beta iota delta [j1_window_ok] in Hw.
    unfold j1f_of, iwbits_of, rt_iwb_ok. cbv zeta.
    change (2 =? 1) with false. change (2 =? 2) with true. change (2 =? 0) with false. cbv beta iota delta [andb].
    pose proof (iwb_choice window b 16 Hw) as Hc. cbv zeta in Hc. lia.
Qed.

Theorem settings_ok : G2_settings.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c0]. destruct (rd8 c0) as [b1 c1]. destruct (rd8 c1) as [b2 c2].
  destruct (rd8 c2) as [b3 c3]. destruct (rd8 c3) as [b4 c4]. destruct (rd8 c4) as [b5 c5].
  cbn [fst].
  pose proof (Z.mod_pos_bound b2 3 ltac:(lia)) as Hf.
  pose proof (Z.mod_pos_bound b0 11 ltac:(lia)). pose proof (Z.mod_pos_bound b1 5 ltac:(lia)).
  pose proof (Z.mod_pos_bound b4 9 ltac:(lia)).
  pose proof (window_ok_of (b2 mod 3) b3 ltac:(lia)) as Hw.
  unfold harness_set; cbn [s_level s_strategy s_format s_window s_wbits s_mem s_iwbits].
  unfold level_of, strategy_of.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hw|].
  split; [apply wbits_ok_of; lia|]. split; [lia|].
  apply iwb_ok_of; [lia | exact Hw].
Qed.
