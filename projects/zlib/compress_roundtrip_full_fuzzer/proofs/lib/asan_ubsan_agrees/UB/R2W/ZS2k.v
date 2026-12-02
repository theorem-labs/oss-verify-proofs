(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2k — the session's step over the one-call relation (pc-inflate,           ; Z1's S2, piece 4)

    - [zs_step_eff]: a session call with a window grant at hand is one inflate_p call, with one of three answers
      (window already there / granted now / not asked for);
    - [CB] / [CE]: the boundary invariant (a big twin whose run ends RelHC-related to the one call's end [zf]) and the
      ended state;
    - [STEP] / [STEP_END] / [CB_lt] / [CB_B]: ZS2e's induction hypotheses, from [CALLREL] (UB.R2W.ZS2i.call_rel's statement,
      taken here as a hypothesis so that this file carries one premise instead of        's eighteen). *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** The window question the exit asks does not depend on the answer it is given. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma asked_indep : forall iv ans1 ans2 s zc fl, snd (inflate_p iv ans1 s zc fl) = snd (inflate_p iv ans2 s zc fl).
Proof.
  intros iv ans1 ans2 s zc fl. unfold inflate_p. destruct (inflateStateCheck s); [reflexivity|].
  cbv zeta. destruct (inf_loop iv fl _) as [[|rc] w]; [| reflexivity].
  unfold inf_leave_p. cbv zeta. destruct (leave_need _ _ _ _); [| reflexivity].
  destruct (is_window_blk _); reflexivity.
Qed.

Lemma zs_step_eff {ptr} : forall (i : istate ptr) inb ao pw jw, izc_ok inb ao = true ->
  exists ans s1 zr asked w',
    zs_step i inb ao (Some (pw, jw))
      = (mkIState s1 (zr_strm zr) (ii_s i) w', zr_consumed zr, zr_output zr, zr_rc zr, imsg (zs_msg (zr_strm zr)))
    /\ inflate_p ivar_slow ans (ii_x i) (izc i inb ao) NF = ((s1, zr), asked)
    /\ ((ii_w i <> None /\ ans = None /\ w' = ii_w i)
        \/ (ii_w i = None /\ ans <> None /\ asked <> None /\ w' = Some pw)
        \/ (ii_w i = None /\ ans = None /\ asked = None /\ w' = None)).
Proof.
  intros i inb ao pw jw Hok. unfold zs_step. rewrite Hok. cbn [negb].
  destruct (inflate_p ivar_slow None (ii_x i) (izc i inb ao) NF) as [[s0 zr0] asked0] eqn:E0.
  destruct (ii_w i) as [w|] eqn:Ew.
  - exists None, s0, zr0, asked0, (Some w). split; [reflexivity|]. split; [exact E0|].
    left. split; [discriminate|]. split; reflexivity.
  - cbn [snd fst]. destruct asked0 as [k|].
    + destruct (inflate_p ivar_slow (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) NF) as [[s1 zr1] asked1] eqn:E1.
      exists (Some (IB_WINDOW, jorc jw)), s1, zr1, asked1, (Some pw). split; [reflexivity|]. split; [exact E1|].
      right; left. split; [reflexivity|]. split; [discriminate|]. split; [| reflexivity].
      pose proof (asked_indep ivar_slow (Some (IB_WINDOW, jorc jw)) None (ii_x i) (izc i inb ao) NF) as AI.
      rewrite E1, E0 in AI. cbn [snd] in AI. rewrite AI. discriminate.
    + exists None, s0, zr0, None, None. split; [reflexivity|]. split; [exact E0|].
      right; right. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** UB.R2W.ZS2i.call_rel's statement. *)
Definition CALLREL (F x : list Z) (zf : iw) (Rz D WB : Z) (SI : inflate_state -> Prop) : Prop :=
  forall s zs inb A B ao ans s1 zr asked n ym yf,
    SI s -> inflateStateCheck s = false -> zsok zs -> is_wbits s = WB ->
    0 <= A -> A + zlength inb <= zlength F -> firstn (length inb) (skipn (Z.to_nat A) F) = inb ->
    zlength F < rt_bud -> 0 <= ao -> B + ao <= Rz -> 0 <= B <= zlength x ->
    (is_wsize s = 0 \/ is_wsize s = 2 ^ WB) -> (0 < B -> is_wsize s = 0 -> is_mode s = LENGTH \/ is_mode s = DONE) ->
    StepsN ivar_slow NF n (call_start s (zcb F Rz A B zs)) ym -> dispatch ivar_slow NF ym = ALeave yf ->
    RelHC A B yf zf ->
    inflate_p ivar_slow ans s (mkZCall (map (fun v => v mod 256) inb) ao zs) NF = ((s1, zr), asked) ->
    (is_window_blk s <> None \/ ans <> None \/ asked = None) ->
    FutOK D NF (call_start s (zcb F Rz A B zs)) ->
    SI s1 /\ zret_ok zr /\ is_mode s1 <> MEM /\ 0 <= zr_consumed zr <= zlength inb
    /\ (is_window_blk s <> None -> is_window_blk s1 <> None)
    /\ (asked <> None -> exists b g, ans = Some (b, g) /\ is_window_blk s1 = Some b)
    /\ ((zr_rc zr = Z_STREAM_END /\ zr_consumed zr = zlength F - A /\ zr_output zr = skipn (Z.to_nat B) x
         /\ is_mode s1 = DONE)
        \/ ((zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) /\ 0 <= zr_consumed zr <= zlength inb
            /\ (A + zlength inb = zlength F -> zr_consumed zr = zlength inb -> False)
            /\ zr_output zr = firstn (length (zr_output zr)) (skipn (Z.to_nat B) x)
            /\ B + zlength (zr_output zr) <= zlength x
            /\ (is_wsize s1 = 0 \/ is_wsize s1 = 2 ^ WB)
            /\ (0 < B + zlength (zr_output zr) -> is_wsize s1 = 0 -> is_mode s1 = LENGTH \/ is_mode s1 = DONE)
            /\ FutOK D NF (call_start s1 (zcb F Rz (A + zr_consumed zr) (B + zlength (zr_output zr)) (zr_strm zr)))
            /\ exists n1 y1m y1f,
                 StepsN ivar_slow NF n1
                   (call_start s1 (zcb F Rz (A + zr_consumed zr) (B + zlength (zr_output zr)) (zr_strm zr))) y1m
                 /\ dispatch ivar_slow NF y1m = ALeave y1f
                 /\ RelHC (A + zr_consumed zr) (B + zlength (zr_output zr)) y1f zf)).

Section Sess.
  Context {ptr : Type}.
  Variables (F x : list Z) (zf : iw) (Rz : Z).
  (** I4a: the distance bound D and the session's window WB. *)
  Variables (D WB : Z).
  Variable SI : inflate_state -> Prop.
  Hypothesis H_SI : forall s, SI s -> inflateStateCheck s = false /\ is_wbits s = WB.
  Hypothesis HF : zlength F + 4 < rt_bud.     (* route (b): izc_ok leaves 4 bytes of room (         ) *)
  Hypothesis HRz : zlength x <= Rz < 2 ^ 64.
  Hypothesis HCR : CALLREL F x zf Rz D WB SI.
  Let HF0 : zlength F < rt_bud := ltac:(clear - rtbud_ge__ HF; lia).   (* CALLREL keeps the plain bound *)

  (** The boundary invariant: [A] bytes of F consumed, [B] bytes of x written, and a big twin (all of F's rest,
      room [Rz - B]) whose run ends RelHC-related to [zf]. *)
  Definition CB (i : istate ptr) (u : list Z) (A B : Z) : Prop :=
    SI (ii_x i) /\ zsok (ii_z i)
    /\ (ii_w i <> None -> is_window_blk (ii_x i) <> None)
    /\ (is_wsize (ii_x i) = 0 \/ is_wsize (ii_x i) = 2 ^ WB)
    /\ (0 < B -> is_wsize (ii_x i) = 0 -> is_mode (ii_x i) = LENGTH \/ is_mode (ii_x i) = DONE)
    /\ 0 <= A <= zlength F /\ 0 <= B <= zlength x
    /\ (u = [] -> A < zlength F)
    /\ FutOK D NF (call_start (ii_x i) (zcb F Rz A B (ii_z i)))
    /\ exists n ym yf, StepsN ivar_slow NF n (call_start (ii_x i) (zcb F Rz A B (ii_z i))) ym
         /\ dispatch ivar_slow NF ym = ALeave yf /\ RelHC A B yf zf.

  (** After the end: DONE, and the window pointer is backed by a window. *)
  Definition CE (i : istate ptr) (u : list Z) : Prop :=
    is_mode (ii_x i) = DONE /\ inflateStateCheck (ii_x i) = false
    /\ (ii_w i <> None -> is_window_blk (ii_x i) <> None).

  Definition AOk (ao : Z) : Prop := 0 < ao /\ zlength x + ao <= Rz.

  (* route (b) (         ): izc_ok's input test leaves 4 bytes of room, so the premise does too *)
  Lemma izc_ok_of : forall (inb : list Z) ao, zlength inb + 4 < rt_bud -> 0 <= ao < 2 ^ 64 -> izc_ok inb ao = true.
  Proof.
    intros inb ao H1 H2. unfold izc_ok.
    (* U twin: izc_ok tests 2^64 (IRealSU); the 2^32 premises still give it *)
    destruct (Z.ltb_spec (Z.of_nat (length inb) + 4) (rt_bud)) as [L1 | L1]; [| exfalso; unfold zlength in H1; lia].
    destruct (Z.leb_spec 0 ao) as [L2 | L2]; [| exfalso; lia].
    destruct (Z.ltb_spec ao (2 ^ 64)) as [L3 | L3]; [reflexivity | exfalso; lia].
  Qed.

  Lemma STEP : forall (i : istate ptr) u A B extra ao pw jw,
    CB i u A B -> next_of F A u extra -> AOk ao ->
    let '(i1, used, outb, rc, _) := zs_step i (u ++ extra) ao (Some (pw, jw)) in
    0 <= used <= zlength (u ++ extra)
    /\ firstn (length outb) (skipn (Z.to_nat B) x) = outb /\ B + zlength outb <= zlength x
    /\ ((rc = Z_OK \/ rc = Z_BUF_ERROR) /\ CB i1 (skipn (Z.to_nat used) (u ++ extra)) (A + used) (B + zlength outb)
        /\ (A + zlength (u ++ extra) = zlength F -> used = zlength (u ++ extra) -> False)
        \/ rc = Z_STREAM_END /\ A + used = zlength F /\ used = zlength (u ++ extra) /\ B + zlength outb = zlength x
           /\ CE i1 (skipn (Z.to_nat used) (u ++ extra))).
  Proof.
    intros i u A B extra ao pw jw C (HA0 & HAl & Hpre) (Hao0 & Haox).
    destruct C as (HSI & Hzs & Hwp & Hws & HwsB & HA & HB & Hlt & HFc & n & ym & yf & SN & Ed & R).
    destruct (H_SI _ HSI) as (Hck & Hwb).
    set (inb := u ++ extra) in *.
    pose proof (zlength_nonneg inb) as Hi0.
    pose proof (zlength_nonneg x) as Hx0.
    assert (Hok : izc_ok inb ao = true).
    { apply izc_ok_of.
      - clear - rtbud_ge__ HAl HA0 HF Hi0. lia.
      - clear - rtbud_ge__ Hx0 Hao0 Haox HRz. lia. }
    destruct (zs_step_eff i inb ao pw jw Hok) as (ans & s1 & zr & asked & w' & EZ & EP & Hcase).
    rewrite EZ. cbv beta iota.
    assert (Hwin : is_window_blk (ii_x i) <> None \/ ans <> None \/ asked = None).
    { destruct Hcase as [(Hw & _ & _) | [(_ & Ha & _ & _) | (_ & _ & Hk & _)]];
        [left; exact (Hwp Hw) | right; left; exact Ha | right; right; exact Hk]. }
    assert (HBao : B + ao <= Rz) by (clear - rtbud_ge__ HB Haox; lia).
    destruct (HCR (ii_x i) (ii_z i) inb A B ao ans s1 zr asked n ym yf HSI Hck Hzs Hwb HA0 HAl Hpre HF0
                ltac:(clear - rtbud_ge__ Hao0; lia) HBao HB Hws HwsB SN Ed R EP Hwin HFc)
      as (SI1 & ZR1 & Hs1 & Hcons & Wb1 & Wb2 & [(E1 & E2 & E3 & E4) | MID]).
    - (* the call ended the stream *)
      assert (Hw1 : w' <> None -> is_window_blk s1 <> None).
      { destruct Hcase as [(Hw & _ & ->) | [(_ & _ & Hk & ->) | (_ & _ & _ & ->)]].
        - intros _. exact (Wb1 (Hwp Hw)).
        - intros _. destruct (Wb2 Hk) as (b & g & _ & Eb). rewrite Eb. discriminate.
        - intros X. exfalso. apply X. reflexivity. }
      assert (Hx : zlength (skipn (Z.to_nat B) x) = zlength x - B) by (apply zlen_skipn; exact HB).
      split; [exact Hcons|]. split; [rewrite E3; apply firstn_all|].
      split; [rewrite E3, Hx; clear - rtbud_ge__ HB; lia|].
      right. split; [exact E1|]. split; [clear - rtbud_ge__ E2 HA0; lia|].
      split; [clear - rtbud_ge__ E2 Hcons HAl; lia|]. split; [rewrite E3, Hx; clear; lia|].
      unfold CE. cbn [ii_x ii_w]. split; [exact E4|]. split; [exact (proj1 (H_SI s1 SI1)) | exact Hw1].
    - (* the call stopped in the middle *)
      destruct MID as (M1 & M2 & Md & M3 & M4 & M5 & M6 & HFn & n1 & y1m & y1f & S1 & E1 & R1).
      assert (Hw1 : w' <> None -> is_window_blk s1 <> None).
      { destruct Hcase as [(Hw & _ & ->) | [(_ & _ & Hk & ->) | (_ & _ & _ & ->)]].
        - intros _. exact (Wb1 (Hwp Hw)).
        - intros _. destruct (Wb2 Hk) as (b & g & _ & Eb). rewrite Eb. discriminate.
        - intros X. exfalso. apply X. reflexivity. }
      pose proof (zlength_nonneg (zr_output zr)) as Ho0.
      split; [exact Hcons|]. split; [symmetry; exact M3|]. split; [exact M4|].
      left. split; [exact M1|]. split; [| exact Md].
      unfold CB. cbn [ii_x ii_z ii_w].
      split; [exact SI1|]. split; [exact (zret_ok_zsok zr ZR1)|]. split; [exact Hw1|]. split; [exact M5|].
      split; [exact M6|]. split; [clear - rtbud_ge__ HA0 Hcons HAl Hi0; lia|]. split; [clear - rtbud_ge__ HB M4 Ho0; lia|].
      split.
      + intros Hu.
        assert (Hl : zlength inb <= zr_consumed zr).
        { apply (f_equal (@length Z)) in Hu. rewrite length_skipn in Hu. cbn [length] in Hu.
          unfold zlength. clear - rtbud_ge__ Hu Hcons. lia. }
        destruct (Z.eq_dec (A + zlength inb) (zlength F)) as [Hf | Hf].
        * exfalso. apply (Md Hf). clear - rtbud_ge__ Hl Hcons. lia.
        * clear - rtbud_ge__ Hf Hl Hcons HAl. lia.
      + split; [exact HFn|]. exists n1, y1m, y1f. split; [exact S1|]. split; [exact E1 | exact R1].
  Qed.

  Lemma STEP_END : forall (i : istate ptr) ao pw jw, CE i [] -> AOk ao ->
    let '(i1, used, outb, rc, _) := zs_step i [] ao (Some (pw, jw)) in
    used = 0 /\ outb = [] /\ rc = Z_STREAM_END /\ CE i1 [].
  Proof.
    intros i ao pw jw (Hd & Hck & Hwp) (Hao0 & Haox).
    pose proof (zlength_nonneg x) as Hx0.
    assert (Hok : izc_ok [] ao = true) by (apply izc_ok_of; [unfold zlength; cbn [length Z.of_nat]; lia | clear - rtbud_ge__ Hx0 Hao0 Haox HRz; lia]).
    destruct (zs_step_eff i [] ao pw jw Hok) as (ans & s1 & zr & asked & w' & EZ & EP & Hcase).
    rewrite EZ. cbv beta iota.
    rewrite (inflate_p_unf ivar_slow ans (ii_x i) (izc i [] ao) NF Hck) in EP.
    set (V0 := call_start (ii_x i) (izc i [] ao)) in EP.
    assert (M0 : is_mode (w_s V0) = DONE) by (unfold V0; rewrite cs_mode; [exact Hd | rewrite Hd; discriminate]).
    pose proof (disp_done NF V0 M0) as D0.
    assert (Hfu : (0 < Z.to_nat (gfuel V0))%nat).
    { destruct (cs_ic (ii_x i) (izc i [] ao)) as (_ & _ & _ & I4 & _ & I6). fold V0 in I4, I6.
      assert (G : 0 < gfuel V0).
      { unfold gfuel. rewrite I4, I6. change (zc_avail_out (izc i [] ao)) with ao.
        change (zlength (zc_input (izc i [] ao))) with 0. clear - rtbud_ge__ Hao0. lia. }
      clear - rtbud_ge__ G. lia. }
    pose proof (proj1 (loop_end ivar_slow NF 0 V0 V0 (SN0 _ _ _) Hfu) _ D0) as EL.
    rewrite EL in EP. cbv beta iota in EP.
    set (V1 := wset_r V0 (irset_ret (w_r V0) Z_STREAM_END)) in EP.
    assert (M1 : is_mode (w_s V1) = DONE) by exact M0.
    assert (Wb : is_window_blk (w_s V1) = is_window_blk (ii_x i)) by exact (proj1 (win_start (ii_x i) (izc i [] ao))).
    assert (Hwin : is_window_blk (w_s V1) <> None \/ ans <> None \/ asked = None).
    { rewrite Wb. destruct Hcase as [(Hw & _ & _) | [(_ & Ha & _ & _) | (_ & _ & Hk & _)]];
        [left; exact (Hwp Hw) | right; left; exact Ha | right; right; exact Hk]. }
    assert (Hm1 : is_mode (w_s V1) <> MEM) by (rewrite M1; discriminate).
    assert (Hs1 : is_mode s1 <> MEM) by exact (inf_leave_mem2 ans NF V1 s1 zr asked EP Hm1 Hwin).
    destruct (inf_leave_fields ans NF V1 s1 zr asked EP Hs1 Hm1) as (L1 & L2 & L3 & L4).
    destruct (leave_keep ans NF V1 s1 zr asked EP Hs1) as (_ & _ & _ & _ & LK5 & LK6).
    assert (Rt : ir_ret (w_r V1) = Z_STREAM_END) by reflexivity.
    split; [rewrite L1; reflexivity|]. split; [rewrite L2; reflexivity|].
    split; [destruct L3 as [L3 | (_ & L3)]; [rewrite L3; exact Rt | rewrite Rt in L3; discriminate L3]|].
    unfold CE. cbn [ii_x ii_w]. split; [rewrite L4; exact M1|].
    split; [unfold inflateStateCheck; rewrite L4, M1; reflexivity|].
    destruct Hcase as [(Hw & _ & ->) | [(_ & _ & Hk & ->) | (_ & _ & _ & ->)]].
    - intros _. rewrite (LK5 ltac:(rewrite Wb; exact (Hwp Hw))), Wb. exact (Hwp Hw).
    - intros _. destruct (LK6 Hk) as (b & g & _ & Eb). rewrite Eb. discriminate.
    - intros X. exfalso. apply X. reflexivity.
  Qed.

  Lemma CB_lt : forall (i : istate ptr) u A B, CB i u A B -> u = [] -> A < zlength F.
  Proof. intros i u A B C Hu. destruct C as (_ & _ & _ & _ & _ & _ & _ & H & _). exact (H Hu). Qed.

  Lemma CB_B : forall (i : istate ptr) u A B, CB i u A B -> 0 <= B <= zlength x.
  Proof. intros i u A B C. destruct C as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
End Sess.

End RtBudS.
