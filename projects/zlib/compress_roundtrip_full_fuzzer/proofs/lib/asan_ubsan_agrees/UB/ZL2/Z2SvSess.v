(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2SvSess — IH3 context (iii), the starving-anchor S2 chain, step 3 (pc-inflate,           ;       ).

    The session layer over ZL2/Z2SvCall's call relation, after ZL2/Z1fS2k (CALLRELF, CB, STEP) and
    ZL2/I4bSessC (run_cbF):
    - [CALLRELS]: Z2SvCall.call_rel's statement, with I4bS2i's [zcb];
    - [CBS]: Z1fS2k.CB with the end relation [RMin] (the anchor [zf] is a Z_OK leave, not DONE);
    - [STEPS]: one call keeps CBS, unless it has written all of x;
    - [run_cbS]: CBS holds at the end of every session that has written less than x. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bLeave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fEnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2k.
Import ListNotations.
Local Open Scope Z_scope.

(** Z2SvCall.call_rel's statement. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition CALLRELS (F x : list Z) (zf : iw) (Rz D WB : Z) (SI : inflate_state -> Prop) : Prop :=
  forall fl s zs inb A B ao ans s1 zr asked n ym yf, fl <> Z_FINISH ->
    SI s -> inflateStateCheck s = false -> zsok zs -> is_wbits s = WB ->
    0 <= A -> A + zlength inb <= zlength F -> firstn (length inb) (skipn (Z.to_nat A) F) = inb ->
    zlength F < rt_bud -> 0 <= ao -> B + ao <= Rz -> 0 <= B <= zlength x ->
    (is_wsize s = 0 \/ is_wsize s = 2 ^ WB) -> (0 < B -> is_wsize s = 0 -> is_mode s = LENGTH \/ is_mode s = DONE) ->
    StepsN ivar_slow NF n (call_start s (zcb F Rz A B zs)) ym -> dispatch ivar_slow NF ym = ALeave yf ->
    RMin A B yf zf ->
    inflate_p ivar_slow ans s (mkZCall (map (fun v => v mod 256) inb) ao zs) fl = ((s1, zr), asked) ->
    (is_window_blk s <> None \/ ans <> None \/ asked = None) ->
    FutOK D NF (call_start s (zcb F Rz A B zs)) ->
    SI s1 /\ zret_ok zr /\ is_mode s1 <> MEM /\ 0 <= zr_consumed zr <= zlength inb
    /\ (is_window_blk s <> None -> is_window_blk s1 <> None)
    /\ (asked <> None -> exists b g, ans = Some (b, g) /\ is_window_blk s1 = Some b)
    /\ ((zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) /\ zr_output zr = skipn (Z.to_nat B) x
         /\ B + zlength (zr_output zr) = zlength x
        \/ ((zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) /\ 0 <= zr_consumed zr <= zlength inb
            /\ zr_output zr = firstn (length (zr_output zr)) (skipn (Z.to_nat B) x)
            /\ B + zlength (zr_output zr) <= zlength x
            /\ (is_wsize s1 = 0 \/ is_wsize s1 = 2 ^ WB)
            /\ (0 < B + zlength (zr_output zr) -> is_wsize s1 = 0 -> is_mode s1 = LENGTH \/ is_mode s1 = DONE)
            /\ (B + zlength (zr_output zr) = zlength x
                \/ FutOK D NF (call_start s1 (zcb F Rz (A + zr_consumed zr) (B + zlength (zr_output zr)) (zr_strm zr)))
                   /\ exists n1 y1m y1f,
                        StepsN ivar_slow NF n1
                          (call_start s1 (zcb F Rz (A + zr_consumed zr) (B + zlength (zr_output zr)) (zr_strm zr))) y1m
                        /\ dispatch ivar_slow NF y1m = ALeave y1f
                        /\ RMin (A + zr_consumed zr) (B + zlength (zr_output zr)) y1f zf))).

Section SessS.
  Context {ptr : Type}.
  Variables (F x : list Z) (zf : iw) (Rz : Z).
  Variables (D WB : Z).
  Variable SI : inflate_state -> Prop.
  Hypothesis H_SI : forall s, SI s -> inflateStateCheck s = false /\ is_wbits s = WB.
  Hypothesis HF : zlength F + 4 < rt_bud.
  Hypothesis HRz : zlength x <= Rz < 2 ^ 64.
  Hypothesis HCR : CALLRELS F x zf Rz D WB SI.
  Let HF0 : zlength F < rt_bud := ltac:(clear - rtbud_ge__ HF; lia).

  (** The boundary invariant: [A] bytes of F consumed, [B] bytes of x written, and a big twin (all of F's rest,
      room [Rz - B]) whose run ends RMin-related to [zf]. *)
  Definition CBS (i : istate ptr) (u : list Z) (A B : Z) : Prop :=
    SI (ii_x i) /\ zsok (ii_z i)
    /\ (ii_w i <> None -> is_window_blk (ii_x i) <> None)
    /\ (is_wsize (ii_x i) = 0 \/ is_wsize (ii_x i) = 2 ^ WB)
    /\ (0 < B -> is_wsize (ii_x i) = 0 -> is_mode (ii_x i) = LENGTH \/ is_mode (ii_x i) = DONE)
    /\ 0 <= A <= zlength F /\ 0 <= B <= zlength x
    /\ FutOK D NF (call_start (ii_x i) (zcb F Rz A B (ii_z i)))
    /\ exists n ym yf, StepsN ivar_slow NF n (call_start (ii_x i) (zcb F Rz A B (ii_z i))) ym
         /\ dispatch ivar_slow NF ym = ALeave yf /\ RMin A B yf zf.

  Lemma STEPS : forall (i : istate ptr) u A B extra ao pw jw fl, fl <> Z_FINISH ->
    CBS i u A B -> next_ofF F A u extra -> AOk x Rz ao ->
    let '(i1, used, outb, rc, _) := zstep ivar_slow i (u ++ extra) ao (Some (pw, jw)) fl in
    0 <= used <= zlength (u ++ extra)
    /\ firstn (length outb) (skipn (Z.to_nat B) x) = outb /\ B + zlength outb <= zlength x
    /\ (rc = Z_OK \/ rc = Z_BUF_ERROR)
    /\ (B + zlength outb = zlength x
        \/ CBS i1 (skipn (Z.to_nat used) (u ++ extra)) (A + used) (B + zlength outb)).
  Proof.
    intros i u A B extra ao pw jw fl Hfl C (HA0 & HAl & Hpre) (Hao0 & Haox).
    destruct C as (HSI & Hzs & Hwp & Hws & HwsB & HA & HB & HFc & n & ym & yf & SN & Ed & R).
    destruct (H_SI _ HSI) as (Hck & Hwb).
    set (inb := u ++ extra) in *.
    pose proof (zlength_nonneg inb) as Hi0.
    pose proof (zlength_nonneg x) as Hx0.
    assert (Hok : izc_ok inb ao = true).
    { apply izc_ok_of.
      - clear - rtbud_ge__ HAl HA0 HF Hi0. lia.
      - clear - rtbud_ge__ Hx0 Hao0 Haox HRz. lia. }
    destruct (zstep_eff i inb ao pw jw fl Hok) as (ans & s1 & zr & asked & w' & EZ & EP & Hcase).
    rewrite EZ. cbv beta iota.
    assert (Hwin : is_window_blk (ii_x i) <> None \/ ans <> None \/ asked = None).
    { destruct Hcase as [(Hw & _ & _) | [(_ & Ha & _ & _) | (_ & _ & Hk & _)]];
        [left; exact (Hwp Hw) | right; left; exact Ha | right; right; exact Hk]. }
    assert (HBao : B + ao <= Rz) by (clear - rtbud_ge__ HB Haox; lia).
    destruct (HCR fl (ii_x i) (ii_z i) inb A B ao ans s1 zr asked n ym yf Hfl HSI Hck Hzs Hwb HA0 HAl Hpre HF0
                ltac:(clear - rtbud_ge__ Hao0; lia) HBao HB Hws HwsB SN Ed R EP Hwin HFc)
      as (SI1 & ZR1 & Hs1 & Hcons & Wb1 & Wb2 & [(E1 & E2 & E3) | MID]).
    - (* the call wrote all of x *)
      split; [exact Hcons|]. split; [rewrite E2; apply firstn_all|].
      split; [clear - rtbud_ge__ E3; lia|]. split; [exact E1|]. left. exact E3.
    - destruct MID as (M1 & M2 & M3 & M4 & M5 & M6 & MQ).
      assert (Hw1 : w' <> None -> is_window_blk s1 <> None).
      { destruct Hcase as [(Hw & _ & ->) | [(_ & _ & Hk & ->) | (_ & _ & _ & ->)]].
        - intros _. exact (Wb1 (Hwp Hw)).
        - intros _. destruct (Wb2 Hk) as (b & g & _ & Eb). rewrite Eb. discriminate.
        - intros X. exfalso. apply X. reflexivity. }
      pose proof (zlength_nonneg (zr_output zr)) as Ho0.
      split; [exact Hcons|]. split; [symmetry; exact M3|]. split; [exact M4|]. split; [exact M1|].
      destruct MQ as [MQ | (HFn & n1 & y1m & y1f & S1 & E1 & R1)]; [left; exact MQ | right].
      unfold CBS. cbn [ii_x ii_z ii_w].
      split; [exact SI1|]. split; [exact (zret_ok_zsok zr ZR1)|]. split; [exact Hw1|]. split; [exact M5|].
      split; [exact M6|]. split; [clear - rtbud_ge__ HA0 Hcons HAl Hi0; lia|]. split; [clear - rtbud_ge__ HB M4 Ho0; lia|].
      split; [exact HFn|]. exists n1, y1m, y1f. split; [exact S1|]. split; [exact E1 | exact R1].
  Qed.
End SessS.

Section InductionS.
  Context {ptr : Type}.
  Variables (F x : list Z).
  Variable CB : istate ptr -> list Z -> Z -> Z -> Prop.
  Variable AOk' : Z -> Prop.
  Variable FlOk : Z -> Prop.

  Hypothesis STEP : forall i u A B extra ao pw jw fl, FlOk fl ->
    CB i u A B -> next_ofF F A u extra -> AOk' ao ->
    let '(i1, used, outb, rc, _) := zstep ivar_slow i (u ++ extra) ao (Some (pw, jw)) fl in
    0 <= used <= zlength (u ++ extra)
    /\ firstn (length outb) (skipn (Z.to_nat B) x) = outb /\ B + zlength outb <= zlength x
    /\ (rc = Z_OK \/ rc = Z_BUF_ERROR)
    /\ (B + zlength outb = zlength x \/ CB i1 (skipn (Z.to_nat used) (u ++ extra)) (A + used) (B + zlength outb)).

  (** CB at the end of a session that has written less than x. *)
  Theorem run_cbS : forall ops i u A B i' u' codes outs,
    CB i u A B -> 0 <= A -> A + zlength u + zlength (zfed ops) <= zlength F ->
    firstn (length (u ++ zfed ops)) (skipn (Z.to_nat A) F) = u ++ zfed ops ->
    Forall (fun o => AOk' (zf_ao o)) ops -> Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i u ops = (i', u', codes, outs) -> B + zlength outs < zlength x ->
    exists A', CB i' u' A' (B + zlength outs) /\ A' + zlength u' = A + zlength u + zlength (zfed ops).
  Proof.
    induction ops as [|o ops IH]; intros i u A B i' u' codes outs C HA HL HP Hao Hal Hfl E Hlt.
    - cbn [zrun] in E. injection E as <- <- <- <-. exists A.
      change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. split; [exact C|].
      change (zlength (zfed (@nil (@ziopF ptr)))) with 0. lia.
    - inversion Hao as [|o' os' Hao1 Haos]; subst. inversion Hal as [|o' os' Hal1 Hals]; subst.
      inversion Hfl as [|o' os' Hfl1 Hfls]; subst.
      destruct (zf_alloc o) as [[pw jw]|] eqn:Al; [| contradiction].
      assert (Hfed : zfed (o :: ops) = zf_extra o ++ zfed ops) by reflexivity.
      rewrite Hfed in HL, HP. rewrite zlength_app in HL.
      assert (NX : next_ofF F A u (zf_extra o)).
      { split; [exact HA|]. split; [rewrite zlength_app; pose proof (zlength_nonneg (zfed ops)); lia|].
        rewrite app_assoc in HP. exact (firstn_app_prefixF _ _ _ HP). }
      pose proof (STEP i u A B (zf_extra o) (zf_ao o) pw jw (zf_fl o) Hfl1 C NX Hao1) as ST.
      cbn [zrun] in E. rewrite Al in E.
      destruct (zstep ivar_slow i (u ++ zf_extra o) (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[i1 used] outb] rc] msg].
      cbn -[zrun zstep] in E.
      destruct (zrun ivar_slow i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) ops) as [[[i2 u2] codes2] out2] eqn:E2.
      cbn -[zrun zstep] in E. injection E as <- <- <- <-.
      rewrite zlength_app in Hlt. pose proof (zlength_nonneg out2) as Ho2.
      destruct ST as (Hu & Ho & HoB & Hrc & [Hfull | C1]); [exfalso; lia|].
      set (inb := u ++ zf_extra o) in *.
      assert (Hinb : zlength inb = zlength u + zlength (zf_extra o)) by (unfold inb; apply zlength_app).
      assert (Hu1 : zlength (skipn (Z.to_nat used) inb) = zlength inb - used) by (apply zlength_skipn_leF; lia).
      destruct (IH i1 (skipn (Z.to_nat used) inb) (A + used) (B + zlength outb) i2 u2 codes2 out2 C1
                  ltac:(lia) ltac:(rewrite Hu1; lia)
                  ltac:(replace (Z.to_nat (A + used)) with (Z.to_nat A + Z.to_nat used)%nat by lia;
                        apply firstn_skipn_shiftF; [unfold zlength in Hu; lia | rewrite app_assoc in HP; exact HP])
                  Haos Hals Hfls E2 ltac:(lia)) as (A' & C' & HA').
      exists A'. rewrite zlength_app, Z.add_assoc. split; [exact C'|].
      rewrite Hfed, zlength_app. rewrite HA', Hu1, Hinb. lia.
  Qed.

  Corollary S2_coreS_cb : forall i0' ops i' u codes outs, CB i0' [] 0 0 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => AOk' (zf_ao o)) ops -> Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => FlOk (zf_fl o)) ops ->
    zrun ivar_slow i0' [] ops = (i', u, codes, outs) -> zlength outs < zlength x ->
    exists A', CB i' u A' (zlength outs) /\ A' + zlength u = zlength (zfed ops).
  Proof.
    intros i0' ops i' u codes outs C (rest & Hr) Hao Hal Hfl E Hlt.
    assert (HL : 0 + zlength (@nil Z) + zlength (zfed ops) <= zlength F)
      by (rewrite <- Hr, zlength_app, (@zlength_nil Z); pose proof (zlength_nonneg rest); lia).
    assert (HP : firstn (length ([] ++ zfed ops)) (skipn (Z.to_nat 0) F) = [] ++ zfed ops).
    { change (Z.to_nat 0) with O. rewrite skipn_O, app_nil_l.
      rewrite <- Hr, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
    destruct (run_cbS ops i0' [] 0 0 i' u codes outs C ltac:(lia) HL HP Hao Hal Hfl E ltac:(lia))
      as (A' & C' & H1).
    exists A'. rewrite Z.add_0_l in C'. split; [exact C'|]. rewrite (@zlength_nil Z) in H1. lia.
  Qed.
End InductionS.

(** RMin's reflexivity. *)
Lemma rmin_refl : forall y, 0 <= ir_put (w_r y) -> 0 <= ir_next (w_r y) -> 0 <= ir_have (w_r y) < rt_bud ->
  0 <= ir_left (w_r y) -> RMin 0 0 y y.
Proof.
  intros y Hp Hn Hh Hl. constructor.
  - symmetry. apply patch_self.
  - lia.
  - reflexivity.
  - lia.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - reflexivity.
  - intros i _. rewrite Z.add_0_r. reflexivity.
  - intros j _. rewrite Z.add_0_r. reflexivity.
  - lia.
  - reflexivity.
  - lia.
  - lia.
  - split; [exact Hn|]. split; [lia | exact Hl].
Qed.

End RtBudS.
