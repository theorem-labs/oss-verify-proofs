(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2IH3iiS — IH3 (ii) over K + 1 = 512 calls at every flush, at the slow machine (pc-inflate,           ,
    DRAFT r0). After a session that fed all of F, read it all and did not end, 512 more no-input calls give a byte
    or answer Z_STREAM_END.

    Why. A non-moving Z_NO_FLUSH / Z_SYNC_FLUSH call there is impossible (Z2IH3ii.ii_slow_step). A non-moving
    Z_BLOCK / Z_TREES call does not end on a stall (Z2IH3ii.CB_not_stall), so by        's form (C) it stops and
    lowers bphi; bphi is below 512 (       's (d0)). Both of        's facts are NAMED HYPOTHESES here, stated as in
    his notes of        /        (form C with its erratum premise) and Z2BTStmt          ((d0)), until his files
    land; [bphi] / [bt_stop] are                      word for word. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Call.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRet.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Fin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Close.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZLeaveUI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31C.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2k.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3ii.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3iiR.
Import ListNotations.
Local Open Scope Z_scope.

(** **        's measure and facts (copied; named hypotheses below) *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition bphi (s : inflate_state) : Z := 8 * is_bits s + mrank (is_mode s).
Definition bt_stop (m : Z) : Prop := m = TYPE \/ m = LEN_ \/ m = COPY_.

Definition BT_RANGE : Prop := forall st, UI st -> 0 <= bphi st < 512.

Definition BT_STOP_DECR_S : Prop :=
  forall iv ans st zc fl s1 zr asked,
    iv_flush_exits iv = true ->
    UI st -> zcall_ok zc -> WCL st -> inflateStateCheck st = false ->
    (fl = Z_BLOCK \/ fl = Z_TREES) ->
    inflate_p iv ans st zc fl = ((s1, zr), asked) ->
    (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) ->
    zr_consumed zr = 0 -> zlength (zr_output zr) = 0 ->
    1 <= zc_avail_out zc ->
    zlength (zc_input zc) < 2 ^ 32 -> zc_avail_out zc < 2 ^ 32 ->
    ~ SCN s1 (is_hold s1) (is_bits s1) ->
    bt_stop (is_mode s1) /\ bphi s1 < bphi st.

(** ** The count of non-moving calls at the end of the input *)

Section Seq.
Context {ptr : Type}.
Variables (F x : list Z) (zf : iw) (Rz D WB : Z).
Hypothesis HWB : 0 < WB.
Hypothesis HCR : Z1fS2k.CALLRELF F x zf Rz D WB (SIzF WB).
Hypothesis HF4 : zlength F + 4 < rt_bud.
Hypothesis HRz : zlength x <= Rz < 2 ^ 64.
Hypothesis HD : is_mode (w_s zf) = DONE.
Hypothesis HC : BT_STOP_DECR_S.
Hypothesis HR : BT_RANGE.

Definition OKOP (o : @ziopF ptr) : Prop :=
  Z1fS2k.AOk x Rz (zf_ao o) /\ zf_extra o = [] /\ zf_alloc o <> None /\ zf_fl o <> Z_FINISH /\ zf_ao o < 2 ^ 32.

Lemma UI_ranges : forall s, UI s -> 0 <= is_bits s /\ 0 <= is_length s.
Proof.
  intros s ((SR & _) & _). unfold SRNGq in SR.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hb & Hl & _). lia.
Qed.

Lemma seq_bound : forall (more : list (@ziopF ptr)) (j : istate ptr) B j' u' c2 o2,
  Z1fS2k.CB F x zf Rz D WB (SIzF WB) j [] (zlength F) B ->
  Forall OKOP more ->
  zrun ivar_slow j [] more = (j', u', c2, o2) -> o2 = [] -> ~ In Z_STREAM_END c2 ->
  Z.of_nat (length more) <= bphi (ii_x j).
Proof.
  induction more as [|o more IH]; intros j B j' u' c2 o2 C Hops Er Ho NE.
  - pose proof C as C0. unfold Z1fS2k.CB in C0. destruct C0 as ((HU & _) & _).
    pose proof (HR _ HU). cbn [length Z.of_nat]. lia.
  - pose proof C as C0. unfold Z1fS2k.CB in C0. destruct C0 as ((HU & _ & _ & Hwb) & Hzs & _ & _ & _ & _ & HBx & _).
    pose proof (Forall_inv Hops) as (Hao & Hext & Hal & Hfl & Hao32). pose proof (Forall_inv_tail Hops) as Hops'.
    destruct (zf_alloc o) as [[pw jw]|] eqn:EA; [| exfalso; apply Hal; reflexivity].
    cbn [zrun] in Er. rewrite EA, Hext in Er. cbn [app] in Er.
    destruct (zstep ivar_slow j [] (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[j1 used] outb] rc] m] eqn:E.
    destruct (zrun ivar_slow j1 (skipn (Z.to_nat used) []) more) as [[[j2 u2] c3] o3] eqn:E2.
    injection Er as Ej Eu Ec Eo. subst c2 o2.
    apply app_eq_nil in Ho as [Hob Ho3]. subst outb.
    assert (Hrc_end : rc <> Z_STREAM_END) by (intros X; apply NE; left; exact X).
    assert (NE3 : ~ In Z_STREAM_END c3) by (intros X; apply NE; right; exact X).
    assert (Hnx : next_ofF F (zlength F) [] []).
    { unfold next_ofF. cbn [app]. split; [apply zlength_nonneg|]. split; [unfold zlength; cbn [length Z.of_nat]; lia | reflexivity]. }
    pose proof (Z1fS2k.STEP F x zf Rz D WB (SIzF WB) (SIzF_chk WB) HF4 HRz HCR j [] (zlength F) B [] (zf_ao o) pw jw
                  (zf_fl o) Hfl C Hnx Hao) as ST.
    cbn [app] in ST. rewrite E in ST.
    destruct ST as (Hu & _ & _ & [(Hrc & C1) | (Hend & _)]); [| exfalso; exact (Hrc_end Hend)].
    assert (Hu0 : used = 0) by (unfold zlength in Hu; cbn [length Z.of_nat] in Hu; lia). subst used.
    cbn [skipn] in C1. rewrite Z.add_0_r in C1. unfold zlength in C1 at 2. cbn [length Z.of_nat] in C1.
    rewrite Z.add_0_r in C1.
    destruct (Z.eq_dec (zf_fl o) Z_BLOCK) as [FB | FB]; [| destruct (Z.eq_dec (zf_fl o) Z_TREES) as [FT | FT]].
    3:{ exfalso. destruct (Z2IH3ii.ii_slow_step F x zf Rz D WB j B (zf_ao o) pw jw (zf_fl o) j1 0 [] rc m HWB HCR HF4
                             HRz HD C Hao Hfl FB FT E) as [X | X]; [exact (Hrc_end X) | apply X; reflexivity]. }
    all: assert (FBT : zf_fl o = Z_BLOCK \/ zf_fl o = Z_TREES) by (first [left; exact FB | right; exact FT]).
    all: destruct Hao as (Hao0 & Haox).
    all: assert (Hok : izc_ok [] (zf_ao o) = true)
           by (apply Z1fS2k.izc_ok_of; [unfold zlength; cbn [length Z.of_nat]; lia | lia]).
    all: destruct (I4bS2k.zstep_eff j [] (zf_ao o) pw jw (zf_fl o) Hok) as (ans & s1 & zr & asked & w' & EZ & EP & _).
    all: rewrite EZ in E; injection E as Ei Eu2 Eo2 Erc _.
    all: assert (HZ : zcall_ok (izc j [] (zf_ao o)))
           by (apply zcall_ok_mk; [exact (Forall_nil _) | unfold zlength; cbn [map length Z.of_nat]; lia | lia | exact Hzs]).
    all: assert (HW : WCL (ii_x j)) by (unfold WCL; intros X; exfalso; lia).
    all: assert (Hck : inflateStateCheck (ii_x j) = false) by exact (proj1 (SIzF_chk WB _ (proj1 C))).
    all: assert (Hrc' : zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) by (rewrite Erc; exact Hrc).
    all: assert (NS : ~ SCN s1 (is_hold s1) (is_bits s1)).
    all: try (intros X;
              assert (C1' : Z1fS2k.CB F x zf Rz D WB (SIzF WB) j1 [] (zlength F) B) by exact C1;
              pose proof C1' as C2; unfold Z1fS2k.CB in C2; destruct C2 as ((HU1 & _) & _);
              rewrite <- Ei in HU1; cbn [ii_x] in HU1;
              destruct (UI_ranges s1 HU1) as (Hb1 & Hl1);
              apply (Z2IH3ii.CB_not_stall F x zf Rz D WB (SIzF WB) j1 B C1' HD ltac:(lia));
              rewrite <- Ei; cbn [ii_x]; split; [exact X | split; [exact Hb1 | exact Hl1]]).
    all: destruct (HC ivar_slow ans (ii_x j) (izc j [] (zf_ao o)) (zf_fl o) s1 zr asked eq_refl HU HZ HW Hck FBT EP
                     Hrc' Eu2 ltac:(rewrite Eo2; reflexivity) ltac:(cbn [izc zc_avail_out]; lia) ltac:(cbn [izc zc_input map]; unfold zlength; cbn [length Z.of_nat]; lia)
                     ltac:(cbn [izc zc_avail_out]; lia) NS) as (_ & Hdec).
    all: pose proof (IH j1 B j2 u2 c3 o3 C1 Hops' E2 Ho3 NE3) as IH1.
    all: rewrite <- Ei in IH1; cbn [ii_x] in IH1.
    all: cbn [length]; rewrite Nat2Z.inj_succ; lia.
Qed.

End Seq.

(** ** At the slow machine, sessions without Z_FINISH *)

Theorem ii_slow_seq : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  BT_STOP_DECR_S -> BT_RANGE ->
  forall (ptr : Type) (i : istate ptr) (F x : list Z) (ops more : list (@ziopF ptr)) (i' : istate ptr)
    (codes outs : list Z) i'' u'' codes2 outs2,
    Z1fS2n31C.HStartF WB i -> zsdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> Forall (fun o => zf_extra o = []) more ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
    Forall (fun o => zf_fl o <> Z_FINISH) (ops ++ more) ->
    zrun ivar_slow i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zrun ivar_slow i' [] more = (i'', u'', codes2, outs2) -> (512 <= length more)%nat ->
    Forall (fun o => zf_ao o < 2 ^ 32) more ->
    outs2 <> [] \/ In Z_STREAM_END codes2.
Proof.
  intros D WB HWB HDW T L HC HR ptr i F x ops more i' codes outs i'' u'' codes2 outs2 HS Hdec HB0 Hx31 HFr HF Hall
    Hext Hao Hbnd Hal Hfl Erun NE Em Hlen Hm32.
  assert (Hfed : exists rest, zfed (ops ++ more) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app.
    assert (Z0 : concat (map zf_extra more) = []).
    { clear - rtbud_ge__ Hext. induction more as [|o more IH]; [reflexivity|]. inversion Hext; subst. cbn [map concat].
      rewrite H1. exact (IH H2). }
    rewrite Z0, !app_nil_r. exact Hall. }
  destruct (Z1fS2n31C.S2_finalWFz64_cb2 D WB HWB HDW T L ptr i F x (ops ++ more) HS Hdec HB0 HFr HF Hfed Hao
              Hbnd Hal Hfl) as (zf & Rz & HCR & HF4 & HRz & HD & HAOk & Hpre).
  destruct (Hpre ops more i' [] codes outs eq_refl Erun NE) as (A' & B' & C & HA & _).
  assert (HA' : A' = zlength F).
  { rewrite Hall in HA. unfold zlength in HA at 1. cbn [length Z.of_nat] in HA. lia. }
  subst A'.
  destruct outs2 as [|b outs2]; [| left; discriminate].
  destruct (In_dec Z.eq_dec Z_STREAM_END codes2) as [Y | Y]; [right; exact Y|].
  exfalso.
  assert (Hops : Forall (OKOP x Rz) more).
  { apply Forall_app in HAOk as [_ HA2]. apply Forall_app in Hal as [_ Hal2]. apply Forall_app in Hfl as [_ Hfl2].
    clear - rtbud_ge__ HA2 Hal2 Hfl2 Hext Hm32. induction more as [|o more IH]; [constructor|].
    inversion HA2; inversion Hal2; inversion Hfl2; inversion Hext; inversion Hm32; subst.
    constructor; [unfold OKOP; split; [assumption | split; [assumption | split; [assumption | split; assumption]]] | apply IH; assumption]. }
  pose proof (seq_bound F x zf Rz D WB (proj1 HWB) HCR HF4 HRz HD HC HR more i' B' i'' u'' codes2 [] C Hops Em eq_refl
                Y) as SB.
  pose proof C as C0. unfold Z1fS2k.CB in C0. destruct C0 as ((HU & _) & _).
  pose proof (HR _ HU) as R. lia.
Qed.

(** ** Z_FINISH anywhere (the fixop map), then the reference machine (run5A) *)

Lemma Forall2_app_tail : forall {A B} (R : A -> B -> Prop) l1 l2 m1 m2,
  Forall2 R (l1 ++ l2) (m1 ++ m2) -> length l1 = length m1 -> Forall2 R l2 m2.
Proof.
  intros A B R. induction l1 as [|a l1 IH]; intros l2 m1 m2 H L; destruct m1 as [|b m1]; cbn in L; try discriminate L.
  - exact H.
  - cbn in H. inversion H as [|? ? ? ? _ H2]; subst. exact (IH l2 m1 m2 H2 ltac:(lia)).
Qed.

Lemma CREL_end_rev : forall cs ds, Forall2 CREL cs ds -> In Z_STREAM_END ds -> In Z_STREAM_END cs.
Proof.
  intros cs ds H. induction H as [|c d cs ds Hc _ IH]; intros Hin; [contradiction|].
  destruct Hin as [E | Hin]; [left | right; exact (IH Hin)].
  destruct Hc as [-> | (_ & X)]; [exact E | rewrite X in E; discriminate E].
Qed.

Lemma zfed_nil_extra : forall {ptr} (more : list (@ziopF ptr)), Forall (fun o => zf_extra o = []) more ->
  zfed more = [].
Proof.
  intros ptr more H. induction H as [|o more Ho _ IH]; [reflexivity|]. unfold zfed in *. cbn [map concat].
  rewrite Ho, IH. reflexivity.
Qed.

Definition IIS_stmtA {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops more : list (@ziopF ptr)) (i' : istate ptr) (codes outs : list Z)
    i'' u'' codes2 outs2,
    Z1fS2n31.HStartF WB i -> zsdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> Forall (fun o => zf_extra o = []) more ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
    zrun ivar_slow i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zrun ivar_slow i' [] more = (i'', u'', codes2, outs2) -> (512 <= length more)%nat ->
    Forall (fun o => zf_ao o < 2 ^ 32) more ->
    outs2 <> [] \/ In Z_STREAM_END codes2.

Definition IIS_stmtR {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops more : list (@ziopF ptr)) (i' : istate ptr) (codes outs : list Z)
    i'' u'' codes2 outs2,
    Z1fS2n31.HStartF WB i -> zdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> Forall (fun o => zf_extra o = []) more ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
    zrun ivar_ref i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zrun ivar_ref i' [] more = (i'', u'', codes2, outs2) -> (512 <= length more)%nat ->
    Forall (fun o => zf_ao o < 2 ^ 32) more ->
    outs2 <> [] \/ In Z_STREAM_END codes2.

Theorem ii_slow_seqA : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  BT_STOP_DECR_S -> BT_RANGE -> forall ptr : Type, (IIS_stmtA (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW T L HC HRg ptr i F x ops more i' codes outs i'' u'' codes2 outs2 HS Hdec HB0 Hx31 HFr HF Hall
    Hext Hao Hbnd Hal Erun NE Em Hlen Hm32.
  pose proof (Z1fS2n31.S2_finalWFz64 D WB HWB HDW T L ptr) as S2.
  set (opsN := map fixop ops). set (moreN := map fixop more).
  assert (HmapN : map fixop (ops ++ more) = opsN ++ moreN) by (unfold opsN, moreN; rewrite map_app; reflexivity).
  assert (HaoN : Forall (fun o => 0 < zf_ao o < 2 ^ 64) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. exact Hao. }
  assert (HbndN : Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. exact Hbnd. }
  assert (HalN : Forall (fun o => zf_alloc o <> None) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. exact Hal. }
  assert (HflN : Forall (fun o => zf_fl o <> Z_FINISH) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. apply Forall_forall. intros o0 _. apply fixfl_nofin. }
  assert (HallN : zfed opsN = F) by (unfold opsN; rewrite zfed_fix; exact Hall).
  assert (HextN : Forall (fun o => zf_extra o = []) moreN) by (unfold moreN; apply Forall_map; exact Hext).
  assert (Hfed1 : exists rest, zfed opsN ++ rest = F) by (exists []; rewrite app_nil_r; exact HallN).
  assert (Hfed2 : exists rest, zfed (opsN ++ moreN) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app. fold (zfed moreN). rewrite (zfed_nil_extra moreN HextN).
    rewrite !app_nil_r. exact HallN. }
  pose proof HaoN as HaoN'. apply Forall_app in HaoN' as [HaoN1 _].
  pose proof HbndN as HbndN'. apply Forall_app in HbndN' as [HbndN1 _].
  pose proof HalN as HalN'. apply Forall_app in HalN' as [HalN1 _].
  pose proof HflN as HflN'. apply Forall_app in HflN' as [HflN1 _].
  pose proof Hal as Hal'. apply Forall_app in Hal' as [Hal1 _].
  assert (HR0 : HR i i).
  { destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & Hw). split; [intros X; exfalso; exact (X Hw)|].
    split; [intros X; exfalso; exact (X Hw) | left; reflexivity]. }
  destruct (zrun ivar_slow i [] opsN) as [[[iN uN] codesN] outsN] eqn:EN.
  destruct (S2 i F x opsN iN uN codesN outsN HS Hdec HB0 HFr HF Hfed1 HaoN1 HbndN1 HalN1 HflN1 EN)
    as (G1 & _ & _).
  destruct (run_fin ops i i [] i' [] codes outs iN uN codesN outsN HR0 Hal1 Erun EN G1) as (U1 & O1 & CR1).
  subst uN outsN.
  destruct (zrun ivar_slow iN [] moreN) as [[[iN2 uN2] c2N] o2N] eqn:EN2.
  pose proof (Z2IH3iiR.CREL_noend codes codesN CR1 NE) as NEN.
  assert (HlenN : (512 <= length moreN)%nat) by (unfold moreN; rewrite length_map; exact Hlen).
  pose proof (ii_slow_seq D WB HWB HDW T L HC HRg ptr i F x opsN moreN iN codesN outs iN2 uN2 c2N o2N HS Hdec HB0
                Hx31 HFr HF HallN HextN HaoN HbndN HalN HflN EN NEN EN2 HlenN
                ltac:(unfold moreN; apply Forall_map; exact Hm32)) as IIN.
  assert (EF : zrun ivar_slow i [] (ops ++ more) = (i'', u'', codes ++ codes2, outs ++ outs2))
    by (rewrite Z2IH3iiR.zrun_app, Erun, Em; reflexivity).
  assert (ENF : zrun ivar_slow i [] (map fixop (ops ++ more)) = (iN2, uN2, codesN ++ c2N, outs ++ o2N))
    by (rewrite HmapN, Z2IH3iiR.zrun_app, EN, EN2; reflexivity).
  destruct (S2 i F x (opsN ++ moreN) _ _ _ _ HS Hdec HB0 HFr HF Hfed2 HaoN HbndN HalN HflN
              ltac:(rewrite <- HmapN; exact ENF)) as (G2 & _ & _).
  destruct (run_fin (ops ++ more) i i [] _ _ _ _ _ _ _ _ HR0 Hal EF ENF G2) as (_ & O2 & CR2).
  apply app_inv_head in O2. subst o2N.
  pose proof (Forall2_app_tail CREL codes codes2 codesN c2N CR2 (Forall2_length CR1)) as CR3.
  destruct IIN as [Ho | He]; [left; exact Ho | right; exact (CREL_end_rev codes2 c2N CR3 He)].
Qed.

Section IISR.
Context {ptr : Type}.
Variable WB : Z.
Hypothesis HWB : 0 < WB <= 15.
Hypothesis LEAVE : leave_ui_stmt.
Hypothesis H_GZ : forall w, FMT w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> FMT w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> FMT w1).
Hypothesis H_PH : forall w, FMT w -> PHz w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHz w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHz w1).
Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Hypothesis H_KEEP : forall w, FMT w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
Hypothesis H_KEEPa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1.

Theorem ii_seq_grantedH31 : forall D, (S2W_stmtAz64 (ptr := ptr)) D WB -> (IIS_stmtA (ptr := ptr)) D WB -> (IIS_stmtR (ptr := ptr)) D WB.
Proof.
  intros D S2 IIA i F x ops more i' codes outs i'' u'' codes2 outs2 HS Dd HBs Hx31 HB HL Hall Hext Hao Hx Ha Er NE Em
    Hlen Hm32.
  pose proof (Z1fZ5Z1.dec_ref_slowH WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP i F x HS Dd) as Ds.
  pose proof Hao as Hao'. apply Forall_app in Hao' as [Hao1 _].
  pose proof Hx as Hx'. apply Forall_app in Hx' as [Hx1 _].
  pose proof Ha as Ha'. apply Forall_app in Ha' as [Ha1 _].
  assert (Hf1 : exists rest, zfed ops ++ rest = F) by (exists []; rewrite app_nil_r; exact Hall).
  assert (Hf2 : exists rest, zfed (ops ++ more) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app. fold (zfed more). rewrite (zfed_nil_extra more Hext).
    rewrite !app_nil_r. exact Hall. }
  destruct (zrun ivar_slow i [] ops) as [[[is' us] codess] outss] eqn:Es.
  destruct (S2 i F x ops is' us codess outss HS Ds HBs HB HL Hf1 Hao1 Hx1 Ha1 Es) as (C1 & _ & _).
  destruct (run5A WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP H_KEEPa ops i i [] i' [] codes outs is' us codess outss
              (INV_startA WB i HS) Ha1 Er Es (Z2IH3iiR.NR_of_good _ C1)) as (U1 & K1 & O1).
  subst us codess outss.
  destruct (zrun ivar_slow is' [] more) as [[[is2 us2] cs2] os2] eqn:Es2.
  pose proof (IIA i F x ops more is' codes outs is2 us2 cs2 os2 HS Ds HBs Hx31 HB HL Hall Hext Hao Hx Ha Es NE Es2
                Hlen Hm32) as IIS.
  assert (ERF : zrun ivar_ref i [] (ops ++ more) = (i'', u'', codes ++ codes2, outs ++ outs2))
    by (rewrite Z2IH3iiR.zrun_app, Er, Em; reflexivity).
  assert (ESF : zrun ivar_slow i [] (ops ++ more) = (is2, us2, codes ++ cs2, outs ++ os2))
    by (rewrite Z2IH3iiR.zrun_app, Es, Es2; reflexivity).
  destruct (S2 i F x (ops ++ more) _ _ _ _ HS Ds HBs HB HL Hf2 Hao Hx Ha ESF) as (C2 & _ & _).
  destruct (run5A WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP H_KEEPa (ops ++ more) i i [] _ _ _ _ _ _ _ _
              (INV_startA WB i HS) Ha ERF ESF (Z2IH3iiR.NR_of_good _ C2)) as (_ & K2 & O2).
  apply app_inv_head in K2. apply app_inv_head in O2. subst cs2 os2. exact IIS.
Qed.
End IISR.

Theorem ii_ref_seqz31 : forall D WB : Z, 0 < WB <= 15 -> D <= 2 ^ WB -> BT_STOP_DECR_S -> BT_RANGE ->
  forall ptr : Type, (IIS_stmtR (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW HC HR ptr.
  pose proof (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) as T. pose proof ZLeaveUI.leave_ui as L.
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  assert (HKa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w _ E w1 Ed; exact (proj2 (I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed)).
  exact ((ii_seq_grantedH31 (ptr := ptr)) WB HWB L (FMT_dispatch Z_NO_FLUSH) (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C) K HKa D
           (S2_finalWAz64 D WB HWB HDW T L ptr) (ii_slow_seqA D WB HWB HDW T L HC HR ptr)).
Qed.

End RtBudS.
