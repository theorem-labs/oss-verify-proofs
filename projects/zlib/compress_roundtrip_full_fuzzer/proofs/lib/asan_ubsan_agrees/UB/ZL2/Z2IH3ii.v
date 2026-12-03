(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2IH3ii — IH3 (ii) at the slow model (pc-inflate,           , DRAFT r0): once a session has fed all of
    F and holds no unread input, the next call at Z_NO_FLUSH / Z_SYNC_FLUSH (no new input, room at least 1) gives a
    byte or answers Z_STREAM_END.

    Why. If it gave nothing and answered Z_OK / Z_BUF_ERROR, its loop left with no input, room left and a live code,
    so the leave was a precise stall (Z2StallL, sweep 1), which the call keeps in its state (inf_leave_scn). The
    session invariant after the call (Z1fS2k.CB) has a big twin from that state with all of F already read: it starts
    with no input on a stall, so its first dispatch leaves at once in a mode other than DONE (Z2StallB, sweep 2). But
    the twin's leave is REnd-related to the one call's DONE leave. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2i.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fExitF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2l31C.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31C.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fEnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2k.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2Leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2LeaveL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2LeaveC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallB.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The fields the stall reads *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition scnv (s : inflate_state) :=
  (is_mode s, is_wrap s, is_flags s, is_length s, is_last s, is_have s, is_ncode s, is_nlen s, is_ndist s,
   is_extra s, is_lencode s, is_lenbits s, is_distcode s, is_distbits s, is_codes s).

Lemma SCN_ext : forall s s' h b, scnv s' = scnv s -> SCN s h b -> SCN s' h b.
Proof.
  intros s s' h b E H. unfold scnv in E.
  injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15.
  unfold SCN, dstall, cstall, code_at in *.
  rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15. exact H.
Qed.

Definition scnv2 (s : inflate_state) := (scnv s, is_hold s, is_bits s).

Lemma scnv2_uw_core : forall s src e c, scnv2 (uw_core s src e c) = scnv2 s.
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma scnv2_uw_fresh : forall s b g, scnv2 (uw_fresh s b g) = scnv2 s.
Proof. intros s b g. reflexivity. Qed.

Lemma scnv2_leave_tail : forall fl s c r, scnv2 (fst (leave_tail fl s c r)) = scnv2 s.
Proof.
  intros fl s c r. unfold leave_tail. cbv zeta.
  destruct (negb (Z.land (is_wrap _) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0)); reflexivity.
Qed.

(** The leave keeps what the stall reads, and stores the held bits. *)
Lemma inf_leave_scn : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr <> Z_MEM_ERROR -> scnv2 s1 = (scnv (w_s w), ir_hold (w_r w), ir_bits (w_r w)).
Proof.
  intros ans fl [s c r] s1 zr asked E HM. unfold inf_leave_p, RESTORE in E. cbn [w_s w_c w_r] in E |- *.
  set (s0 := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in E.
  assert (H0 : scnv2 s0 = (scnv s, ir_hold r, ir_bits r)) by reflexivity.
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[b g]|]] |];
    cbv zeta iota beta in E;
    first
      [ (injection E as E1 E2;
         match type of E1 with leave_tail _ ?s' _ _ = _ =>
           apply (f_equal fst) in E1; cbn [fst] in E1; rewrite <- E1, scnv2_leave_tail;
           first [ rewrite scnv2_uw_core, scnv2_uw_fresh; exact H0 | rewrite scnv2_uw_core; exact H0 | exact H0 ] end)
      | (injection E as E1 E2 E3; exfalso; apply HM; rewrite <- E2; reflexivity) ].
Qed.

(** ** One call that gives nothing ends on a stall *)

Definition STALL (s : inflate_state) : Prop := SCN s (is_hold s) (is_bits s) /\ 0 <= is_bits s /\ 0 <= is_length s.

Theorem inflate_p_stall : forall iv ans st zc fl s1 zr asked,
  UI st -> zcall_ok zc -> WCL st ->
  inflate_p iv ans st zc fl = ((s1, zr), asked) ->
  (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  zc_input zc = [] -> zr_output zr = [] -> 1 <= zc_avail_out zc -> STALL s1.
Proof.
  intros iv ans st zc fl s1 zr asked HU HZ HW E Hrc HB HT Hin Hout Hao.
  destruct (inflateStateCheck st) eqn:HC.
  { unfold inflate_p in E. rewrite HC in E. injection E as E1 E2 E3. rewrite <- E2 in Hrc. cbn in Hrc.
    destruct Hrc as [X|X]; discriminate X. }
  rewrite inflate_p_W1M in E by exact HC.
  pose proof (ui_entry st zc HU HZ HW) as P.
  pose proof (inf_loop_res iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as R.
  pose proof (inf_loop_stall iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as S.
  destruct (inf_loop iv fl (W1M st (icall_of_zcall zc))) as [stop w'] eqn:EL.
  destruct stop as [|rc]; cbn [lres lresS fst snd] in R, S.
  - destruct R as [LR LV]. destruct S as [Hsv SL0].
    destruct (inf_leave_p_facts ans fl w' s1 zr asked E) as [M|(Fc & Fo & Fr)].
    { exfalso. rewrite M in Hrc. destruct Hrc as [X|X]; discriminate X. }
    assert (HM : zr_rc zr <> Z_MEM_ERROR) by (destruct Hrc as [X|X]; rewrite X; discriminate).
    pose proof (inf_leave_scn ans fl w' s1 zr asked E HM) as V.
    destruct w' as [s c r]. unfold LRNGq in LR. cbn [w_s w_c w_r] in LR, Fc, Fo, Fr, SL0, V, Hsv.
    destruct LR as (SR & _ & HoL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & Hp & Hl & Hpl & _ & _ & _ & Hbits & _).
    assert (H0 : ir_have r = 0).
    { rewrite Hin in Hs. unfold zlength in Hs. cbn [length Z.of_nat] in Hs. clear - rtbud_ge__ Hn Hh Hs. lia. }
    assert (Hp0 : ir_put r = 0).
    { pose proof (arr_slice_length (ic_outbuf c) 0 (ir_put r)) as L. rewrite <- Fo, Hout in L.
      unfold zlength in L. cbn [length Z.of_nat] in L. clear - rtbud_ge__ L Hp. lia. }
    assert (HL : ir_left r <> 0) by (clear - rtbud_ge__ Hp0 Hpl Hao Hl; lia).
    assert (RL : RLIVE (ir_ret r)).
    { split; intros Er;
        (assert (X : RCX (ir_ret r)) by (rewrite Er; split; discriminate));
        rewrite (Fr X), Er in Hrc; destruct Hrc as [Y|Y]; discriminate Y. }
    pose proof (SL0 H0 HL RL HB HT) as Hscn.
    unfold scnv2 in V.
    pose proof (f_equal fst (f_equal fst V)) as V1. pose proof (f_equal snd (f_equal fst V)) as V2.
    pose proof (f_equal snd V) as V3. cbn [fst snd] in V1, V2, V3.
    unfold SRNGq in SR. destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLen & _).
    unfold STALL. rewrite V2, V3. split; [exact (SCN_ext s s1 _ _ V1 Hscn)|]. split; [lia|].
    assert (El : is_length s1 = is_length s).
    { unfold scnv in V1. injection V1 as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15. exact E4. }
    lia.
  - injection E as E1 E2. rewrite <- E2 in Hrc. cbn in Hrc. destruct R as [R1 R2].
    destruct Hrc as [X|X]; contradiction.
Qed.

(** ** The twin cannot start on a stall *)

Lemma call_start_regs : forall s zc,
  ir_have (w_r (call_start s zc)) = zlength (zc_input zc) /\ ir_hold (w_r (call_start s zc)) = is_hold s
  /\ ir_bits (w_r (call_start s zc)) = is_bits s /\ ir_left (w_r (call_start s zc)) = zc_avail_out zc
  /\ w_s (call_start s zc) = (if is_mode s =? TYPE then iset_mode s TYPEDO else s).
Proof.
  intros s zc. unfold call_start, LOAD, icall_of_zcall. cbn.
  destruct (is_mode s =? TYPE); repeat split; reflexivity.
Qed.

Lemma SCN_typedo : forall s h b, is_mode s = TYPE -> SCN s h b -> SCN (iset_mode s TYPEDO) h b.
Proof.
  intros s h b Hm H. unfold SCN in *. cbv zeta in *. rewrite Hm in H.
  change (is_mode (iset_mode s TYPEDO)) with TYPEDO.
  cbv beta iota delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
    TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC Z.eqb Pos.eqb orb]
    in H |- *.
  exact H.
Qed.

Lemma REnd_mode : forall A B yf zf, REnd A B yf zf -> is_mode (w_s yf) = is_mode (w_s zf).
Proof.
  intros A B yf zf [R | (_ & R)].
  - rewrite (rc_s _ _ _ _ R). reflexivity.
  - rewrite (rm_s _ _ _ _ R). reflexivity.
Qed.

Lemma CB_not_stall : forall {ptr : Type} F x zf Rz D WB SI (i : istate ptr) B,
  Z1fS2k.CB F x zf Rz D WB SI i [] (zlength F) B -> is_mode (w_s zf) = DONE -> B <= Rz ->
  STALL (ii_x i) -> False.
Proof.
  intros ptr F x zf Rz D WB SI i B C HD HBR (Hscn & Hb0 & Hl0).
  unfold Z1fS2k.CB in C. destruct C as (_ & _ & _ & _ & _ & HA & HB & _ & n & ym & yf & SN & Ed & R).
  set (ys := call_start (ii_x i) (zcb F Rz (zlength F) B (ii_z i))) in SN.
  destruct (call_start_regs (ii_x i) (zcb F Rz (zlength F) B (ii_z i))) as (Rh & Rho & Rbi & Rle & Rs).
  fold ys in Rh, Rho, Rbi, Rle, Rs.
  assert (Hin : zlength (zc_input (zcb F Rz (zlength F) B (ii_z i))) = 0).
  { unfold zcb. cbn [zc_input]. rewrite skipn_all2; [reflexivity|].
    unfold zlength. rewrite Nat2Z.id. lia. }
  assert (Hav : zc_avail_out (zcb F Rz (zlength F) B (ii_z i)) = Rz - B) by reflexivity.
  assert (Sy : SCN (w_s ys) (ir_hold (w_r ys)) (ir_bits (w_r ys))).
  { rewrite Rs, Rho, Rbi. destruct (is_mode (ii_x i) =? TYPE) eqn:T; [| exact Hscn].
    apply Z.eqb_eq in T. exact (SCN_typedo _ _ _ T Hscn). }
  assert (Ly : 0 <= is_length (w_s ys)) by (rewrite Rs; destruct (is_mode (ii_x i) =? TYPE); exact Hl0).
  destruct (dispatch_restall ivar_slow NF ys ltac:(rewrite Rh, Hin; reflexivity) ltac:(rewrite Rbi; exact Hb0)
              ltac:(rewrite Rle, Hav; lia) Ly Sy) as (w'' & Ed'' & _ & Hm'').
  inversion SN as [w0 E0 E1 | n1 w0 u0 v0 Ed0 _ E0 E1 E2]; subst.
  - rewrite Ed in Ed''. injection Ed'' as <-. apply Hm''. rewrite (REnd_mode _ _ _ _ R). exact HD.
  - rewrite Ed0 in Ed''. discriminate Ed''.
Qed.

(** ** (ii) at one call of the slow machine *)

Section Ii.
Context {ptr : Type}.

Theorem ii_slow_step : forall F x zf Rz D WB (i : istate ptr) B ao pw jw fl i1 used outb rc m,
  0 < WB ->
  Z1fS2k.CALLRELF F x zf Rz D WB (SIzF WB) -> zlength F + 4 < rt_bud -> zlength x <= Rz < 2 ^ 64 ->
  is_mode (w_s zf) = DONE ->
  Z1fS2k.CB F x zf Rz D WB (SIzF WB) i [] (zlength F) B ->
  Z1fS2k.AOk x Rz ao -> fl <> Z_FINISH -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  zstep ivar_slow i [] ao (Some (pw, jw)) fl = (i1, used, outb, rc, m) ->
  rc = Z_STREAM_END \/ outb <> [].
Proof.
  intros F x zf Rz D WB i B ao pw jw fl i1 used outb rc m HWB HCR HF4 HRz HD C Hao Hfl HB HT E.
  assert (Hnx : next_ofF F (zlength F) [] []).
  { unfold next_ofF. cbn [app]. split; [apply zlength_nonneg|]. split; [unfold zlength; cbn [length Z.of_nat]; lia | reflexivity]. }
  pose proof (Z1fS2k.STEP F x zf Rz D WB (SIzF WB) (SIzF_chk WB) HF4 (ltac:(lia) : zlength x <= Rz < 2 ^ 64) HCR i [] (zlength F) B [] ao pw jw fl
                Hfl C Hnx Hao) as ST.
  cbn [app] in ST. rewrite E in ST.
  destruct ST as (Hu & _ & _ & [(Hrc & C1) | (Hend & _)]); [| left; exact Hend].
  right. intros Hout. subst outb.
  assert (Hu0 : used = 0) by (unfold zlength in Hu; cbn [length Z.of_nat] in Hu; lia). subst used.
  pose proof C as C0. unfold Z1fS2k.CB in C0. destruct C0 as (HSI & Hzs & _ & _ & _ & _ & HBx & _).
  destruct HSI as (HU & _ & _ & Hwb).
  destruct Hao as (Hao0 & Haox).
  assert (Hok : izc_ok [] ao = true) by (apply Z1fS2k.izc_ok_of; [unfold zlength; cbn [length Z.of_nat]; lia | lia]).
  destruct (I4bS2k.zstep_eff i [] ao pw jw fl Hok) as (ans & s1 & zr & asked & w' & EZ & EP & _).
  rewrite EZ in E. injection E as Ei Eu Eo Erc _.
  assert (HZ : zcall_ok (izc i [] ao)) by (apply zcall_ok_mk; [exact (Forall_nil _) | unfold zlength; cbn [map length Z.of_nat]; lia | lia | exact Hzs]).
  assert (HW : WCL (ii_x i)) by (unfold WCL; intros X; exfalso; lia).
  assert (Hrc' : zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) by (rewrite Erc; exact Hrc).
  pose proof (inflate_p_stall ivar_slow ans (ii_x i) (izc i [] ao) fl s1 zr asked HU HZ HW EP Hrc' HB HT
                eq_refl Eo ltac:(cbn [izc zc_avail_out]; lia)) as STL.
  cbn [skipn] in C1. rewrite Z.add_0_r in C1. cbn [zlength length Z.of_nat] in C1.
  rewrite Z.add_0_r in C1.
  apply (CB_not_stall F x zf Rz D WB (SIzF WB) i1 B C1 HD ltac:(lia)). rewrite <- Ei. exact STL.
Qed.

End Ii.

(** ** (ii) after a whole slow session: all of F fed, nothing unread, the next no-input call at a flush other than
    Z_FINISH / Z_BLOCK / Z_TREES gives a byte or answers Z_STREAM_END. (Z_FINISH reaches the slow machine as a
    Z_NO_FLUSH call through the fixop map, I4bFinS; Z_BLOCK / Z_TREES are (d)'s.) *)
Theorem ii_slow : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall (ptr : Type) (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (o : @ziopF ptr)
    (i' : istate ptr) (codes outs : list Z) i1 used outb rc m,
    HStartF WB i -> zsdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> zf_extra o = [] ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ [o]) ->
    Forall (fun o => zf_fl o <> Z_FINISH) (ops ++ [o]) ->
    zf_fl o <> Z_BLOCK -> zf_fl o <> Z_TREES ->
    zrun ivar_slow i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zstep ivar_slow i' [] (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m) ->
    rc = Z_STREAM_END \/ outb <> [].
Proof.
  intros D WB HWB HDW HT HL ptr i F x ops o i' codes outs i1 used outb rc m HS Hdec HB0 Hx31 HFr HF Hall Hext
    Hao Hbnd Hal Hfl HB HTr Erun NE E.
  assert (Hfed : exists rest, zfed (ops ++ [o]) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app. cbn [map concat]. rewrite Hext, !app_nil_r.
    exact Hall. }
  destruct (S2_finalWFz64_cb2 D WB HWB HDW HT HL ptr i F x (ops ++ [o]) HS Hdec HB0 HFr HF Hfed Hao Hbnd Hal
              Hfl) as (zf & Rz & HCR & HF4 & HRz & HD & HAOk & Hpre).
  destruct (Hpre ops [o] i' [] codes outs eq_refl Erun NE) as (A' & B' & C & HA & _).
  assert (HA' : A' = zlength F).
  { rewrite Hall in HA. unfold zlength in HA at 1. cbn [length Z.of_nat] in HA. lia. }
  subst A'.
  apply Forall_app in HAOk as [_ HAo]. pose proof (Forall_inv HAo) as HAo1.
  apply Forall_app in Hal as [_ Halo]. pose proof (Forall_inv Halo) as Hal1.
  apply Forall_app in Hfl as [_ Hflo]. pose proof (Forall_inv Hflo) as Hfl1.
  cbv beta in HAo1, Hal1, Hfl1.
  destruct (zf_alloc o) as [[pw jw]|] eqn:EA; [| exfalso; apply Hal1; reflexivity].
  exact (ii_slow_step F x zf Rz D WB i' B' (zf_ao o) pw jw (zf_fl o) i1 used outb rc m (proj1 HWB) HCR HF4 HRz HD C
           HAo1 Hfl1 HB HTr E).
Qed.

End RtBudS.
