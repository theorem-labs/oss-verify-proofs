(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateGarb InflateInv InflateInvC InfcLoop InfcCall InflatePad
  InflatePHead InflateInvApi InflateInvCall InflateInvW InflateHmBridge HarnessFacts InflateRc InflateCall InflateCarDef
  GzHeader InflateHead InflateStuck InflateCarrier.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  Inflate.
Import ListNotations.
Local Open Scope Z_scope.
 
Lemma exit_rl : forall iv s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  let r := inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc) in
  match fst r with SLeave => InflateRc.RL (ir_ret (w_r (snd r))) | SRet rc => InflateRc.RR rc end.
Proof.
  intros iv s zc U ZC N4 WC.
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  assert (RB0 : InflateRc.RB (InflateInvC.wpad (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))).
  { left. reflexivity. }
  pose proof (InfcLoop.inf_loop_rcc iv Z_NO_FLUSH _ _ _ _ HNI4 HNO _ PI RB0) as X.
  destruct (InflatePad.inf_loop_pad_ex iv Z_NO_FLUSH (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))
    as (t & EP & _).
  rewrite EP in X. cbv zeta in X. cbn [fst snd] in X.
  change (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))
    with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in X.
  rewrite InflatePHead.inf_loop_entry_head in X. cbn [fst snd] in X.
  change (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) with (InflateHmBridge.went s zc) in X.
  cbv zeta.
  destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
  cbn [fst snd w_r w_s w_c] in X |- *.
  destruct stop as [|rc]; [| exact X].
  unfold InflateRc.retw, InflatePHead.whd in X. cbn [w_s w_c w_r] in X.
  rewrite !InflatePad.tin_set_eq in X. rewrite InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
  cbn [ir_ret InflatePad.padr irset_in irset_next] in X.
  exact X.
Qed.

 
Lemma inflate_p_moves : forall iv ans s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> 0 < zlength (zc_input zc) -> 0 < zc_avail_out zc ->
  let z := snd (fst (HarnessFacts.inflate_p iv ans s zc Z_NO_FLUSH)) in
  zr_rc z = Z_OK \/ zr_rc z = Z_BUF_ERROR -> 0 < zr_consumed z \/ 0 < zlength (zr_output z).
Proof.
  intros iv ans s zc U ZC N4 WC NE AO. cbv zeta.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold HarnessFacts.inflate_p. rewrite Hc. cbn. intros [E|E]; discriminate E.
  - pose proof (InflateStuck.exit_facts iv s zc U ZC N4 WC) as X. cbv zeta in X.
    pose proof (exit_rl iv s zc U ZC N4 WC) as XR. cbv zeta in XR.
    rewrite (InflateHmBridge.inflate_p_went iv ans s zc Z_NO_FLUSH Hc).
    destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
    cbn [fst snd w_r] in X, XR.
    destruct X as (STK & H0 & NH & P0 & L0 & PL & IN & LO & OL).
    destruct stop as [|rc]; cbn [fst snd].
    + specialize (STK eq_refl). unfold InflateStuck.stk in STK. cbn [w_r] in STK.
      unfold HarnessFacts.inf_leave_p. cbv zeta.
      match goal with |- context [let '(so, asked) := ?e in _] => destruct e as [[s''|] asked] end.
      * cbn [fst]. pose proof (InflateStuck.leave_tail_fields Z_NO_FLUSH s'' (w_c (RESTORE (mkW s' c' r')))
                                 (w_r (RESTORE (mkW s' c' r')))) as (RC & CO & OU).
        cbv zeta in RC, CO, OU. rewrite RC, CO, OU. cbn [RESTORE w_c w_r w_s icset_next_out icset_avail_out icset_next_in
          icset_avail_in ic_next_in ic_next_out ic_outbuf ic_avail_in ic_avail_out iset_hold iset_bits].
        destruct (Z.eqb_spec (ir_ret r') Z_OK) as [R0|R0].
        { intros _. destruct (STK R0) as [HZ|LZ]; [left; lia| right; rewrite arr_slice_length; lia]. }
        { rewrite Bool.andb_false_r. intros [E|E]; [contradiction|].
          unfold InflateRc.RL in XR. unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_BUF_ERROR in XR, E. lia. }
      * cbn. intros [E|E]; discriminate E.
    + unfold zret_of_icall. cbn [zr_rc]. intros [E|E]; unfold InflateRc.RR in XR;
        unfold Z_OK, Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR, Z_BUF_ERROR in XR, E; lia.
Qed.



Theorem hm_turn : forall {St} (hooks : zhooks St) s zc hd st x st',
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateCarDef.CAR s -> InflateInvCall.UI s ->
  0 < zlength (zc_input zc) -> 0 < zc_avail_out zc ->
  InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
  let z := snd (fst x) in
  (zr_rc z = Z_STREAM_END \/ zr_rc z = Z_NEED_DICT \/ zr_rc z = Z_STREAM_ERROR \/ zr_rc z = Z_DATA_ERROR
   \/ zr_rc z = Z_MEM_ERROR)
  \/ 0 < zr_consumed z \/ 0 < zlength (zr_output z).
Proof.
  intros St hooks s zc hd st x st' ZC N4 C UI NE AO H. cbv zeta.
  pose proof C as (Uc & WC & _).
  destruct (InflateHmBridge.inflate_hm_bridge ivar_16 hooks s zc Z_NO_FLUSH hd st x st' Uc ZC N4 WC H)
    as [ans [B| Dn]].
  - destruct B as (_ & _ & _ & B4). rewrite B4.
    pose proof (inflate_p_moves ivar_16 ans s zc Uc ZC N4 WC NE AO) as M. cbv zeta in M.
    pose proof (InflateCall.inflate_p_post ivar_16 ans s zc Z_NO_FLUSH UI ZC WC) as P.
    destruct (HarnessFacts.inflate_p ivar_16 ans s zc Z_NO_FLUSH) as [p asked]. cbn [fst snd] in M, P |- *.
    destruct P as [_ IP]. destruct IP as (_ & _ & _ & IR & _).
    unfold InflateCall.IRCS in IR. cbn [In] in IR.
    destruct IR as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; symmetry in E.
    + right. apply M. left. exact E.
    + left. left. exact E.
    + left. right. left. exact E.
    + left. right. right. left. exact E.
    + left. right. right. right. left. exact E.
    + left. right. right. right. right. exact E.
    + right. apply M. right. exact E.
  - destruct Dn as (wh & wp & _ & _ & _ & EX & _). rewrite EX. cbn.
    left. right. right. right. right. reflexivity.
Qed.

 
 
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS SysState StrError GzErrorS GzRunS GzRunFacts
  GzReadM GzReadRun GzReadCarS GzReadCarPf GzReadUiPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.

 
Lemma runLd_at : forall {A} (n : A -> Z) j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R
    gh a gh',
  GzRunFacts.gz_runLd n j garb m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
  (exists kept, R a kept) /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros A n j garb m own R gh a gh' H W E.
  destruct (H gh W) as (a0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & W0 & R0).
  rewrite E in E0. injection E0 as E1 E2. subst a0 gh0.
  split; [exists (GzRunS.gz_kept own es); exact R0 | exact W0].
Qed.



Theorem decomp_turn : forall garb g K gh had acc rc g1 gh1 z st st' zr hd' gh2,
  RP.dinv g -> Permutation (GS.gz_blks g) K -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
  (if GS.gz_avail_in g =? 0 then GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g
   else ZIface.sret (0, g)) gh = Prog.MRet ((rc, g1), gh1) ->
  rc <> -1 -> GS.gz_avail_in g1 <> 0 -> GS.gz_strm g1 = GS.GzInf z st ->
  InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st
    (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH
    GzHeader.gz_header_zero gh1 = Prog.MRet (((st', zr), hd'), gh2) ->
  ZIface.zr_rc zr <> ZIface.Z_STREAM_ERROR -> ZIface.zr_rc zr <> ZIface.Z_NEED_DICT ->
  ZIface.zr_rc zr <> ZIface.Z_MEM_ERROR -> ZIface.zr_rc zr <> ZIface.Z_DATA_ERROR ->
  ZIface.zr_rc zr <> ZIface.Z_STREAM_END ->
  had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) <> 0 ->
  let q := match GS.gz_next_in g1 with GS.GpBuf q => q | GS.GpAt _ => 0 end in
  let g2c := GS.gz_set_strm (GS.GzInf (ZIface.zr_strm zr) st')
               (GS.gz_set_avail_in (GS.gz_avail_in g1 - ZIface.zr_consumed zr)
                  (GS.gz_set_next_in (GS.GpBuf (q + ZIface.zr_consumed zr)) g1)) in
  let g2 := if 0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr)) then GS.gz_set_junk 0 g2c else g2c in
  (GS.gz_avail_in g2 < GS.gz_avail_in g1 \/ (length acc < length (acc ++ ZIface.zr_output zr))%nat)
  /\ RP.dinv g2 /\ Z.of_nat (length (acc ++ ZIface.zr_output zr)) <= had
  /\ SysState.sys_wf (ZHooksS.gs_sys gh2).
Proof.
  intros garb g K gh had acc rc g1 gh1 z st st' zr hd' gh2 D P W HA HH HR RC AI1 HS HI Nse Nnd Nme Nde Nend HL.
  destruct (runLd_at _ _ _ _ _ _ _ _ _ (RP.refill_run garb g K D P) W HR) as ([K1 RF] & W1).
  unfold RP.rrefill in RF. cbn [fst snd] in RF.
  destruct RF as (D1 & P1 & S1 & H1 & T1 & Z1 & F1 & F2 & F3).
  pose proof D1 as ((RH1 & MO1) & SZ1 & ((WB1 & IB1) & WQ1 & UI1)).
  pose proof RH1 as (_ & _ & R3 & _ & _ & R6 & R7 & _ & _ & _ & _ & _ & R13 & _ & R15 & _ & R17 & R18 & R19).
  destruct (R7 ltac:(lia)) as (q0 & EQ & Q0 & QA).
  destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  pose proof (R17 z st HS) as C4.
  destruct (WB1 z st HS) as (WBst & ZRz).
  pose proof (WQ1 z st HS) as WQst.
  pose proof (UI1 z st HS) as UIst.
  assert (LEN : ZIface.zlength (GzReadM.gz_in_bytes g1) = GS.gz_avail_in g1)
    by (apply (RP.in_bytes_len g1 bi ii q0 EI EQ Q0); lia).
  assert (LEN' : Z.of_nat (length (GzReadM.gz_in_bytes g1)) <= 65536) by (unfold ZIface.zlength in LEN; lia).
  assert (ZC : InflateInvCall.zcall_ok (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)).
  { unfold InflateInvCall.zcall_ok. cbn [ZIface.zc_input ZIface.zc_avail_out ZIface.zc_strm].
    unfold GzReadCarS.zrng in ZRz. destruct ZRz as (Z1' & Z2' & Z3' & Z4').
    split; [apply RP.in_bytes_ok; exact IB1|]. split; [rewrite LEN; lia|]. split; [lia|].
    exact (conj Z1' (conj Z2' (conj Z3' Z4'))). }
  pose proof (GzReadCarPf.gz_inflate_hm_car_zc _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC HI) as C4'.
  destruct (GzReadCarPf.gz_inflate_hm_wb_zc _ _ _ _ _ _ _ _ _ _ _ WBst LEN' ZC HI) as (_ & WB').
  pose proof (GzReadCarPf.gz_inflate_hm_zrng _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC HI) as ZR'.
  pose proof (RP.gz_inflate_hm_wq _ _ _ _ _ _ _ _ _ _ _ WQst HI) as WQ'.
  destruct (GzReadUiPf.gz_inflate_hm_ui _ _ _ _ _ _ _ _ _ _ _ C4 UIst LEN' ZC HI) as (UI' & K0).
  pose proof (GzReadCarPf.hm_res _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC HI) as RES.
  destruct RES as (_ & _ & _ & _ & _ & (Km & Kp) & (O0 & O1) & _).
  destruct (runLd_at _ _ _ _ _ _ _ _ _
              (RP.gz_runLd_hm garb st (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                 ZIface.Z_NO_FLUSH GzHeader.gz_header_zero K1 (RP.wbits_range st C4 WQst)) W1 HI) as (_ & W2).
  assert (AO : 0 < had - Z.of_nat (length acc)).
  { rewrite length_app, Nat2Z.inj_add in HL. unfold ZIface.zlength in O0, O1. lia. }
  assert (NE : 0 < ZIface.zlength (GzReadM.gz_in_bytes g1)) by lia.
  assert (N4 : ZIface.zlength (GzReadM.gz_in_bytes g1) + 4 < 2 ^ 32) by (unfold ZIface.zlength; lia).
  pose proof (hm_turn (ZHooksS.gh_z (ZHooksS.hooksS garb)) st
                (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) GzHeader.gz_header_zero gh1
                ((st', zr), hd') gh2 ZC N4 (proj1 C4) UIst NE AO HI) as T.
  cbv zeta in T. cbn [fst snd] in T.
  assert (KZ : 0 <= ZIface.zr_consumed zr <= GS.gz_avail_in g1) by (rewrite LEN in Kp; lia).
  assert (LACC : Z.of_nat (length (acc ++ ZIface.zr_output zr)) <= had).
  { rewrite length_app, Nat2Z.inj_add. unfold ZIface.zlength in O1. lia. }
  cbv zeta. rewrite EQ.
  set (g2c := GS.gz_set_strm (GS.GzInf (ZIface.zr_strm zr) st')
                (GS.gz_set_avail_in (GS.gz_avail_in g1 - ZIface.zr_consumed zr)
                   (GS.gz_set_next_in (GS.GpBuf (q0 + ZIface.zr_consumed zr)) g1))).
  assert (RHc : GzReadM.gz_rhinv g2c)
    by exact (RP.rhinv_infl g1 z st (ZIface.zr_strm zr) st' q0 (ZIface.zr_consumed zr) RH1 HS C4' EQ Q0 QA KZ).
  assert (Dc : RP.dinv g2c).
  { split; [exact (conj RHc MO1)|]. split; [exact SZ1|].
    unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui.
    split; [split; [|exact IB1] | split].
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact (conj WB' ZR').
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact WQ'.
    - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact UI'. }
  assert (AV : GS.gz_avail_in g2c = GS.gz_avail_in g1 - ZIface.zr_consumed zr) by reflexivity.
  split.
  { destruct T as [[E|[E|[E|[E|E]]]] | [KC|KO]];
      [exfalso; exact (Nend E) | exfalso; exact (Nnd E) | exfalso; exact (Nse E) | exfalso; exact (Nde E)
      | exfalso; exact (Nme E) | left | right].
    - destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); [change (GS.gz_avail_in g2c < GS.gz_avail_in g1)|];
        rewrite AV; lia.
    - rewrite length_app. unfold ZIface.zlength in KO. lia. }
  split.
  { destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); [|exact Dc].
    destruct Dc as ((RHx & MOx) & S0x & Wx). exact (conj (conj (RP.rhinv_set_junk g2c 0 RHx) MOx) (conj S0x Wx)). }
  split; [exact LACC | exact W2].
Qed.

 
Lemma dinv_entry : forall g, GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> GS.gz_how g = GS.GZIP ->
  RP.dinv g.
Proof. intros g RH MO W HG. exact (conj (conj RH MO) (conj (RP.size_pos_gzip g RH HG) W)). Qed.
