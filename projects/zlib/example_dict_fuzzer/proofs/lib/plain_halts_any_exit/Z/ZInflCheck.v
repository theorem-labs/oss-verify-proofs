(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ModelRel AdlerModel RefZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateRel RefUpdWin1 RefInflateInit1 RefInflate_runA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateSafeD RefInflateSafeT RefInflateSafeH RefInflateSafeK RefInflateSafeS1 RefInflateSafeS2 RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateEqD RefInflateEqA2 RefInflateEqF RefInflateEqS RefInflateEqB InflateFrameIn InflateCall HarnessSmall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateSafeA1 RefInflateSafeA3 RefInflateSafeA4 RefInflateSafeA5.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateStall InflateStallC InflateStallCA1 InflateStallCA2 InflateStallCA3 InflateStallCA4 InflateStallCA5 InflateStallCA6 InflateStallR InflateStallCS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import ZApiInst ZTaintI InflateFrameDict ZInflDict.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition ICKz (s : inflate_state) (z : zstrm) : Prop := ICKs s /\ (is_mode s = DICT -> zs_adler z = is_check s).

Lemma ICK_iinit : forall g, ICKs (iinit_of g) /\ is_havedict (iinit_of g) = 0 /\ is_mode (iinit_of g) = HEAD.
Proof.
  intros g. split; [| split; reflexivity]. intros E. exfalso. revert E. change (is_mode (iinit_of g)) with HEAD. intros X; discriminate X.
Qed.

Corollary ICK_zi_init : ICKs (iz_s zi_init) /\ is_havedict (iz_s zi_init) = 0 /\ is_mode (iz_s zi_init) = HEAD.
Proof. change (iz_s zi_init) with is0. rewrite is0_of. apply ICK_iinit. Qed.

Corollary ICKz_zi_init : ICKz (iz_s zi_init) (iz_z zi_init).
Proof.
  destruct ICK_zi_init as (A & _ & C). split; [exact A|]. intros ED. exfalso. rewrite C in ED. cbv in ED. discriminate ED.
Qed.

Lemma s_entry_dict : forall s,
  is_havedict (s_entry s) = is_havedict s /\ is_check (s_entry s) = is_check s
  /\ (is_mode (s_entry s) = DICT -> is_mode s = DICT).
Proof.
  intros s. unfold s_entry. destruct (Z.eqb_spec (is_mode s) TYPE) as [E|E]; sacc.
  - split; [reflexivity|]. split; [reflexivity|]. intros XX; cbv in XX; discriminate XX.
  - split; [reflexivity|]. split; [reflexivity|]. intros X; exact X.
Qed.

Lemma updw_core_dict : forall s src end_ copy,
  is_havedict (updw_core s src end_ copy) = is_havedict s /\ is_mode (updw_core s src end_ copy) = is_mode s
  /\ is_check (updw_core s src end_ copy) = is_check s.
Proof.
  intros s src end_ copy.
  pose proof (updw_core_fields s src end_ copy) as F. cbv zeta in F. destruct F as (F1 & _ & _ & F4 & _).
  split; [| exact (conj F1 F4)].
  unfold updw_core, sA.
  destruct (is_wsize s =? 0); sacc;
  match goal with |- context [if ?c then _ else _] => destruct c end; sacc; try reflexivity;
  match goal with |- context [if ?c then _ else _] => destruct c end; sacc; try reflexivity;
  match goal with |- context [if ?c then _ else _] => destruct c end; sacc; try reflexivity;
  match goal with |- context [if ?c then _ else _] => destruct c end; sacc; try reflexivity.
Qed.

Lemma uw_pure_dict : forall s src end_ copy ch s2, uw_pure s src end_ copy ch = Some s2 ->
  is_havedict s2 = is_havedict s /\ is_mode s2 = is_mode s /\ is_check s2 = is_check s.
Proof.
  intros s src end_ copy ch s2 H. unfold uw_pure in H. destruct (is_window_blk s) as [bk|].
  - injection H as <-. apply updw_core_dict.
  - destruct ch as [[bk g]|]; [|discriminate H]. injection H as <-.
    destruct (updw_core_dict (iset_window (iset_window_blk s (Some bk)) (iarr_u8_of g 0 (shl32 1 (is_wbits s)))) src end_ copy) as (A & B & C).
    rewrite A, B, C. sacc. repeat split; reflexivity.
Qed.

Lemma lv_fin_dict : forall flush s c r,
  is_havedict (fst (lv_fin flush s c r)) = is_havedict s /\ is_mode (fst (lv_fin flush s c r)) = is_mode s.
Proof.
  intros flush s c r. unfold lv_fin. cbv zeta.
  lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst]; sacc; split; reflexivity.
Qed.

Lemma lv_mem_dict : forall s c r, is_havedict (fst (lv_mem s c r)) = is_havedict s /\ is_mode (fst (lv_mem s c r)) = MEM.
Proof.
  intros s c r. unfold lv_mem, lv_pre. cbv zeta.
  lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst]; sacc; split; reflexivity.
Qed.

Lemma s_rest_dict : forall s r, is_havedict (s_rest s r) = is_havedict s /\ is_mode (s_rest s r) = is_mode s /\ is_check (s_rest s r) = is_check s.
Proof. intros s r. unfold s_rest. sacc. repeat split; reflexivity. Qed.

Lemma ret_model_not_need_dict : forall flush in_ out r, ir_ret r <> Z_NEED_DICT -> ret_model flush in_ out r <> Z_NEED_DICT.
Proof. intros flush in_ out r H. unfold ret_model. destruct (_ && _); [intros XX; cbv in XX; discriminate XX | exact H]. Qed.

Theorem inflate_p_dict : forall ans s zc flush, 0 <= zc_avail_out zc -> ICKz s (zc_strm zc) ->
  let '(s', zr) := fst (inflate_p ans s zc flush) in
  is_havedict s' = is_havedict s /\ ICKz s' (zr_strm zr)
  /\ (inflateStateCheck s = false ->
        (zr_rc zr = Z_NEED_DICT -> is_havedict s = 0 /\ is_mode s' = DICT)
     /\ (zr_rc zr <> Z_NEED_DICT -> is_mode s' <> DICT)).
Proof.
  intros ans s zc flush Hao [Hck Had].
  destruct (inflateStateCheck s) eqn:Hc.
  { rewrite (inflate_p_check ans s zc flush Hc). cbn [fst snd]. split; [reflexivity|]. split; [| intros X; discriminate X].
    split; [exact Hck|]. unfold zret_of_icall, icall_of_zcall. cbn [zr_strm zstrm_of_icall ic_adler zs_adler]. exact Had. }
  unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
  pose proof (zlength_nonneg (zc_input zc)) as LN.
  assert (HDK : DK (is_havedict s) (W0 s zc)).
  { unfold DK, W0, ADs. cbn [w_s w_c w_r]. sacc. destruct (s_entry_dict s) as (E1 & E2 & E3). split; [exact E1|].
    split; [intros ED; rewrite E2; exact (Hck (E3 ED))|]. split; [intros XX; cbv in XX; discriminate XX|].
    intros ED. rewrite E2. unfold icall_of_zcall. cbn [ic_adler]. exact (Had (E3 ED)). }
  pose proof (inf_loop_dk flush (is_havedict s) (W0 s zc) HDK ltac:(cbn [W0 w_c icall_of_zcall ic_avail_in ic_avail_out]; lia)) as L.
  cbv zeta in L. destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. cbn [fst snd w_s w_c w_r] in L.
  destruct L as (L1 & L2 & L3). destruct stop as [|rc].
  -
    destruct L3 as [L3 L4].
    rewrite inf_leave_eq. unfold sbind. destruct (s_rest_dict s' r') as (R1 & R2 & R3).
    assert (TAIL : forall s2, is_havedict s2 = is_havedict s' -> is_mode s2 = is_mode s' ->
              let p := lv_fin flush s2 (c_rest c' r') r' in
              is_havedict (fst p) = is_havedict s /\ ICKz (fst p) (zr_strm (snd p))
              /\ (false = false -> (zr_rc (snd p) = Z_NEED_DICT -> is_havedict s = 0 /\ is_mode (fst p) = DICT)
                                 /\ (zr_rc (snd p) <> Z_NEED_DICT -> is_mode (fst p) <> DICT))).
    { intros s2 H1 H2. cbv zeta. destruct (lv_fin_dict flush s2 (c_rest c' r') r') as [D1 D2].
      destruct (lv_fin_zr flush s2 (c_rest c' r') r') as (_ & _ & D3).
      pose proof (ret_model_not_need_dict flush (wrap32 (ir_in r' - ic_avail_in (c_rest c' r'))) (wrap32 (ir_out r' - ic_avail_out (c_rest c' r'))) r' L4) as NR.
      rewrite <- D3 in NR.
      split; [rewrite D1, H1; exact L1|].
      split; [split; intros ED; exfalso; apply L3; rewrite <- H2, <- D2; exact ED|].
      intros _. split; [intros E; exfalso; exact (NR E) | intros _; rewrite D2, H2; exact L3]. }
    destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
    + rewrite updatewindow_dh. cbn [mbind fst snd].
      destruct (uw_pure (s_rest s' r') _ _ _ ans) as [s2|] eqn:EU.
      * destruct (uw_pure_dict _ _ _ _ _ _ EU) as (U1 & U2 & _).
        specialize (TAIL s2 ltac:(rewrite U1; exact R1) ltac:(rewrite U2; exact R2)). cbv zeta in TAIL.
        unfold sret. cbn [fst snd]. destruct (lv_fin flush s2 (c_rest c' r') r') as [s3 zr3]. cbn [fst snd] in TAIL. exact TAIL.
      * unfold sret. cbn [fst snd]. destruct (lv_mem_dict (s_rest s' r') (c_rest c' r') r') as [M1 M2].
        destruct (lv_mem (s_rest s' r') (c_rest c' r') r') as [s3 zr3] eqn:EM. cbn [fst snd] in M1, M2 |- *.
        split; [rewrite M1, R1; exact L1|]. split; [split; intros ED; exfalso; rewrite M2 in ED; cbv in ED; discriminate ED|].
        intros _. unfold lv_mem in EM. injection EM as _ EZ. rewrite <- EZ. cbn [zret_of_icall zr_rc].
        split; [intros XX; cbv in XX; discriminate XX | intros _; rewrite M2; intros XX; cbv in XX; discriminate XX].
    + specialize (TAIL (s_rest s' r') R1 R2). cbv zeta in TAIL.
      unfold sret. cbn [mbind fst snd]. destruct (lv_fin flush (s_rest s' r') (c_rest c' r') r') as [s3 zr3]. cbn [fst snd] in TAIL. exact TAIL.
  -
    unfold sret. cbn [fst snd zret_of_icall zr_rc zr_strm zstrm_of_icall]. destruct L3 as (L3a & L3b & L3c).
    split; [exact L1|]. split; [split; [exact L2 | unfold ADs in L3c; cbn [zs_adler]; exact L3c]|]. intros _.
    split; [| exact L3b]. intros E. destruct (L3a E) as (A & B & _). split; [exact A | exact B].
Qed.

Theorem inflate_p_need_dict : forall ans s zc flush, INV s -> ICKz s (zc_strm zc) -> ZC zc ->
  let '(s', zr) := fst (inflate_p ans s zc flush) in
  zr_rc zr = Z_NEED_DICT -> 0 <= zr_consumed zr <= zlength (zc_input zc) /\ is_havedict s = 0 /\ is_mode s' = DICT /\ is_havedict s' = 0.
Proof.
  intros ans s zc flush HI [Hck Had] Hz. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
  pose proof (INV_check _ HI) as Hc.
  unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
  destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
  - rewrite (inf_loop_MEM flush (W0 s zc)); cycle 1.
    { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
    { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
    { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
    unfold sret. cbn [fst snd zret_of_icall zr_rc]. intros X; discriminate X.
  - destruct (WINV_entry' s zc HI Hz) as [HW HP].
    pose proof (inf_loop_post flush (W0 s zc) HW HP) as L.
    pose proof (inf_loop_fi _ _ _ flush (W0 s zc) (FI_W0 s zc)) as LF.
    assert (HDK : DK (is_havedict s) (W0 s zc)).
    { unfold DK, W0, ADs. cbn [w_s w_c w_r]. sacc. destruct (s_entry_dict s) as (E1 & E2 & E3). split; [exact E1|].
      split; [intros ED; rewrite E2; exact (Hck (E3 ED))|]. split; [intros XX; cbv in XX; discriminate XX|].
      intros ED. rewrite E2. unfold icall_of_zcall. cbn [ic_adler]. exact (Had (E3 ED)). }
    pose proof (inf_loop_dk flush (is_havedict s) (W0 s zc) HDK ltac:(cbn [W0 w_c icall_of_zcall ic_avail_in ic_avail_out]; lia)) as LD.
    cbv zeta in LD. destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop w']. cbn [fst snd] in L, LF, LD.
    destruct LD as (D1 & D2 & D3). destruct stop as [|rc].
    +
      destruct D3 as [D3 D4]. destruct w' as [s' c' r']. cbn [w_s w_r] in D3, D4.
      rewrite inf_leave_eq. unfold sbind.
      assert (NR : forall s2, zr_rc (snd (lv_fin flush s2 (c_rest c' r') r')) <> Z_NEED_DICT).
      { intros s2. destruct (lv_fin_zr flush s2 (c_rest c' r') r') as (_ & _ & Z3). rewrite Z3. apply ret_model_not_need_dict. exact D4. }
      destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
      * rewrite updatewindow_dh. cbn [mbind fst snd].
        destruct (uw_pure (s_rest s' r') _ _ _ ans) as [s2|]; unfold sret; cbn [fst snd].
        -- specialize (NR s2). destruct (lv_fin flush s2 (c_rest c' r') r') as [s3 zr3]. cbn [snd] in NR. intros E. exfalso. exact (NR E).
        -- unfold lv_mem. cbn [fst snd zret_of_icall zr_rc]. intros X; discriminate X.
      * unfold sret. cbn [mbind fst snd]. specialize (NR (s_rest s' r')).
        destruct (lv_fin flush (s_rest s' r') (c_rest c' r') r') as [s3 zr3]. cbn [snd] in NR. intros E. exfalso. exact (NR E).
    +
      unfold sret. cbn [fst snd zret_of_icall zr_rc zr_consumed]. intros E.
      destruct D3 as (D3 & _ & _). destruct (D3 E) as (Hh0 & HM' & [w1 EW]).
      destruct L as [HW' _]. rewrite EW in HW', HM', D1, LF |- *. destruct w1 as [s1 c1 r1].
      unfold RESTORE in HW', HM', D1, LF |- *. cbn [w_s w_c w_r] in HW', HM', D1, LF |- *. unfold WINV in HW'. cbn [w_s w_c w_r] in HW'.
      destruct HW' as (_ & HREG & _). pose proof HREG as (RN & RH & RNH & _). sacc_in RNH. sacc_in RN. sacc_in RH. sacc.
      destruct LF as [LF _]. unfold FIR in LF. cbn [w_c w_r] in LF. sacc_in LF. destruct LF as (_ & LF3 & _).
      split; [rewrite <- LF3; lia|]. split; [exact Hh0|]. sacc_in HM'. sacc_in D1. split; [exact HM' | rewrite D1; exact Hh0].
Qed.

Theorem isetdict_p_dict : forall ans s z dict,
  let '(s', zr, _) := isetdict_p ans s z dict in
  (ICKs s -> ICKs s')
  /\ (zr_rc zr = Z_OK -> is_havedict s' = 1 /\ is_mode s' = is_mode s /\ is_check s' = is_check s)
  /\ (zr_rc zr <> Z_OK -> is_havedict s' = is_havedict s /\ (is_mode s' = is_mode s \/ is_mode s' = MEM) /\ is_check s' = is_check s).
Proof.
  intros ans s z dict. rewrite isetdict_p_pure. unfold isd_pure, ICKs.
  destruct (isd_reach s dict).
  - destruct (uw_pure s _ _ _ ans) as [s2|] eqn:EU; cbn [fst snd zret0 zr_rc].
    + destruct (uw_pure_dict _ _ _ _ _ _ EU) as (U1 & U2 & U3). sacc. rewrite ?U1, ?U2, ?U3.
      split; [intros H; exact H|]. split; [intros _; repeat split; reflexivity|]. intros NE; exfalso; apply NE; reflexivity.
    + sacc. split; [intros _ XX; cbv in XX; discriminate XX|]. split; [intros XX; discriminate XX|].
      intros _. split; [reflexivity|]. split; [right; reflexivity | reflexivity].
  - cbn [fst snd zret0 zr_rc]. split; [intros H; exact H|]. split.
    + intros E. exfalso. unfold isd_early_rc in E. destruct (inflateStateCheck s); [discriminate E|].
      destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)); discriminate E.
    + intros _. split; [reflexivity|]. split; [left; reflexivity | reflexivity].
Qed.

Corollary zi_setdict_dict : forall x dict ok,
  let '(x', rc) := zi_setdict x dict ok in
  (ICKs (iz_s x) -> ICKs (iz_s x'))
  /\ (ICKz (iz_s x) (iz_z x) -> ICKz (iz_s x') (iz_z x'))
  /\ (rc = Z_OK -> is_havedict (iz_s x') = 1 /\ is_mode (iz_s x') = is_mode (iz_s x))
  /\ (rc <> Z_OK -> is_havedict (iz_s x') = is_havedict (iz_s x)).
Proof.
  intros x dict ok. unfold zi_setdict. pose proof (isetdict_p_dict (wans ok) (iz_s x) (iz_z x) dict) as D.
  pose proof (isetdict_p_strm (wans ok) (iz_s x) (iz_z x) dict) as ES.
  destruct (isetdict_p (wans ok) (iz_s x) (iz_z x) dict) as [[s' zr] b]. cbn [fst snd iz_s iz_z] in ES |- *. destruct D as (D1 & D2 & D3).
  split; [exact D1|]. split.
  { intros [K A]. split; [exact (D1 K)|]. rewrite ES. intros ED.
    destruct (Z.eq_dec (zr_rc zr) Z_OK) as [E|E].
    - destruct (D2 E) as (_ & M & C). rewrite C. apply A. rewrite <- M. exact ED.
    - destruct (D3 E) as (_ & M & C). rewrite C. apply A. destruct M as [M|M]; [rewrite <- M; exact ED | rewrite M in ED; cbv in ED; discriminate ED]. }
  split; [intros E; destruct (D2 E) as (A & B & _); exact (conj A B) | intros E; exact (proj1 (D3 E))].
Qed.

Theorem stalled_call_rc : forall (s : inflate_state) (zc : ZCall) (ans : option (blk * (Z -> Z))),
  INV s -> UWS s -> ZC zc -> zc_input zc = [] -> STALLED s ->
  let rc := zr_rc (snd (fst (inflate_p ans s zc Z_NO_FLUSH))) in rc = Z_BUF_ERROR \/ rc = Z_MEM_ERROR.
Proof.
  intros s zc ans HI HUS Hz Hnil HST. cbv zeta. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
  pose proof (INV_check _ HI) as Hc.
  assert (NM : is_mode s <> MEM) by (intros EM; unfold STALLED, SC in HST; rewrite EM in HST; sc_red_in HST; exact HST).
  destruct (WINV_entry' s zc HI Hz) as [HW HP].
  destruct HUS as (HWR5 & _ & _).
  unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
  set (r0 := mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold s) (is_bits s) (zlength (zc_input zc)) (zc_avail_out zc) Z_OK).
  assert (EW0 : W0 s zc = mkW (s_entry s) (icall_of_zcall zc) r0) by reflexivity.
  assert (L : exists s' r', inf_loop ivar_ref Z_NO_FLUSH (W0 s zc) = (SLeave, mkW s' (icall_of_zcall zc) r') /\ RS r0 r').
  { unfold inf_loop. rewrite iterZ_step by (cbn [W0 w_c icall_of_zcall ic_avail_in ic_avail_out]; lia).
    rewrite EW0 in HW |- *.
    destruct (dispatch_restall Z_NO_FLUSH noflush (s_entry s) (icall_of_zcall zc) r0) as (s' & r' & EQ & HRS).
    - exact HW.
    - unfold s_entry. destruct (is_mode s =? TYPE); sacc; rewrite HWR5; discriminate.
    - subst r0. cbn [ir_have]. rewrite Hnil. reflexivity.
    - subst r0. cbn [ir_hold ir_bits]. apply SC_s_entry. exact HST.
    - exists s', r'. rewrite EQ. split; [reflexivity|exact HRS]. }
  destruct L as (s' & r' & EL & HRS). rewrite EL.
  destruct HRS as (R1 & R2 & R3 & R4 & R5 & R6). subst r0. cbn [ir_left ir_out ir_in ir_have ir_ret ir_put] in R1, R2, R3, R4, R5, R6.
  rewrite Hnil in R3. cbn [zlength length Z.of_nat] in R3.
  assert (RC : ret_model Z_NO_FLUSH (wrap32 (ir_in r' - ic_avail_in (c_rest (icall_of_zcall zc) r'))) (wrap32 (ir_out r' - ic_avail_out (c_rest (icall_of_zcall zc) r'))) r' = Z_BUF_ERROR).
  { unfold c_rest. sacc. rewrite R1, R2, R3, R4. replace (0 - 0) with 0 by lia. replace (zc_avail_out zc - zc_avail_out zc) with 0 by lia.
    change (wrap32 0) with 0. unfold ret_model. rewrite R5. reflexivity. }
  rewrite inf_leave_eq. unfold sbind. destruct (lv_cond Z_NO_FLUSH (s_rest s' r') (c_rest (icall_of_zcall zc) r') r').
  - rewrite updatewindow_dh. cbn [mbind fst snd].
    destruct (uw_pure (s_rest s' r') _ _ _ ans) as [s2|]; unfold sret; cbn [fst snd].
    + destruct (lv_fin_zr Z_NO_FLUSH s2 (c_rest (icall_of_zcall zc) r') r') as (_ & _ & Z3). rewrite Z3. left. exact RC.
    + unfold lv_mem. cbn [fst snd zret_of_icall zr_rc]. right. reflexivity.
  - unfold sret. cbn [mbind fst snd]. destruct (lv_fin_zr Z_NO_FLUSH (s_rest s' r') (c_rest (icall_of_zcall zc) r') r') as (_ & _ & Z3). rewrite Z3. left. exact RC.
Qed.

Theorem ostalled_call_rc : forall (s : inflate_state) (zc : ZCall) (ans : option (blk * (Z -> Z))),
  INV s -> ZC zc -> zc_avail_out zc = 0 -> OSTALLED s ->
  let rc := zr_rc (snd (fst (inflate_p ans s zc Z_NO_FLUSH))) in rc = Z_BUF_ERROR \/ rc = Z_MEM_ERROR.
Proof.
  intros s zc ans HI Hz Hao0 HST. cbv zeta. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
  pose proof (INV_check _ HI) as Hc.
  unfold OSTALLED in HST.
  unfold inflate_p. rewrite (inflate_m_W0 dhooks) by exact Hc.
  set (r0 := mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold s) (is_bits s) (zlength (zc_input zc)) (zc_avail_out zc) Z_OK).
  assert (EW0 : W0 s zc = mkW (s_entry s) (icall_of_zcall zc) r0) by reflexivity.
  assert (L : exists s', inf_loop ivar_ref Z_NO_FLUSH (W0 s zc) = (SLeave, mkW s' (icall_of_zcall zc) r0)).
  { unfold inf_loop. rewrite iterZ_step by (cbn [W0 w_c icall_of_zcall ic_avail_in ic_avail_out]; lia).
    rewrite EW0. rewrite (OC_s_entry_id s HST).
    destruct (dispatch_orestall Z_NO_FLUSH s (icall_of_zcall zc) r0) as [s' EQ].
    - subst r0. cbn [ir_left]. exact Hao0.
    - subst r0. cbn [ir_have]. exact LN.
    - exact HST.
    - exists s'. rewrite EQ. reflexivity. }
  destruct L as [s' EL]. rewrite EL.
  assert (RC : ret_model Z_NO_FLUSH (wrap32 (ir_in r0 - ic_avail_in (c_rest (icall_of_zcall zc) r0))) (wrap32 (ir_out r0 - ic_avail_out (c_rest (icall_of_zcall zc) r0))) r0 = Z_BUF_ERROR).
  { unfold c_rest. subst r0. sacc. replace (zlength (zc_input zc) - zlength (zc_input zc)) with 0 by lia. replace (zc_avail_out zc - zc_avail_out zc) with 0 by lia.
    change (wrap32 0) with 0. unfold ret_model. cbn [ir_ret Z.eqb andb orb]. reflexivity. }
  rewrite inf_leave_eq. unfold sbind. destruct (lv_cond Z_NO_FLUSH (s_rest s' r0) (c_rest (icall_of_zcall zc) r0) r0).
  - rewrite updatewindow_dh. cbn [mbind fst snd].
    destruct (uw_pure (s_rest s' r0) _ _ _ ans) as [s2|]; unfold sret; cbn [fst snd].
    + destruct (lv_fin_zr Z_NO_FLUSH s2 (c_rest (icall_of_zcall zc) r0) r0) as (_ & _ & Z3). rewrite Z3. left. exact RC.
    + unfold lv_mem. cbn [fst snd zret_of_icall zr_rc]. right. reflexivity.
  - unfold sret. cbn [mbind fst snd]. destruct (lv_fin_zr Z_NO_FLUSH (s_rest s' r0) (c_rest (icall_of_zcall zc) r0) r0) as (_ & _ & Z3). rewrite Z3. left. exact RC.
Qed.
