(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateRel RefUpdWin1 RefInflateSafeD RefInflateSafeH RefInflateSafeK RefInflateSafeS2 RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateSafeTY RefInflateSafeTY2 RefInflateEqD RefInflateEqS RefInflateEqU.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateCall HarnessSmall ZApiInst ZTaintI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition isetdict_p (ans : option (blk * (Z -> Z))) (s : inflate_state) (z : zstrm) (dict : list Z)
  : inflate_state * ZRet * bool :=
  match inflateSetDictionary_m dhooks s (zc_none z) dict [ans] with
  | MRet (r, chs') => (r, match chs' with [] => true | _ => false end)
  | _ => ((s, zret0 z Z_STREAM_ERROR), false)
  end.

Definition zi_setdict (x : istream) (dict : list Z) (ok : bool) : istream * Z :=
  let '(s', zr, _) := isetdict_p (wans ok) (iz_s x) (iz_z x) dict in (mkIZ s' (zr_strm zr), zr_rc zr).

Definition zi_setdict_asks (x : istream) (dict : list Z) : bool :=
  snd (isetdict_p (wans true) (iz_s x) (iz_z x) dict).

Definition isd_reach (s : inflate_state) (dict : list Z) : bool :=
  negb (inflateStateCheck s)
  && negb (negb (is_wrap s =? 0) && negb (is_mode s =? DICT))
  && negb ((is_mode s =? DICT) && negb (iadler32_upd iadler32_init dict =? is_check s)).

Definition isd_early_rc (s : inflate_state) (dict : list Z) : Z :=
  if inflateStateCheck s then Z_STREAM_ERROR
  else if negb (is_wrap s =? 0) && negb (is_mode s =? DICT) then Z_STREAM_ERROR
  else Z_DATA_ERROR.

Definition isd_asked (s : inflate_state) (dict : list Z) : bool :=
  isd_reach s dict && match is_window_blk s with None => true | Some _ => false end.

Definition isd_pure (ans : option (blk * (Z -> Z))) (s : inflate_state) (z : zstrm) (dict : list Z)
  : inflate_state * ZRet * bool :=
  if isd_reach s dict then
    match uw_pure s (arr_of_list dict) (zlength dict) (zlength dict) ans with
    | None => ((iset_mode s MEM, zret0 z Z_MEM_ERROR), isd_asked s dict)
    | Some s' => ((iset_havedict s' 1, zret0 z Z_OK), isd_asked s dict)
    end
  else ((s, zret0 z (isd_early_rc s dict)), false).

Lemma inflateSetDictionary_dh : forall ans s z dict,
  inflateSetDictionary_m dhooks s (zc_none z) dict [ans]
  = MRet (fst (isd_pure ans s z dict), if isd_asked s dict then [] else [ans]).
Proof.
  intros ans s z dict. unfold inflateSetDictionary_m, isd_pure, isd_asked, isd_reach, isd_early_rc. cbn [zc_strm zc_none].
  destruct (inflateStateCheck s); [reflexivity|]. cbn [negb andb].
  destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)); [reflexivity|]. cbn [negb andb].
  destruct (is_mode s =? DICT); cbn [andb negb].
  - destruct (iadler32_upd iadler32_init dict =? is_check s); cbn [negb].
    + unfold sbind. rewrite updatewindow_dh. cbn [mbind fst snd].
      destruct (uw_pure s _ _ _ ans) as [s'|]; unfold sret; cbn [fst snd]; destruct (is_window_blk s); reflexivity.
    + reflexivity.
  - unfold sbind. rewrite updatewindow_dh. cbn [mbind fst snd].
    destruct (uw_pure s _ _ _ ans) as [s'|]; unfold sret; cbn [fst snd]; destruct (is_window_blk s); reflexivity.
Qed.

Theorem isetdict_p_pure : forall ans s z dict, isetdict_p ans s z dict = isd_pure ans s z dict.
Proof.
  intros ans s z dict. unfold isetdict_p. rewrite inflateSetDictionary_dh.
  unfold isd_pure. destruct (isd_asked s dict) eqn:EA.
  - unfold isd_asked in EA. apply andb_prop in EA. destruct EA as [ER _]. rewrite ER. destruct (uw_pure _ _ _ _ _); reflexivity.
  - destruct (isd_reach s dict); [|reflexivity]. destruct (uw_pure _ _ _ _ _); reflexivity.
Qed.

Theorem isetdict_p_ipure : forall ans s z dict,
  ipure (inflateSetDictionary_m hooks_pure s (zc_none z) dict) ans = Some (fst (isetdict_p ans s z dict)).
Proof.
  intros ans s z dict. rewrite isetdict_p_pure. unfold ipure, inflateSetDictionary_m, isd_pure, isd_reach, isd_early_rc. cbn [zc_strm zc_none].
  destruct (inflateStateCheck s); [reflexivity|]. cbn [negb andb].
  destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)); [reflexivity|]. cbn [negb andb].
  destruct (is_mode s =? DICT); cbn [andb negb].
  - destruct (iadler32_upd iadler32_init dict =? is_check s); cbn [negb]; [|reflexivity].
    unfold sbind. rewrite updatewindow_pure. cbn [mbind fst snd]. destruct (uw_pure s _ _ _ ans); reflexivity.
  - unfold sbind. rewrite updatewindow_pure. cbn [mbind fst snd]. destruct (uw_pure s _ _ _ ans); reflexivity.
Qed.

Lemma isetdict_p_strm : forall ans s z dict, zr_strm (snd (fst (isetdict_p ans s z dict))) = z.
Proof.
  intros. rewrite isetdict_p_pure. unfold isd_pure.
  destruct (isd_reach s dict); [destruct (uw_pure _ _ _ _ _)|]; reflexivity.
Qed.
Lemma isetdict_p_rc_cases : forall ans s z dict,
  let rc := zr_rc (snd (fst (isetdict_p ans s z dict))) in
  rc = Z_OK \/ rc = Z_STREAM_ERROR \/ rc = Z_DATA_ERROR \/ rc = Z_MEM_ERROR.
Proof.
  intros ans s z dict. cbv zeta. rewrite isetdict_p_pure. unfold isd_pure, isd_early_rc.
  destruct (isd_reach s dict).
  - destruct (uw_pure _ _ _ _ _); cbn [fst snd zret0 zr_rc]; [left; reflexivity | right; right; right; reflexivity].
  - cbn [fst snd zret0 zr_rc]. destruct (inflateStateCheck s); [right; left; reflexivity|].
    destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)); [right; left; reflexivity | right; right; left; reflexivity].
Qed.
Lemma isetdict_p_rc_range : forall ans s z dict, - 2 ^ 31 <= zr_rc (snd (fst (isetdict_p ans s z dict))) < 2 ^ 31.
Proof.
  intros. destruct (isetdict_p_rc_cases ans s z dict) as [E|[E|[E|E]]]; rewrite E; unfold Z_OK, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR; lia.
Qed.

Theorem isetdict_INV : forall ans s z dict, INV s -> INV (fst (fst (isetdict_p ans s z dict))).
Proof.
  intros ans s z dict HI.
  pose proof (isetdict_p_ipure ans s z dict) as E. destruct (fst (isetdict_p ans s z dict)) as [s' zr] eqn:EP.
  exact (setdict_INV s (zc_none z) dict ans s' zr HI E).
Qed.

Theorem isetdict_ATY : forall ans s z dict, INV s -> ATY s -> ATY (fst (fst (isetdict_p ans s z dict))).
Proof.
  intros ans s z dict HI HA.
  pose proof (isetdict_p_ipure ans s z dict) as E. destruct (fst (isetdict_p ans s z dict)) as [s' zr] eqn:EP.
  exact (setdict_aty s (zc_none z) dict ans s' zr HI HA E).
Qed.

Lemma UWS_havedict : forall a v, UWS a -> UWS (iset_havedict a v).
Proof. intros a v (A1 & A2 & A3). unfold UWS. sacc. exact (conj A1 (conj A2 A3)). Qed.

Lemma IEQ_havedict : forall a b v, IEQ a b -> IEQ (iset_havedict a v) (iset_havedict b v).
Proof.
  intros a b v HQ. ieq_facts HQ. unfold IEQ; cbv zeta; sacc. live_red.
  repeat match goal with |- _ /\ _ => split end; first [assumption | reflexivity | (intros X; discriminate X) | idtac].
Qed.

Section TwoHooksD.
  Context {St : Type}.
  Variable H1 : zhooks St.
  Variable H2 : zhooks St.
  Hypothesis HZ : forall a b, srel (fun r1 r2 => option_map fst r1 = option_map fst r2) (zalloc H1 a b) (zalloc H2 a b).

  Theorem inflateSetDictionary_cong : forall s1 s2 zc dict,
    INV s1 -> IEQ s1 s2 -> UWS s1 ->
    srel IRES (inflateSetDictionary_m H1 s1 zc dict) (inflateSetDictionary_m H2 s2 zc dict).
  Proof.
    intros s1 s2 zc dict I1 HQ HU. ieq_facts HQ.
    pose proof (INV_check s1 I1) as CK1.
    assert (CK2 : inflateStateCheck s2 = false) by (unfold inflateStateCheck; rewrite (proj1 (proj1 HQ)); exact CK1).
    unfold inflateSetDictionary_m. rewrite CK1, CK2. rewrite Xwrap, Xmode.
    destruct (negb (is_wrap s1 =? 0) && negb (is_mode s1 =? DICT)) eqn:G1.
    { apply srel_ret. split; [reflexivity|]. cbn [fst]. exact (conj HQ HU). }

    assert (ED : is_mode s1 = DICT).
    { destruct HU as (W & _). rewrite W in G1. cbn [Z.eqb negb andb] in G1.
      destruct (Z.eqb_spec (is_mode s1) DICT) as [E|E]; [exact E | discriminate G1]. }
    rewrite ED, Z.eqb_refl. cbv iota.
    assert (EF : is_flags s1 = 0 \/ is_flags s1 = -1 /\ False).
    { destruct HU as (_ & _ & [F|(F & M)]); [left; exact F | right]. split; [exact F|].
      rewrite ED in M. destruct M as [M|[M|M]]; discriminate M. }
    destruct EF as [F0|[_ []]].
    rewrite (Xcheck F0).
    destruct (negb (iadler32_upd iadler32_init dict =? is_check s1)).
    { apply srel_ret. split; [reflexivity|]. cbn [fst]. exact (conj HQ HU). }
    pose proof I1 as (HC & HB & HM). rewrite ED in HM. revert HM.
    unfold MF. live_red. intros [WB _].
    eapply srel_bind.
    { apply (updatewindow_cong H1 H2 HZ); [exact HC | exact WB | exact HQ | apply zlength_nonneg]. }
    intros o1 o2 Ho. destruct o1 as [t1|]; destruct o2 as [t2|]; try contradiction.
    - destruct Ho as (HQt & M1 & M2 & M3). apply srel_ret. split; [reflexivity|]. cbn [fst]. split; [apply IEQ_havedict; exact HQt|].
      apply UWS_havedict. destruct HU as (A1 & A2 & A3). unfold UWS. rewrite M1, M2, M3. exact (conj A1 (conj A2 A3)).
    - apply srel_ret. split; [reflexivity|]. cbn [fst]. split; [apply IEQ_MEM; exact HQ | apply UWS_MEM; exact HU].
  Qed.
End TwoHooksD.

Lemma isetdict_p_HK : forall gw ok s z dict,
  exists n, inflateSetDictionary_m (HK gw) s (zc_none z) dict (ok, O) = MRet (fst (isetdict_p (wans_g gw ok) s z dict), (ok, n))
            /\ snd (isetdict_p (wans_g gw ok) s z dict) = Nat.eqb n 1.
Proof.
  intros gw ok s z dict. rewrite isetdict_p_pure. unfold inflateSetDictionary_m, isd_pure, isd_asked, isd_reach, isd_early_rc. cbn [zc_strm zc_none].
  destruct (inflateStateCheck s); [exists O; split; reflexivity|]. cbn [negb andb].
  destruct (negb (is_wrap s =? 0) && negb (is_mode s =? DICT)); [exists O; split; reflexivity|]. cbn [negb andb].
  assert (TAIL : exists n : nat,
    (sbind (updatewindow (HK gw) s (arr_of_list dict) (zlength dict) (zlength dict))
     (fun so => match so with
     | Some s0 => sret (iset_havedict s0 1, zret0 z Z_OK)
     | None => sret (iset_mode s MEM, zret0 z Z_MEM_ERROR)
     end)) (ok, 0%nat)
    = MRet (fst match uw_pure s (arr_of_list dict) (zlength dict) (zlength dict) (wans_g gw ok) with
               | Some s' => (iset_havedict s' 1, zret0 z Z_OK, match is_window_blk s with Some _ => false | None => true end)
               | None => (iset_mode s MEM, zret0 z Z_MEM_ERROR, match is_window_blk s with Some _ => false | None => true end)
               end, (ok, n))
    /\ snd match uw_pure s (arr_of_list dict) (zlength dict) (zlength dict) (wans_g gw ok) with
           | Some s' => (iset_havedict s' 1, zret0 z Z_OK, match is_window_blk s with Some _ => false | None => true end)
           | None => (iset_mode s MEM, zret0 z Z_MEM_ERROR, match is_window_blk s with Some _ => false | None => true end)
           end = Nat.eqb n 1).
  { unfold sbind. rewrite updatewindow_HK. cbn [mbind fst snd].
    destruct (is_window_blk s) as [bk|];
      (destruct (uw_pure s _ _ _ (wans_g gw ok)) as [s2|]; unfold sret; cbn [fst snd]; eexists; split; reflexivity). }
  destruct (is_mode s =? DICT); cbn [andb negb].
  - destruct (iadler32_upd iadler32_init dict =? is_check s); cbn [negb andb]; [exact TAIL | exists O; split; reflexivity].
  - exact TAIL.
Qed.

Theorem IREL_setdict : forall s_a x z dict gw ok, IREL s_a x ->
  let r_a := isetdict_p (wans_g gw ok) s_a z dict in
  let r_c := isetdict_p (wans ok) (iz_s x) z dict in
  snd (fst r_a) = snd (fst r_c) /\ snd r_a = snd r_c
  /\ IREL (fst (fst r_a)) (mkIZ (fst (fst r_c)) (zr_strm (snd (fst r_c)))).
Proof.
  intros s_a x z dict gw ok (HQ & HU & I1 & I2). cbv zeta.
  change (wans ok) with (wans_g g0 ok).
  destruct (isetdict_p_HK gw ok s_a z dict) as (n1 & E1 & A1).
  destruct (isetdict_p_HK g0 ok (iz_s x) z dict) as (n2 & E2 & A2).
  pose proof (inflateSetDictionary_cong (HK gw) (HK g0) (HK_zalloc_rel gw g0) s_a (iz_s x) (zc_none z) dict I1 HQ HU (ok, O)) as R.
  rewrite E1, E2 in R. cbn [mrel] in R. destruct R as [(R1 & R2 & R3) R4]. cbn [fst snd] in R1, R2, R3, R4.
  assert (En : n1 = n2) by (injection R4; intros; assumption).
  split; [exact R1|]. split; [rewrite A1, A2, En; reflexivity|].
  unfold IREL, ICALL. cbn [iz_s]. split; [exact R2|]. split; [exact R3|].
  split; [apply isetdict_INV; exact I1 | apply isetdict_INV; exact I2].
Qed.

Corollary IREL_zi_setdict : forall s_a x dict gw ok, IREL s_a x ->
  let r_a := isetdict_p (wans_g gw ok) s_a (iz_z x) dict in
  zr_rc (snd (fst r_a)) = snd (zi_setdict x dict ok)
  /\ snd r_a = snd (isetdict_p (wans ok) (iz_s x) (iz_z x) dict)
  /\ IREL (fst (fst r_a)) (fst (zi_setdict x dict ok)).
Proof.
  intros s_a x dict gw ok HR. cbv zeta. destruct (IREL_setdict s_a x (iz_z x) dict gw ok HR) as (E1 & E2 & E3).
  unfold zi_setdict. destruct (isetdict_p (wans ok) (iz_s x) (iz_z x) dict) as [[s' zr] b]. cbn [fst snd] in *.
  rewrite E1. split; [reflexivity|]. split; [exact E2| exact E3].
Qed.
