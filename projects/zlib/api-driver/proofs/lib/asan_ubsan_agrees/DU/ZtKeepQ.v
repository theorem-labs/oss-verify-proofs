(*        (          , zlib 1.4): the requested pair (reqwrap, reqbits) across the inflate API rows a layer arm
   re-files a slot with, and the pair's carrier InflateCarReq.CARq with it. zlib 1.4's inflateReset restores wbits /
   wrap from the pair, so s1's reset / sync statements take `CARq ist`; the arms read it from the slot's zt_slot_ok
   (LibRepU / LibRepP revision 8) and so must keep it at every re-file. Only inflateReset2 (and inflateInit2 through
   it) and inflateValidate write the pair: reset2 stores a pair its own checks make legal; every other row keeps it.
   The lemmas are the twins of ZtKeepU / ZtKeepI's is_head lemmas, on the same model equations (the leaf's equation of
   U_zleaf.zliftD_leaf for the hooked rows). Model level, loads no layer text; inflatePrime / inflateUndermine /
   Api14.inflateValidate14 are DslSpec/ZArmsInf1's iprime_rq / iundermine_rq / ivalidate14_carq (the arm texts that
   need them load ZArmsInf1 already). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState InflateArms Inflate InflateHead InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog Api14 InflateInvW InflateCarReq.
(*                   (       of       ): CARw's fourth conjunct CARt = the table invariant; its rows *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarT InflateCarVal14.   (* both LIGHT: no kp frame under this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZInfKeepH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepU.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Abbreviation CARq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq.

(** the requested pair *)
Definition rq (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).

Lemma carq_rq : forall s s', rq s' = rq s -> CARq s -> CARq s'.
Proof.
  intros s s' E Q. unfold rq in E. injection E as E1 E2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq in *. rewrite E1, E2. exact Q.
Qed.

(** CARq of a state whose pair is (w, b) *)
Lemma carq_mk : forall S w b, rq S = (w, b) -> (b = 0 \/ 8 <= b <= 15) -> (b = 0 -> w <> 0) -> (Z.land w 3 = 0 -> w = 0) ->
  CARq S.
Proof.
  intros S w b E B1 B2 B3. unfold rq in E. injection E as E1 E2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq, InflateInvW.WBH. rewrite E1, E2.
  split; [destruct B1 as [B|B]; [left; exact B| right; lia]|]. split; [exact B2|]. split; [lia| exact B3].
Qed.

(* ===================================================================== *)
(** ** the pure rows *)
(* ===================================================================== *)
Lemma iresetkeep_rq : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> rq s' = rq s.
Proof.
  intros iv s z s' z' rc E. unfold inflateResetKeep, auxp in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; reflexivity|].
  destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.
Lemma ireset_rq : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> rq s' = rq s.
Proof.
  intros iv s z s' z' rc E. unfold inflateReset in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; reflexivity|].
  rewrite (iresetkeep_rq _ _ _ _ _ _ E). reflexivity.
Qed.
Lemma iresetkeep_m_carq : forall s z s' z' rc, inflateResetKeep_m s z = (s', z', rc) -> CARq s -> CARq s'.
Proof. intros s z s' z' rc E. exact (carq_rq _ _ (iresetkeep_rq _ _ _ _ _ _ E)). Qed.
Lemma ireset_m_carq : forall s z s' z' rc, inflateReset_m s z = (s', z', rc) -> CARq s -> CARq s'.
Proof. intros s z s' z' rc E. exact (carq_rq _ _ (ireset_rq _ _ _ _ _ _ E)). Qed.

Lemma igetheader_carq : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> CARq s -> CARq s'.
Proof.
  intros s hid h s' rc h' E. apply carq_rq. unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _ _; reflexivity.
Qed.

(* ===================================================================== *)
(** ** inflateReset2 / inflateInit2: the pair is stored, and it is a legal one *)
(* ===================================================================== *)
(** the three facts of the pair inflateReset2 computes from windowBits, once its two refusals are past *)
Lemma reset2_pair : forall wb (bad : bool) wrap wb',
  (if wb <? 0 then (wb <? -15, 0, - wb)
   else ((false, Z.shiftr wb 4 + 5), if wb <? 48 then Z.land wb 15 else wb)) = (bad, wrap, wb') ->
  (negb (wb' =? 0) && ((wb' <? 8) || (15 <? wb')))%bool = false ->
  (wb' = 0 \/ 8 <= wb' <= 15) /\ (wb' = 0 -> wrap <> 0) /\ (Z.land wrap 3 = 0 -> wrap = 0).
Proof.
  intros wb bad wrap wb' ET EC. apply andb_false_iff in EC.
  assert (R : wb' = 0 \/ 8 <= wb' <= 15).
  { destruct EC as [EC|EC]; [left; apply negb_false_iff in EC; apply Z.eqb_eq in EC; exact EC|].
    apply orb_false_iff in EC. destruct EC as [C1 C2]. apply Z.ltb_ge in C1, C2. right. lia. }
  clear EC. revert ET. destruct (wb <? 0) eqn:N; intros ET.
  - (* raw: wrap 0, the bits are -windowBits > 0 *)
    apply Z.ltb_lt in N. injection ET as _ E2 E3. subst wrap wb'.
    split; [exact R|]. split; [intros Z0; exfalso; lia| intros _; reflexivity].
  - apply Z.ltb_ge in N. revert ET. destruct (wb <? 48) eqn:L48; intros ET; injection ET as _ E2 E3; subst wrap wb'.
    + apply Z.ltb_lt in L48. split; [exact R|].
      rewrite Z.shiftr_div_pow2 by lia.
      assert (D : wb / 2 ^ 4 = 0 \/ wb / 2 ^ 4 = 1 \/ wb / 2 ^ 4 = 2).
      { assert (0 <= wb / 2 ^ 4 < 3) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia. }
      destruct D as [D|[D|D]]; rewrite D; (split; [intros _; lia| intros H; vm_compute in H; discriminate H]).
    + apply Z.ltb_ge in L48. exfalso. lia.
Qed.

(** a result inflateReset2 RETURNS: the pair's carrier holds when the call succeeded, and is kept otherwise *)
Lemma ireset2_carq_gen : forall iv St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2 iv hooks s z wb g = Prog.MRet ((s', z', rc), g') -> rc = Z_OK \/ CARq s -> CARq s'.
Proof.
  intros iv St hooks s z wb g s' z' rc g' E H. unfold inflateReset2 in E.
  destruct (inflateStateCheck s);
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  match type of E with context [match ?t with _ => _ end] => destruct t as [[bad wrap] wb'] eqn:ET end.
  destruct bad;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  match type of E with context [if ?c then _ else _] => destruct c eqn:EC end;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  destruct (reset2_pair _ _ _ _ ET EC) as (P1 & P2 & P3).
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([s1 g1] & E1 & E2). cbv beta zeta in E2. cbn [fst snd] in E2.
  unfold sret in E2. injection E2 as E2 _.
  apply (carq_rq _ _ (ireset_rq iv _ _ _ _ _ E2)).
  apply (carq_mk _ wrap wb'); [reflexivity| exact P1| exact P2| exact P3].
Qed.
Lemma ireset2_m_carq : forall St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2_m hooks s z wb g = Prog.MRet ((s', z', rc), g') -> CARq s -> CARq s'.
Proof. intros St hooks s z wb g s' z' rc g' E Q. exact (ireset2_carq_gen _ _ _ _ _ _ _ _ _ _ _ E (or_intror Q)). Qed.

(** a stream inflateInit2 returns has a legal pair (its inflateReset2 succeeded) *)
Lemma iinit2_carq : forall iv St (hooks : zhooks St) zc wb g st zr g',
  inflateInit2_m iv hooks zc wb g = Prog.MRet ((Some st, zr), g') -> CARq st.
Proof.
  intros iv St hooks zc wb g st zr g' E. unfold inflateInit2_m, sbind in E. apply ZtKeepU.mbind_ret_inv in E.
  destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gr]|]; [| unfold sret in E; congruence].
  cbv zeta in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([[[s2 z2] ret] g2] & E1 & E). cbv beta iota in E. cbn [fst snd] in E.
  destruct (negb (ret =? Z_OK)) eqn:Hr;
    [apply ZtKeepU.mbind_ret_inv in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E; congruence|].
  unfold sret in E. injection E as <- _ _.
  apply (ireset2_carq_gen _ _ _ _ _ _ _ _ _ _ _ E1). left. apply Bool.negb_false_iff in Hr. apply Z.eqb_eq. exact Hr.
Qed.

(* ===================================================================== *)
(** ** inflate, inflateSetDictionary, inflateCopy (1.4 row): the pair is kept *)
(* ===================================================================== *)
(** the header loop keeps the pair on every stream *)
Lemma rq_loop_h : forall iv flush x, rq (w_s (fst (snd (inf_loop_h iv flush x)))) = rq (w_s (fst x)).
Proof.
  intros iv flush x. eapply proj1. eapply (@ZInfKeepH.inf_loop_h_keepsPH (Z * Z) rq (fun _ => True) (fun _ => True)).
  all: try (intros; exact I).
  all: try (left; intros s v; reflexivity).
  all: intros; reflexivity.
Qed.

Lemma uw_rq : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> rq s' = rq s.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply ZtKeepU.mbind_ret_inv in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> rq s1 = rq s).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. reflexivity.
    - unfold sbind in E1. apply ZtKeepU.mbind_ret_inv in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; reflexivity| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). rewrite <- H1. cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : rq s2 = rq s1) by (subst s2; destruct (is_wsize s1 =? 0); reflexivity).
  clearbody s2. rewrite <- H2.
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; reflexivity.
Qed.

Lemma ileave_rq : forall St (hooks : zhooks St) flush w g s' zr g',
  inf_leave_h hooks flush w g = Prog.MRet ((s', zr), g') -> rq s' = rq (w_s w).
Proof.
  intros St hooks flush w g s' zr g' E. unfold inf_leave_h, RESTORE in E. cbv zeta in E.
  match type of E with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota in E.
  all: unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as ([so g1] & E1 & E2); cbv beta in E2; cbn [fst snd] in E2.
  all: destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _.
  all: match type of E1 with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: first [ apply uw_rq in E1; rewrite E1; reflexivity
             | unfold sret in E1; injection E1 as <- _; reflexivity
             | reflexivity ].
Qed.

Lemma ihm_rq : forall iv St (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') -> rq s' = rq s.
Proof.
  intros iv St hooks s zc flush hd g s' zr hd' g' E. unfold inflate_hm in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; reflexivity|].
  cbv zeta in E.
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s) in E.
  assert (E1 : rq s1 = rq s) by (subst s1; destruct (is_mode s =? TYPE); reflexivity).
  clearbody s1. rewrite <- E1.
  match type of E with context [inf_loop_h ?iv0 ?fl ?x] =>
    pose proof (rq_loop_h iv0 fl x) as K; destruct (inf_loop_h iv0 fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in K.
  assert (K1 : rq (w_s w1) = rq s1) by (rewrite K; reflexivity).
  destruct stop; cbv beta iota in E.
  all: first [ unfold sret in E; injection E as <- _ _ _; exact K1
             | unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as ([[s2 zr2] g2] & E2 & E3);
               cbv beta in E3; cbn [fst snd] in E3; unfold sret in E3; injection E3 as <- _ _ _;
               rewrite (ileave_rq _ _ _ _ _ _ _ _ E2); exact K1 ].
Qed.
Lemma ihm_carq : forall iv St (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') -> CARq s -> CARq s'.
Proof. intros iv St hooks s zc flush hd g s' zr hd' g' E. exact (carq_rq _ _ (ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ E)). Qed.

Lemma isetdict_carq : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> CARq s -> CARq s'.
Proof.
  intros St hooks s zc dict g s' zr g' E. apply carq_rq. unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then sret _ else _] => destruct b end).
  all: try (unfold sret in E; injection E as <- _ _; reflexivity).
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _; [| reflexivity].
  rewrite <- (uw_rq _ _ _ _ _ _ _ _ _ E1). reflexivity.
Qed.

(** the 1.4 copy carries the source's pair (zlib's memcpy of the state) *)
Lemma icopy14_carq : forall St (hooks : zhooks St) s g dd rc g',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m hooks s g = Prog.MRet ((Some dd, rc), g') ->
  CARq s -> CARq dd.
Proof.
  intros St hooks s g dd rc g' E. apply carq_rq.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; congruence|].
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gb]|]; [| unfold sret in E; congruence].
  destruct (is_window_blk s).
  - unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r2 g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
    destruct r2 as [[wb gw]|].
    + unfold sret in E. injection E as <- _ _. reflexivity.
    + unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as (u & _ & E). cbv beta in E. unfold sret in E. congruence.
  - unfold sret in E. injection E as <- _ _. reflexivity.
Qed.

(* ===================================================================== *)
(** ** zlib 1.4's HOOKED rows: inflateReset (InflateSync.inflateResetH) and inflateSync (InflateSync.V14.inflateSync_m).
    Both READ the pair (wbits := reqbits, wrap := reqwrap) and keep it; the header id is cleared or kept. The is_head
    halves are here too (ZtKeepU has the 1.3.1 rows' ireset_m_head / isync_head). *)
(* ===================================================================== *)
(** freeing the window: neither the pair nor the header id moves *)
Lemma winfree_keep : forall St (hooks : zhooks St) s g s0 g0,
  (match is_window_blk s with
   | Some b => (zfree hooks b ;; sret (iset_window (iset_window_blk s None) (arr_make 0 0)))%sm
   | None => sret s
   end) g = Prog.MRet (s0, g0) -> rq s0 = rq s /\ is_head s0 = is_head s.
Proof.
  intros St hooks s g s0 g0 E0. revert E0. destruct (is_window_blk s) as [b|]; intros E0.
  - unfold sbind in E0. apply ZtKeepU.mbind_ret_inv in E0. destruct E0 as (u & _ & E0). cbv beta in E0. unfold sret in E0.
    injection E0 as <- _. split; reflexivity.
  - unfold sret in E0. injection E0 as <- _. split; reflexivity.
Qed.

Lemma iresetH_steps : forall iv St (hooks : zhooks St) s z g s' z' rc g',
  InflateSync.inflateResetH iv hooks s z g = Prog.MRet ((s', z', rc), g') ->
  rq s' = rq s /\ (is_head s' = is_head s \/ is_head s' = 0).
Proof.
  intros iv St hooks s z g s' z' rc g' E. unfold InflateSync.inflateResetH in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; split; [reflexivity| left; reflexivity]|].
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([s1 g1] & E1 & E2). cbv beta zeta in E2. cbn [fst snd] in E2.
  unfold sret in E2. injection E2 as E2 _.
  assert (H1 : rq s1 = rq s /\ is_head s1 = is_head s).
  { revert E1. destruct (negb (is_wbits s =? is_reqbits s)); intros E1.
    - apply ZtKeepU.mbind_ret_inv in E1. destruct E1 as ([s0 g0] & E0 & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. injection E1 as <- _.
      destruct (winfree_keep _ _ _ _ _ _ E0) as [R0 H0]. split; [rewrite <- R0; reflexivity| rewrite <- H0; reflexivity].
    - unfold sret in E1. injection E1 as <- _. split; reflexivity. }
  destruct H1 as [R1 H1]. split.
  - rewrite (ireset_rq iv _ _ _ _ _ E2). exact R1.
  - destruct (ZtKeepU.ireset_head iv _ z s' z' rc E2) as [H|H]; [left; rewrite H; exact H1| right; exact H].
Qed.
Lemma iresetH_m_carq : forall St (hooks : zhooks St) s z g s' z' rc g',
  InflateSync.inflateResetH_m hooks s z g = Prog.MRet ((s', z', rc), g') -> CARq s -> CARq s'.
Proof. intros St hooks s z g s' z' rc g' E. exact (carq_rq _ _ (proj1 (iresetH_steps _ _ _ _ _ _ _ _ _ _ E))). Qed.
Lemma iresetH_m_head : forall St (hooks : zhooks St) s z g s' z' rc g',
  InflateSync.inflateResetH_m hooks s z g = Prog.MRet ((s', z', rc), g') -> is_head s' = is_head s \/ is_head s' = 0.
Proof. intros St hooks s z g s' z' rc g' E. exact (proj2 (iresetH_steps _ _ _ _ _ _ _ _ _ _ E)). Qed.

(** inflateSync at 1.4: the drain touches hold / bits; the rest are setters, the hooked reset and the wbits = 0 free *)
Lemma sync_drain14_keep : forall f s acc,
  rq (fst (InflateSync.V14.sync_drain f s acc)) = rq s /\ is_head (fst (InflateSync.V14.sync_drain f s acc)) = is_head s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [InflateSync.V14.sync_drain]; [split; reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| split; reflexivity].
  cbv zeta. lazymatch goal with |- context [InflateSync.V14.sync_drain f ?s2 ?a2] => destruct (IH s2 a2) as [A B] end.
  split; [rewrite A; reflexivity| rewrite B; reflexivity].
Qed.
Lemma sync_enter14_keep : forall s,
  rq (InflateSync.V14.sync_enter s) = rq s /\ is_head (InflateSync.V14.sync_enter s) = is_head s.
Proof.
  intros s. unfold InflateSync.V14.sync_enter. destruct (negb (Z.eqb (is_mode s) SYNC)); [| split; reflexivity].
  cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain ?f ?s2 []] =>
    destruct (sync_drain14_keep f s2 []) as [KD KH];
    destruct (InflateSync.V14.sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD, KH end.
  cbv beta iota. destruct (InflateSync.V14.syncsearch _ _) as [got x].
  split; [transitivity (rq s3); [reflexivity| rewrite KD; reflexivity]
         | transitivity (is_head s3); [reflexivity| rewrite KH; reflexivity]].
Qed.

Lemma isync14_steps : forall iv St (hooks : zhooks St) s zc g s' zr g',
  InflateSync.V14.inflateSync_m iv hooks s zc g = Prog.MRet ((s', zr), g') ->
  rq s' = rq s /\ (is_head s' = is_head s \/ is_head s' = 0).
Proof.
  intros iv St hooks s zc g s' zr g' E. unfold InflateSync.V14.inflateSync_m in E. cbv zeta in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _; split; [reflexivity| left; reflexivity]|].
  revert E. lazymatch goal with |- (if ?c then _ else _) _ = _ -> _ => destruct c end; intros E;
    [unfold sret in E; injection E as <- _ _; split; [reflexivity| left; reflexivity]|].
  destruct (sync_enter14_keep s) as [KR KH]. revert E KR KH. generalize (InflateSync.V14.sync_enter s). intros s1 E KR KH.
  revert E. destruct (InflateSync.V14.syncsearch (is_have s1) (zc_input zc)) as [got len]. cbv beta iota.
  lazymatch goal with |- (if ?c then _ else _) _ = _ -> _ => destruct c end; intros E.
  { unfold sret in E. injection E as <- _ _. split; [exact KR| left; exact KH]. }
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([[[s2 z2] r2] g2] & E1 & E2). cbv beta iota in E2. cbn [fst snd] in E2.
  destruct (iresetH_steps _ _ _ _ _ _ _ _ _ _ E1) as [R2 H2].
  apply ZtKeepU.mbind_ret_inv in E2. destruct E2 as ([s4 g4] & E3 & E4). cbv beta in E4. cbn [fst snd] in E4.
  unfold sret in E4. injection E4 as <- _ _.
  (* the state after the reset: flags restored, the wrap mask *)
  lazymatch type of E3 with context [if Z.eqb (is_wbits ?S) 0 then _ else _] => set (S3 := S) in E3 end.
  assert (K3 : rq S3 = rq s2 /\ is_head S3 = is_head s2).
  { subst S3. lazymatch goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity. }
  clearbody S3. destruct K3 as [K3r K3h].
  assert (K4 : rq s4 = rq S3 /\ is_head s4 = is_head S3).
  { revert E3. destruct (Z.eqb (is_wbits S3) 0); intros E3.
    - apply ZtKeepU.mbind_ret_inv in E3. destruct E3 as ([s0 g0] & E0 & E3). cbv beta in E3. cbn [fst snd] in E3.
      unfold sret in E3. injection E3 as <- _.
      destruct (winfree_keep _ _ _ _ _ _ E0) as [R0 H0]. split; [rewrite <- R0; reflexivity| rewrite <- H0; reflexivity].
    - unfold sret in E3. injection E3 as <- _. split; reflexivity. }
  destruct K4 as [K4r K4h].
  split.
  - transitivity (rq s4); [reflexivity|]. rewrite K4r, K3r, R2. exact KR.
  - destruct H2 as [H2|H2].
    + left. transitivity (is_head s4); [reflexivity|]. rewrite K4h, K3h, H2. exact KH.
    + right. transitivity (is_head s4); [reflexivity|]. rewrite K4h, K3h. exact H2.
Qed.
Lemma isync14_carq : forall iv St (hooks : zhooks St) s zc g s' zr g',
  InflateSync.V14.inflateSync_m iv hooks s zc g = Prog.MRet ((s', zr), g') -> CARq s -> CARq s'.
Proof. intros iv St hooks s zc g s' zr g' E. exact (carq_rq _ _ (proj1 (isync14_steps _ _ _ _ _ _ _ _ _ E))). Qed.
Lemma isync14_head : forall iv St (hooks : zhooks St) s zc g s' zr g',
  InflateSync.V14.inflateSync_m iv hooks s zc g = Prog.MRet ((s', zr), g') -> is_head s' = is_head s \/ is_head s' = 0.
Proof. intros iv St hooks s zc g s' zr g' E. exact (proj2 (isync14_steps _ _ _ _ _ _ _ _ _ E)). Qed.

(* ===================================================================== *)
(** ** CARw (InflateCarReq, board       ): reqwrap in [0, 8) and wrap tied to it in its low two bits. Its keep across
    the rows: the rows that write neither wrap nor reqwrap keep the pair [wq]; inflateValidate14 flips bit 2 of both;
    inflateReset2 / inflateInit2 store wrap = reqwrap in {0, 5, 6, 7}; the two hooked rows are the lead's
    InflateCarrier14.carw_resetH / carw_sync14. *)
(* ===================================================================== *)
#[local] Abbreviation CARw := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw.

Definition wq (s : inflate_state) : Z * Z := (is_wrap s, is_reqwrap s).

(*                   (the CARw package, TEAM BOARD       ): CARw has a third conjunct, `land wrap 3 = 0 -> flags = -1`.
   [wqf] = the pair and flags (the rows that write none of the three keep CARw: carw_wqf); [carw_wq] gives CARw of a
   state with the same pair from the first two conjuncts and the third at the new state (the resets set flags := -1;
   inflate()'s is InflateW0Frame.w0_inflate, supplied by the caller: this text stays below the carrier's cone) *)
Definition wqf (s : inflate_state) : Z * Z * Z := (is_wrap s, is_reqwrap s, is_flags s).

(*                   (       of       ): CARw's FOURTH conjunct is InflateCarReq.CARt, the table invariant
   (InflateTabSame.TABS spelled out). carw_wqf takes the row's table step [InflateCarReq.ctq s s'] (the rows give
   spec/zmodel/InflateCarT's `_ctq` lemmas); carw_wq takes CARt at the new state (the resets:
   InflateCarT.reset_good_cart / resetkeep_cart; inflate(): a premise of ihm_carw, given by its callers) *)
Lemma carw_wqf : forall s s', wqf s' = wqf s -> InflateCarReq.ctq s s' -> CARw s -> CARw s'.
Proof.
  intros s s' E TQ (Q1 & Q2 & Q3 & Q4). unfold wqf in E. injection E as E1 E2 E3.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw. rewrite E1, E2, E3.
  exact (conj Q1 (conj Q2 (conj Q3 (InflateCarReq.cart_ctq _ _ TQ Q4)))).
Qed.

Lemma carw_wq : forall s s', wq s' = wq s -> (Z.land (is_wrap s') 3 = 0 -> is_flags s' = -1) ->
  InflateCarReq.CARt s' ->
  (0 <= is_reqwrap s < 8 /\ (is_wrap s = 0 \/ Z.land (is_wrap s) 3 = Z.land (is_reqwrap s) 3)) -> CARw s'.
Proof.
  intros s s' E F T (Q1 & Q2). unfold wq in E. injection E as E1 E2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw.
  refine (conj _ (conj _ (conj F T))); [rewrite E2; exact Q1| rewrite E1, E2; exact Q2].
Qed.

(** the pure rows that write neither *)
Lemma iprime_carw : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> CARw s -> CARw s'.
Proof.
  intros s bits value s' rc E. apply carw_wqf; [| exact (InflateCarT.prime_ctq _ _ _ _ _ E)].
  unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _; reflexivity.
Qed.
Lemma iundermine_carw : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> CARw s -> CARw s'.
Proof.
  intros s c s' rc E. apply carw_wqf; [| exact (InflateCarT.undermine_ctq _ _ _ _ E)].
  unfold inflateUndermine_m in E.
  destruct (inflateStateCheck s); injection E as <- _; reflexivity.
Qed.
Lemma iresetkeep_wq : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> wq s' = wq s.
Proof.
  intros iv s z s' z' rc E. unfold inflateResetKeep, auxp in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; reflexivity|].
  destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.
Lemma ireset_wq : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> wq s' = wq s.
Proof.
  intros iv s z s' z' rc E. unfold inflateReset in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; reflexivity|].
  rewrite (iresetkeep_wq _ _ _ _ _ _ E). reflexivity.
Qed.
(* the resets leave flags = -1 on a good state (the CARw package: the third conjunct) *)
Lemma iresetkeep_flags : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> s' = s \/ is_flags s' = -1.
Proof.
  intros iv s z s' z' rc E. unfold inflateResetKeep, auxp in E.
  destruct (inflateStateCheck s); [left; injection E as <- _ _; reflexivity|].
  right. destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.
Lemma ireset_flagsm1 : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> inflateStateCheck s = false ->
  is_flags s' = -1.
Proof.
  intros iv s z s' z' rc E SC. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with (inflateStateCheck s) in E.
  rewrite SC in E. destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.
Lemma iresetkeep_m_carw : forall s z s' z' rc, inflateResetKeep_m s z = (s', z', rc) -> CARw s -> CARw s'.
Proof.
  intros s z s' z' rc E Q. destruct (iresetkeep_flags _ _ _ _ _ _ E) as [->|F]; [exact Q|].
  exact (carw_wq _ _ (iresetkeep_wq _ _ _ _ _ _ E) (fun _ => F)
           (InflateCarT.resetkeep_cart _ _ _ _ _ _ E (proj2 (proj2 (proj2 Q))))
           (conj (proj1 Q) (proj1 (proj2 Q)))).
Qed.
Lemma igetheader_carw : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> CARw s -> CARw s'.
Proof.
  intros s hid h s' rc h' E. apply carw_wqf; [| exact (InflateCarT.getheader_ctq _ _ _ _ _ _ E)].
  unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _ _; reflexivity.
Qed.

(** inflateValidate14: bit 2 of both, set or cleared *)
Lemma r8_cases : forall r, 0 <= r < 8 -> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7.
Proof. intros r H. lia. Qed.
Lemma lor4_lt8 : forall r, 0 <= r < 8 -> 0 <= Z.lor r 4 < 8.
Proof. intros r H. destruct (r8_cases r H) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (vm_compute; split; [discriminate| reflexivity]). Qed.
Lemma lnot4_lt8 : forall r, 0 <= r < 8 -> 0 <= Z.land r (Z.lnot 4) < 8.
Proof. intros r H. destruct (r8_cases r H) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (vm_compute; split; [discriminate| reflexivity]). Qed.
Lemma land3_lor4 : forall r, Z.land (Z.lor r 4) 3 = Z.land r 3.
Proof. intros r. rewrite Z.land_lor_distr_l. change (Z.land 4 3) with 0. apply Z.lor_0_r. Qed.
Lemma land3_lnot4 : forall r, Z.land (Z.land r (Z.lnot 4)) 3 = Z.land r 3.
Proof. intros r. rewrite <- Z.land_assoc. reflexivity. Qed.

Lemma ivalidate14_carw : forall s c s' rc,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateValidate14_m s c = (s', rc) -> CARw s -> CARw s'.
Proof.
  (*                   (       of       , CARw's fourth conjunct): this statement is the lead's
     spec/zmodel/InflateCarVal14.carw_validate14, which carries the fourth conjunct; the proof that stood here re-did
     the first three by cases on wrap and the two tests (the laid edition          has it) *)
  exact InflateCarVal14.carw_validate14.
Qed.

(** inflateReset2 / inflateInit2: wrap = reqwrap, one of 0, 5, 6, 7 *)
Lemma reset2_wrap8 : forall wb (bad : bool) wrap wb',
  (if wb <? 0 then (wb <? -15, 0, - wb)
   else ((false, Z.shiftr wb 4 + 5), if wb <? 48 then Z.land wb 15 else wb)) = (bad, wrap, wb') ->
  (negb (wb' =? 0) && ((wb' <? 8) || (15 <? wb')))%bool = false -> 0 <= wrap < 8.
Proof.
  intros wb bad wrap wb' ET EC. apply andb_false_iff in EC.
  assert (R : wb' = 0 \/ 8 <= wb' <= 15).
  { destruct EC as [EC|EC]; [left; apply negb_false_iff in EC; apply Z.eqb_eq in EC; exact EC|].
    apply orb_false_iff in EC. destruct EC as [C1 C2]. apply Z.ltb_ge in C1, C2. right. lia. }
  clear EC. revert ET. destruct (wb <? 0) eqn:N; intros ET.
  - injection ET as _ E2 _. subst wrap. lia.
  - apply Z.ltb_ge in N. revert ET. destruct (wb <? 48) eqn:L48; intros ET; injection ET as _ E2 E3; subst wrap wb'.
    + apply Z.ltb_lt in L48. rewrite Z.shiftr_div_pow2 by lia.
      assert (0 <= wb / 2 ^ 4 < 3) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia.
    + apply Z.ltb_ge in L48. exfalso. lia.
Qed.
Lemma ireset2_carw_gen : forall iv St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2 iv hooks s z wb g = Prog.MRet ((s', z', rc), g') -> rc = Z_OK \/ CARw s -> CARw s'.
Proof.
  intros iv St hooks s z wb g s' z' rc g' E H. unfold inflateReset2 in E.
  destruct (inflateStateCheck s) eqn:SC0;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  match type of E with context [match ?t with _ => _ end] => destruct t as [[bad wrap] wb'] eqn:ET end.
  destruct bad;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  match type of E with context [if ?c then _ else _] => destruct c eqn:EC end;
    [unfold sret in E; injection E as <- _ <- _; destruct H as [H|H]; [cbv in H; discriminate H| exact H]|].
  pose proof (reset2_wrap8 _ _ _ _ ET EC) as W8.
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([s1 g1] & E1 & E2). cbv beta zeta in E2. cbn [fst snd] in E2.
  unfold sret in E2. injection E2 as E2 _.
  (* the CARw package: the state handed to the reset is good (s, or s with its window freed), so flags := -1 *)
  assert (K1 : inflateStateCheck s1 = false).
  { revert E1. destruct (is_window_blk s) as [b|]; [destruct (negb (is_wbits s =? wb'))|]; intros E1.
    - unfold sbind in E1. apply ZtKeepU.mbind_ret_inv in E1. destruct E1 as ([u gu] & _ & E1).
      cbv beta in E1. cbn [fst snd] in E1. unfold sret in E1. injection E1 as <- _. exact SC0.
    - unfold sret in E1. injection E1 as <- _. exact SC0.
    - unfold sret in E1. injection E1 as <- _. exact SC0. }
  apply (carw_wq _ _ (ireset_wq iv _ _ _ _ _ E2));
    [ intros _; exact (ireset_flagsm1 iv _ _ _ _ _ E2 K1)
    | (* the fourth conjunct: the reset of a good state makes both table pointers dynamic *)
      exact (InflateCarT.reset_good_cart iv _ _ _ _ _ E2 K1)
    | ].
  split; [exact W8| right; reflexivity].
Qed.
Lemma ireset2_m_carw : forall St (hooks : zhooks St) s z wb g s' z' rc g',
  inflateReset2_m hooks s z wb g = Prog.MRet ((s', z', rc), g') -> CARw s -> CARw s'.
Proof. intros St hooks s z wb g s' z' rc g' E Q. exact (ireset2_carw_gen _ _ _ _ _ _ _ _ _ _ _ E (or_intror Q)). Qed.
Lemma iinit2_carw : forall iv St (hooks : zhooks St) zc wb g st zr g',
  inflateInit2_m iv hooks zc wb g = Prog.MRet ((Some st, zr), g') -> CARw st.
Proof.
  intros iv St hooks zc wb g st zr g' E. unfold inflateInit2_m, sbind in E. apply ZtKeepU.mbind_ret_inv in E.
  destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gr]|]; [| unfold sret in E; congruence].
  cbv zeta in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([[[s2 z2] ret] g2] & E1 & E). cbv beta iota in E. cbn [fst snd] in E.
  destruct (negb (ret =? Z_OK)) eqn:Hr;
    [apply ZtKeepU.mbind_ret_inv in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E; congruence|].
  unfold sret in E. injection E as <- _ _.
  apply (ireset2_carw_gen _ _ _ _ _ _ _ _ _ _ _ E1). left. apply Bool.negb_false_iff in Hr. apply Z.eqb_eq. exact Hr.
Qed.

(** inflate, inflateSetDictionary, inflateCopy (1.4 row): neither wrap nor reqwrap is written *)
Lemma wq_loop_h : forall iv flush x, wq (w_s (fst (snd (inf_loop_h iv flush x)))) = wq (w_s (fst x)).
Proof.
  intros iv flush x. eapply proj1. eapply (@ZInfKeepH.inf_loop_h_keepsPH (Z * Z) wq (fun _ => True) (fun _ => True)).
  all: try (intros; exact I).
  all: try (left; intros s v; reflexivity).
  all: intros; reflexivity.
Qed.
Lemma uw_wq : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> wq s' = wq s.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply ZtKeepU.mbind_ret_inv in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> wq s1 = wq s).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. reflexivity.
    - unfold sbind in E1. apply ZtKeepU.mbind_ret_inv in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; reflexivity| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). rewrite <- H1. cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : wq s2 = wq s1) by (subst s2; destruct (is_wsize s1 =? 0); reflexivity).
  clearbody s2. rewrite <- H2.
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; reflexivity.
Qed.
(* the CARw package: uw_wq's text for the triple (updatewindow writes the window fields only) *)
Lemma uw_wqf : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> wqf s' = wqf s.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply ZtKeepU.mbind_ret_inv in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> wqf s1 = wqf s).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. reflexivity.
    - unfold sbind in E1. apply ZtKeepU.mbind_ret_inv in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; reflexivity| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). rewrite <- H1. cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : wqf s2 = wqf s1) by (subst s2; destruct (is_wsize s1 =? 0); reflexivity).
  clearbody s2. rewrite <- H2.
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; reflexivity.
Qed.
Lemma ileave_wq : forall St (hooks : zhooks St) flush w g s' zr g',
  inf_leave_h hooks flush w g = Prog.MRet ((s', zr), g') -> wq s' = wq (w_s w).
Proof.
  intros St hooks flush w g s' zr g' E. unfold inf_leave_h, RESTORE in E. cbv zeta in E.
  match type of E with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota in E.
  all: unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as ([so g1] & E1 & E2); cbv beta in E2; cbn [fst snd] in E2.
  all: destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _.
  all: match type of E1 with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: first [ apply uw_wq in E1; rewrite E1; reflexivity
             | unfold sret in E1; injection E1 as <- _; reflexivity
             | reflexivity ].
Qed.
(*                   (the CARw package): the third conjunct at the result is a premise here; the callers give it by
   spec/zmodel/InflateW0Frame.w0_inflate (from CAR s, zcall_ok zc, the input bound and the conjunct at s) *)
Lemma ihm_carw : forall iv St (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') ->
  (Z.land (is_wrap s') 3 = 0 -> is_flags s' = -1) -> InflateCarReq.CARt s' -> CARw s -> CARw s'.
Proof.
  (*                   (       of       ): the FOURTH conjunct at the result is a premise too, as the third is: the
     callers give it by spec/zmodel/InflateTabsCall.inflate_hm_tabs (from the conjunct at s, no premise on the
     call). That lemma stands on the kp frames, and this text stays below them *)
  intros iv St hooks s zc flush hd g s' zr hd' g' E F T Q.
  apply (fun K => carw_wq s s' K F T (conj (proj1 Q) (proj1 (proj2 Q)))).
  unfold inflate_hm in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; reflexivity|].
  cbv zeta in E.
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s) in E.
  assert (E1 : wq s1 = wq s) by (subst s1; destruct (is_mode s =? TYPE); reflexivity).
  clearbody s1. rewrite <- E1.
  match type of E with context [inf_loop_h ?iv0 ?fl ?x] =>
    pose proof (wq_loop_h iv0 fl x) as K; destruct (inf_loop_h iv0 fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in K.
  assert (K1 : wq (w_s w1) = wq s1) by (rewrite K; reflexivity).
  destruct stop; cbv beta iota in E.
  all: first [ unfold sret in E; injection E as <- _ _ _; exact K1
             | unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as ([[s2 zr2] g2] & E2 & E3);
               cbv beta in E3; cbn [fst snd] in E3; unfold sret in E3; injection E3 as <- _ _ _;
               rewrite (ileave_wq _ _ _ _ _ _ _ _ E2); exact K1 ].
Qed.
Lemma isetdict_carw : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> CARw s -> CARw s'.
Proof.
  intros St hooks s zc dict g s' zr g' E.
  apply carw_wqf; [| exact (InflateCarT.setdict_ctq _ _ _ _ _ _ _ _ _ E)].
  unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then sret _ else _] => destruct b end).
  all: try (unfold sret in E; injection E as <- _ _; reflexivity).
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _; [| reflexivity].
  rewrite <- (uw_wqf _ _ _ _ _ _ _ _ _ E1). reflexivity.
Qed.
Lemma icopy14_carw : forall St (hooks : zhooks St) s g dd rc g',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m hooks s g = Prog.MRet ((Some dd, rc), g') ->
  CARw s -> CARw dd.
Proof.
  intros St hooks s g dd rc g' E. apply carw_wqf; [| exact (InflateCarT.copy14_ctq _ _ _ _ _ _ _ E)].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; congruence|].
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gb]|]; [| unfold sret in E; congruence].
  destruct (is_window_blk s).
  - unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r2 g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
    destruct r2 as [[wb gw]|].
    + unfold sret in E. injection E as <- _ _. reflexivity.
    + unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as (u & _ & E). cbv beta in E. unfold sret in E. congruence.
  - unfold sret in E. injection E as <- _ _. reflexivity.
Qed.
