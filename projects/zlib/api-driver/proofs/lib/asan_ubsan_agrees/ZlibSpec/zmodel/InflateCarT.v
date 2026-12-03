(*                   (            's        of       , U-MODEL row 02's carrier; the cure of my build q50). NEW,
   image-free, LIGHT.
   The table steps of the model rows that do NOT run inflate's loop, over InflateCarReq's CARt / ctq (CARw's fourth
   conjunct): inflatePrime, inflateUndermine, inflateGetHeader, updatewindow, inflateSetDictionary, inflateCopy
   (the 1.4 row), inflateResetKeep, and the pure reset of a good state. DU/ZtKeepQ's rows cite them.
   WHY A TEXT OF ITS OWN: spec/zmodel/InflateTabsCall has the same steps over InflateTabSame.TABS, but it stands on
   the kp frames, and InflateWbFrame's last line sets `Zify.zify_convert_to_euclidean_division_equations_flag` for
   every text that loads it (InflateCall and InflateLeave set it the other way). With InflateTabsCall under ZtKeepQ
   the `lia` of two of ZtKeepQ's citers changed (DU/Sp/A_wantinfT l.229, DP/Sp/A_wantinfPT l.228: q50). This text
   loads what ZtKeepQ loads already and nothing else, so ZtKeepQ stays below the frames; inflate() itself is
   InflateTabsCall.inflate_hm_tabs, given by ZtKeepQ.ihm_carw's callers (which load the frames for InflateW0Frame).
   No open proof and no assumed statement. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState InflateArms Inflate
  InflateHead InflateApi2 InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog Api14.
Import ListNotations.
Local Open Scope Z_scope.

Lemma mbind_ret_inv_c : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b, Prog.mbind m f = Prog.MRet b ->
  exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a|bs k|c|k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

(** ** the pure rows *)
Lemma prime_ctq : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> ctq s s'.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; apply ctq_refl|].
  destruct (bits =? 0); [injection E as <- _; apply ctq_refl|].
  destruct (bits <? 0); [injection E as <- _; ctq_c|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _; ctq_c.
Qed.

Lemma undermine_ctq : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> ctq s s'.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E.
  destruct (inflateStateCheck s); injection E as <- _; ctq_c.
Qed.

Lemma getheader_ctq : forall s hid h s' rc h', inflateGetHeader_m s hid h = (s', rc, h') -> ctq s s'.
Proof.
  intros s hid h s' rc h' E. unfold inflateGetHeader_m in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; apply ctq_refl|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- _ _; ctq_c.
Qed.

(** ** the resets *)
Lemma resetkeep_cart : forall iv s z s' z' rc, inflateResetKeep iv s z = (s', z', rc) -> CARt s -> CARt s'.
Proof.
  intros iv s z s' z' rc E T. unfold inflateResetKeep, auxp in E.
  destruct (inflateStateCheck s); [injection E as <- _ _; exact T|].
  destruct (iv_aux iv); injection E as <- _ _; (split; [reflexivity| intros _; split; reflexivity]).
Qed.

(** the pure reset of a good state makes both table pointers dynamic, whatever they were *)
Lemma reset_good_cart : forall iv s z s' z' rc, inflateReset iv s z = (s', z', rc) -> inflateStateCheck s = false ->
  CARt s'.
Proof.
  intros iv s z s' z' rc E SC. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0)) with (inflateStateCheck s) in E.
  rewrite SC in E.
  destruct (iv_aux iv); injection E as <- _ _; (split; [reflexivity| intros _; split; reflexivity]).
Qed.

(** ** updatewindow writes the window fields only *)
Lemma uw_ctq : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> ctq s s'.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply mbind_ret_inv_c in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> ctq s s1).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. apply ctq_refl.
    - unfold sbind in E1. apply mbind_ret_inv_c in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; ctq_c| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). apply (ctq_trans s s1 s' H1). cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : ctq s1 s2) by (subst s2; destruct (is_wsize s1 =? 0); ctq_c).
  clearbody s2. apply (ctq_trans s1 s2 s' H2).
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; ctq_c.
Qed.

(** ** inflateSetDictionary: updatewindow, then havedict; mode MEM when the window cannot be had *)
Lemma setdict_ctq : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> ctq s s'.
Proof.
  intros St hooks s zc dict g s' zr g' E. unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then sret _ else _] => destruct b end).
  all: try (unfold sret in E; injection E as <- _ _; apply ctq_refl).
  unfold sbind in E. apply mbind_ret_inv_c in E. destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _; [| ctq_c].
  refine (ctq_trans _ _ _ (uw_ctq _ _ _ _ _ _ _ _ _ E1) _). ctq_c.
Qed.

(** ** inflateCopy (the 1.4 row), as a run: the copy is the source with its own blocks and window *)
Lemma copy14_ctq : forall St (hooks : zhooks St) s g dd rc g',
  Api14.inflateCopy14_m hooks s g = Prog.MRet ((Some dd, rc), g') -> ctq s dd.
Proof.
  intros St hooks s g dd rc g' E. unfold Api14.inflateCopy14_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; congruence|].
  unfold sbind in E. apply mbind_ret_inv_c in E. destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gb]|]; [| unfold sret in E; congruence].
  destruct (is_window_blk s).
  - unfold sbind in E. apply mbind_ret_inv_c in E. destruct E as ([r2 g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
    destruct r2 as [[wb gw]|].
    + unfold sret in E. injection E as <- _ _. ctq_c.
    + unfold sbind in E. apply mbind_ret_inv_c in E. destruct E as (u & _ & E). cbv beta in E. unfold sret in E. congruence.
  - unfold sret in E. injection E as <- _ _. ctq_c.
Qed.
