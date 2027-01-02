(* unit-d (Part D, LibRepU revision 3,           ): ZtKeepU's twin for the two inflate calls whose model runs the
   window machinery: inflate() with the header record (InflateHead.inflate_hm, arm 20) and inflateSetDictionary (arm 21).
   Neither changes a stream's header pointer [is_head]. The loop part is ZInfKeepH's keepsPH instance at
   pi := is_head, G := True (every setter keeps is_head); updatewindow only grows / fills the window. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState InflateArms Inflate InflateHead InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.   (* zlib 1.4 (      ): icopy_head14; its closure sets no flag *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZInfKeepH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepU.
Import ListNotations.
Local Open Scope Z_scope.

(** the header loop keeps [is_head] on every stream *)
Lemma ih_loop_h : forall iv flush x, is_head (w_s (fst (snd (inf_loop_h iv flush x)))) = is_head (w_s (fst x)).
Proof.
  intros iv flush x. eapply proj1. eapply (@ZInfKeepH.inf_loop_h_keepsPH Z is_head (fun _ => True) (fun _ => True)).
  all: try (intros; exact I).
  all: try (left; intros s v; cbn; reflexivity).
  all: intros; cbn; reflexivity.
Qed.

(** updatewindow: a window it returns belongs to the same stream header *)
Lemma uw_head : forall St (hooks : zhooks St) s src e c g s' g',
  updatewindow hooks s src e c g = Prog.MRet (Some s', g') -> is_head s' = is_head s.
Proof.
  intros St hooks s src e c g s' g' E. unfold updatewindow, sbind in E. apply ZtKeepU.mbind_ret_inv in E.
  destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  assert (H1 : forall s1, so = Some s1 -> is_head s1 = is_head s).
  { intros s1 ->. destruct (is_window_blk s) as [b|].
    - unfold sret in E1. injection E1 as <- _. reflexivity.
    - unfold sbind in E1. apply ZtKeepU.mbind_ret_inv in E1. destruct E1 as ([r g2] & _ & E1). cbv beta in E1. cbn [fst snd] in E1.
      unfold sret in E1. destruct r as [[b gr]|]; [injection E1 as <- _; cbn; reflexivity| discriminate E1]. }
  destruct so as [s1|]; [| unfold sret in E2; discriminate E2].
  specialize (H1 s1 eq_refl). rewrite <- H1. cbv zeta in E2.
  set (s2 := if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1) in E2.
  assert (H2 : is_head s2 = is_head s1) by (subst s2; destruct (is_wsize s1 =? 0); cbn; reflexivity).
  clearbody s2. rewrite <- H2.
  repeat (match type of E2 with context [if ?b then _ else _] => destruct b end).
  all: unfold sret in E2; injection E2 as <- _; cbn; reflexivity.
Qed.

(** inflate()'s leave path keeps the loop's header pointer *)
Lemma ileave_head : forall St (hooks : zhooks St) flush w g s' zr g',
  inf_leave_h hooks flush w g = Prog.MRet ((s', zr), g') -> is_head s' = is_head (w_s w).
Proof.
  intros St hooks flush w g s' zr g' E. unfold inf_leave_h, RESTORE in E. cbv zeta in E.
  match type of E with context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota in E.
  all: unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as ([so g1] & E1 & E2); cbv beta in E2; cbn [fst snd] in E2.
  all: destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _.
  all: match type of E1 with context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: first [ apply uw_head in E1; rewrite E1; cbn; reflexivity
             | unfold sret in E1; injection E1 as <- _; cbn; reflexivity
             | cbn; reflexivity ].
Qed.

(** inflate() with the header record keeps [is_head] (the header struct may change; the pointer does not) *)
Lemma ihm_head : forall iv St (hooks : zhooks St) s zc flush hd g s' zr hd' g',
  inflate_hm iv hooks s zc flush hd g = Prog.MRet (((s', zr), hd'), g') -> is_head s' = is_head s.
Proof.
  intros iv St hooks s zc flush hd g s' zr hd' g' E. unfold inflate_hm in E.
  destruct (inflateStateCheck s); [unfold sret in E; injection E as <- _ _ _; reflexivity|].
  cbv zeta in E.
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s) in E.
  assert (E1 : is_head s1 = is_head s) by (subst s1; destruct (is_mode s =? TYPE); cbn; reflexivity).
  clearbody s1. rewrite <- E1.
  match type of E with context [inf_loop_h ?iv0 ?fl ?x] =>
    pose proof (ih_loop_h iv0 fl x) as K; destruct (inf_loop_h iv0 fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in K.
  assert (K1 : is_head (w_s w1) = is_head s1) by (rewrite K; reflexivity).
  destruct stop; cbv beta iota in E.
  all: first [ unfold sret in E; injection E as <- _ _ _; exact K1
             | unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as ([[s2 zr2] g2] & E2 & E3);
               cbv beta in E3; cbn [fst snd] in E3; unfold sret in E3; injection E3 as <- _ _ _;
               rewrite (ileave_head _ _ _ _ _ _ _ _ E2); exact K1 ].
Qed.

(** inflateSetDictionary keeps [is_head] *)
Lemma isetdict_head : forall St (hooks : zhooks St) s zc dict g s' zr g',
  inflateSetDictionary_m hooks s zc dict g = Prog.MRet ((s', zr), g') -> is_head s' = is_head s.
Proof.
  intros St hooks s zc dict g s' zr g' E. unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then sret _ else _] => destruct b end).
  all: try (unfold sret in E; injection E as <- _ _; reflexivity).
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([so g1] & E1 & E2). cbv beta in E2. cbn [fst snd] in E2.
  destruct so as [s1|]; unfold sret in E2; injection E2 as <- _ _; cbn; [| reflexivity].
  exact (uw_head _ _ _ _ _ _ _ _ _ E1).
Qed.

(** inflateCopy: the copy names the source's header (zlib's memcpy of the state; only the self / window blocks are new) *)
Lemma icopy_head : forall St (hooks : zhooks St) s g dd rc g',
  InflateApi2.inflateCopy_m hooks s g = Prog.MRet ((Some dd, rc), g') -> is_head dd = is_head s.
Proof.
  intros St hooks s g dd rc g' E. unfold InflateApi2.inflateCopy_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; congruence|].
  unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r as [[b gb]|]; [| unfold sret in E; congruence].
  destruct (is_window_blk s).
  - unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r2 g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
    destruct r2 as [[wb gw]|].
    + unfold sret in E. injection E as <- _ _. cbn. reflexivity.
    + unfold sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as (u & _ & E). cbv beta in E. unfold sret in E. congruence.
  - unfold sret in E. injection E as <- _ _. cbn. reflexivity.
Qed.
(** zlib 1.4 (      ,           ): the same for the 1.4 row (the copy's window bytes differ, not its header id) *)
Lemma icopy_head14 : forall St (hooks : zhooks St) s g dd rc g',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m hooks s g = Prog.MRet ((Some dd, rc), g') ->
  is_head dd = is_head s.
Proof.
  intros St hooks s g dd rc g' E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m in E.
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

Print Assumptions ihm_head.
Print Assumptions icopy_head.
Print Assumptions isetdict_head.
