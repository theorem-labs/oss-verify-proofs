(** * spec/zmodel/InfBackXAm — BK_EXTRA: what each input helper keeps of [bk_xinv]'s record part (g-residue,
              ;        's        piece)

    [XF NI w w']: InfBackFuelTab's [RK] (the input array, [next + have = NI], put / left, the window fields) and [XS]:
    the window array kept, [last] kept or one bit, the message kept unless the mode is BAD.  Each helper of
    inflateBack's arms keeps [XF] from an [IW] start; the register side reuses BK_FUEL's run kits ([nbR], [drop1],
    [decsym_spec], [extra_spec], [table_reg], [codelens_reg], [tables_reg]), the state side is one symbolic run. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InflateInvTab InflateInvDec InflateInvArms6 InfBack InfBackArrs1 InfBackArrs3 InfBackArrs5 InfBackClinv
  InfBackTabs InfBackFuelRun InfBackFuelBM InfBackFuelOps InfBackFuelHelp InfBackFuelDec InfBackFuelLen InfBackFuelTab
  InfBackFuelCl InflateIeqArms3 InfBackArrs4.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition XS (w w' : iw) : Prop :=
  is_window (w_s w') = is_window (w_s w) /\ (is_last (w_s w') = is_last (w_s w) \/ 0 <= is_last (w_s w') <= 1)
  /\ (ic_msg (w_c w') = ic_msg (w_c w) \/ is_mode (w_s w') = BAD).

Definition XF (NI : Z) (w w' : iw) : Prop := RK NI w w' /\ XS w w'.

Lemma XS_refl : forall w, XS w w.
Proof. intros w. unfold XS. split; [reflexivity|]. split; left; reflexivity. Qed.

(** the closing of one dst'd leaf: [RK] by the register facts, [XS] by computation *)
Ltac xs_close :=
  unfold XS; cbn [w_s w_c w_r is_window is_last is_mode ic_msg icset_msg];
  split; [reflexivity|];
  split; [first [ left; reflexivity
                | right; match goal with |- context [BITSv ?h 1] =>
                           pose proof (BITSv_root h 1 ltac:(lia)); change (2 ^ 1) with 2 in *; lia end ]
         | first [left; reflexivity | right; reflexivity]].
Ltac xf_close :=
  cbn [hpost]; unfold XF; split;
  [ unfold RK; cbn [w_s w_c w_r ic_input icset_msg ir_put ir_left is_sane is_wsize is_whave is_wnext];
    split; [reflexivity|]; split; [rb_tac|]; split; [lia|]; split; [lia|]; repeat split; reflexivity
  | xs_close ].

(* ------------------------------------------------------------------------ *)
(** ** TYPE's and STORED's headers, go_bad *)
(* ------------------------------------------------------------------------ *)

Lemma type_x : forall w, IW w -> is_mode (w_s w) = TYPE ->
  hpost (fun (_ : unit) w' => XF (ir_next (w_r w) + ir_have (w_r w)) w w') (back_type_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac). clear HB.
  set (NI := ir_next r + ir_have r) in *. clearbody NI.
  destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0].
  unfold RB in HR. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, B8 |- *.
  destruct HR as (HR01 & HR02 & HR03 & HR04 & HR05).
  dst s. cbn [is_mode] in HM. subst f_mode.
  unfold back_type_am. wred.
  destruct (f_last =? 0) eqn:EL; cbn [negb]; wred.
  - nbR NI HI. wred.
    repeat (match goal with |- context [if ?b then _ else _] => destruct b end; wred).
    all: drop1; drop1; xf_close.
  - rewrite land7_small by lia. drop1. xf_close.
Qed.

Lemma stored_x : forall w, IW w -> is_mode (w_s w) = STORED ->
  hpost (fun (_ : bool) w' => XF (ir_next (w_r w) + ir_have (w_r w)) w w') (back_stored_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac). clear HB.
  set (NI := ir_next r + ir_have r) in *. clearbody NI.
  destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0].
  unfold RB in HR. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, B8 |- *.
  destruct HR as (HR01 & HR02 & HR03 & HR04 & HR05).
  dst s. cbn [is_mode] in HM. subst f_mode.
  unfold back_stored_am. wred. rewrite land7_small by lia. drop1.
  nbR NI HI. wred.
  destruct (negb _); wred.
  - xf_close.
  - change (2 ^ 0) with 1. xf_close.
Qed.

Lemma go_bad_x : forall m w, IW w ->
  hpost (fun (_ : unit) w' => XF (ir_next (w_r w) + ir_have (w_r w)) w w') (go_bad m w).
Proof.
  intros m [s c r] H. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB).
  unfold go_bad, set_msg, set_mode, abind, uc, us. cbn [hpost w_s w_c w_r]. unfold wset_s, wset_c.
  cbn [w_s w_c w_r]. unfold XF. split.
  - unfold RK. cbn [w_s w_c w_r]. split; [reflexivity|]. split; [exact HR|]. repeat split; reflexivity.
  - unfold XS. cbn [w_s w_c w_r]. split; [reflexivity|]. split; [left; reflexivity | right; reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** LEN's symbol and distance *)
(* ------------------------------------------------------------------------ *)

Lemma lsym_x : forall w, IW w -> is_mode (w_s w) = LEN ->
  hpost (fun (_ : Z) w' => XF (ir_next (w_r w) + ir_have (w_r w)) w w') (back_lsym_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *.
  pose proof HS as (_ & Htok & _ & _ & _ & _ & Hrep).
  destruct (tables_ok_facts s (Htok HM)) as (LB & DB & (extL & TL) & _).
  destruct (Hrep HM) as [REPL _].
  unfold back_lsym_am. rewrite abind_run. cbn [gs w_s].
  apply (decsym_spec (ir_next r + ir_have r) LENS _ LT_term_L LT_link_L _ _ s c r _ _ extL HR HI TL REPL).
  intros here r' HR' S' Hv' Ht' Hb' NL TM.
  cbv beta iota delta [abind us aret wset_s w_s w_c w_r]. cbn [hpost]. unfold XF. split.
  - unfold RK. cbn [w_s w_c w_r]. unfold same5 in S'. destruct S' as (P1 & P2 & _).
    split; [reflexivity|]. split; [exact HR'|]. split; [exact P1|]. split; [exact P2|]. repeat split; reflexivity.
  - unfold XS. cbn [w_s w_c w_r]. split; [reflexivity|]. split; left; reflexivity.
Qed.

Lemma dist_x : forall op w, IW w -> is_mode (w_s w) = LEN ->
  hpost (fun (_ : bool) w' => XF (ir_next (w_r w) + ir_have (w_r w)) w w') (back_dist_am op w).
Proof.
  intros op [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). clear H.
  cbn [w_s w_r] in HM |- *.
  pose proof HS as (_ & Htok & _ & _ & _ & _ & Hrep).
  destruct (tables_ok_facts s (Htok HM)) as (LB & DB & _ & (extD & TD)).
  destruct (Hrep HM) as [_ REPD].
  set (NI := ir_next r + ir_have r) in *. clearbody NI.
  (* the fields XF reads, kept by every state update on the way *)
  assert (KEEP : forall s', is_window s' = is_window s /\ is_last s' = is_last s -> SAME s s' ->
            forall c' r', c' = c \/ (exists m, c' = icset_msg c m /\ False) -> RB NI r' -> same5 r r' ->
            XF NI (mkW s c r) (mkW s' c' r')).
  { intros s' (Ew & El) (Sm & St & Ss & Sz & Sh & Sn) c' r' Ec HR' S5. destruct Ec as [-> | (m & _ & [])].
    unfold XF, RK, XS. cbn [w_s w_c w_r]. destruct S5 as (P1 & P2 & _).
    split; [split; [reflexivity|]; split; [exact HR'|]; split; [exact P1|]; split; [exact P2|];
            rewrite Ss, Sz, Sh, Sn; repeat split; reflexivity|].
    rewrite Ew, El. split; [reflexivity|]. split; left; reflexivity. }
  assert (KBAD : forall s' r' m, is_window s' = is_window s -> is_last s' = is_last s -> SAME s s' -> RB NI r' ->
            same5 r r' -> XF NI (mkW s c r) (mkW (iset_mode s' BAD) (icset_msg c m) r')).
  { intros s' r' m Ew El (Sm & St & Ss & Sz & Sh & Sn) HR' S5. unfold XF, RK, XS. cbn [w_s w_c w_r].
    destruct S5 as (P1 & P2 & _).
    split; [split; [reflexivity|]; split; [exact HR'|]; split; [exact P1|]; split; [exact P2|];
            cbn [is_sane is_wsize is_whave is_wnext iset_mode]; rewrite Ss, Sz, Sh, Sn; repeat split; reflexivity|].
    cbn [is_window is_last is_mode iset_mode]. rewrite Ew, El. split; [reflexivity|].
    split; [left; reflexivity | right; reflexivity]. }
  unfold back_dist_am. rewrite abind_us. cbv beta.
  apply (extra_spec NI); [exact HR | exact HI | cbn [is_extra iset_extra]; apply land15 |].
  intros s1 r1 Hs1 HR1 S1 Hv1 Ht1 Hb1.
  assert (SM1 : SAME s s1 /\ is_window s1 = is_window s /\ is_last s1 = is_last s).
  { destruct Hs1 as [-> | (v & Hv & ->)].
    - split; [apply SAME_extra | split; reflexivity].
    - split; [exact (SAME_trans _ _ _ (SAME_extra _ _) (SAME_length _ _)) | split; reflexivity]. }
  clear Hs1. destruct SM1 as (SM1 & W1 & L1).
  pose proof SM1 as (_ & Et & _). pose proof Et as Et'. unfold tabs in Et'.
  injection Et' as El Ew Ec En Elc Edc Elb Edb.
  assert (TD1 : tab_ok DISTS (fun i => code_at s1 (is_distcode s1) i) (is_distbits s1) extD = true).
  { rewrite Edc, Edb. apply (tab_ok_ext DISTS (fun i => code_at s (is_distcode s) i));
      [intros i _; apply tabs_code_at; exact Et | exact TD]. }
  assert (REPD1 : rep_ok (cat (is_codes s1) (is_distcode s1)) (is_distbits s1)) by (rewrite Ec, Edc, Edb; exact REPD).
  rewrite abind_gs. cbv beta.
  apply (decsym_spec NI DISTS _ LT_term_D LT_link_D _ _ s1 c r1 _ _ extD HR1 HI TD1 REPD1).
  intros here r2 HR2 S2 Hv2 Ht2 Hb2 NL TM. cbv beta.
  assert (S12 : same5 r r2) by (unfold same5 in *; lia).
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  - cbv beta iota delta [abind go_bad set_msg set_mode uc us aret wset_s wset_c w_s w_c w_r]. cbn [hpost].
    exact (KBAD s1 r2 _ W1 L1 SM1 HR2 S12).
  - rewrite abind_us. cbv beta. rewrite abind_us. cbv beta.
    apply (extra_spec NI); [exact HR2 | exact HI | cbn [is_extra iset_extra]; apply land15 |].
    intros s3 r3 Hs3 HR3 S3 Hv3 Ht3 Hb3.
    assert (SM3 : SAME s s3 /\ is_window s3 = is_window s /\ is_last s3 = is_last s).
    { destruct Hs3 as [-> | (v & Hv & ->)].
      - split; [exact (SAME_trans _ _ _ SM1 (SAME_trans _ _ _ (SAME_offset _ _) (SAME_extra _ _)))|].
        cbn [is_window is_last iset_extra iset_offset]. split; [exact W1 | exact L1].
      - split; [exact (SAME_trans _ _ _ SM1 (SAME_trans _ _ _ (SAME_offset _ _)
                  (SAME_trans _ _ _ (SAME_extra _ _) (SAME_offset _ _))))|].
        cbn [is_window is_last iset_extra iset_offset]. split; [exact W1 | exact L1]. }
    clear Hs3. destruct SM3 as (SM3 & W3 & L3).
    assert (S13 : same5 r r3) by (unfold same5 in *; lia).
    rewrite abind_gs. cbv beta. rewrite abind_gr. cbv beta.
    destruct (_ <? _).
    + cbv beta iota delta [abind go_bad set_msg set_mode uc us aret wset_s wset_c w_s w_c w_r]. cbn [hpost].
      exact (KBAD s3 r3 _ W3 L3 SM3 HR3 S13).
    + cbv beta iota delta [aret w_s w_c w_r]. cbn [hpost].
      exact (KEEP s3 (conj W3 L3) SM3 c r3 (or_introl eq_refl) HR3 S13).
Qed.
