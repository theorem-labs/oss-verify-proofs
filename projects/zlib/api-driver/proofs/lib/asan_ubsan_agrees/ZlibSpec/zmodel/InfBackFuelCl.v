(** * spec/zmodel/InfBackFuelCl — CODELENS's body and TABLE's last helper, the registers (g-residue,           ;
           's BK_FUEL)

    [codelens_reg]: one code length (a literal, or a repeat with its extra bits) uses its bits and leaves fewer than
    8 held unless it ends in BAD ([dec1_spec] for the code-length code, then [NEEDBITS(here.bits + k)]);
    [tables_reg]: [back_tables_am] uses no input. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InflateInvTab InflateInvDec InflateInvArms6 InfBack InfBackArrs1 InfBackArrs3 InfBackArrs5 InfBackClinv InfBackTabs
  InfBackFuelRun InfBackFuelBM InfBackFuelHelp InfBackFuelDec InfBackFuelLen InfBackFuelTab InflateIeqArms3 InfBackArrs4.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac cl_red := cbv beta iota delta [abind DROPBITS BITS ur gr gs set_lens lens_repeat us uc aret go_bad set_msg set_mode
                                    wset_s wset_r wset_c w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits
                                    ir_in ir_out ir_ret irset_bits irset_hold].

Ltac cl_rk := cbn [hpost]; unfold RK; cbn [w_s w_c w_r ic_input icset_msg ir_put ir_left ir_have ir_bits];
  split; [split; [reflexivity|]; split; [rb_tac|]; split; [lia|]; split; [lia|]; repeat split; reflexivity|];
  split; [lia|].
Ltac cl_ok := split; [intros _; lia | split; [left; reflexivity | split; [intros _; reflexivity | intros X; discriminate X]]].
Ltac cl_bad := split; [cbn; intros X; exfalso; apply X; reflexivity | split; [right; reflexivity | split; [intros X; discriminate X | intros _; reflexivity]]].

(** the repeat's tail: the "too many" check, then the repeat *)
Ltac cl_tail :=
  match goal with |- context [if ?b then _ else _] => destruct b end; cl_red;
  [ cl_rk; cl_bad
  | match goal with |- context [loopZ ?a ?b ?c] => destruct (loopZ a b c) as [[?l' ?h'] ?c'] end; cbv beta iota;
    cl_rk; cl_ok ].

Lemma codelens_reg : forall NI s c r, RB NI r -> INP NI c -> ir_bits r < 8 -> bk_clinv s ->
  hpost (fun (ok : bool) w' => RK NI (mkW s c r) w'
     /\ 8 * ir_have (w_r w') + ir_bits (w_r w') <= 8 * ir_have r + ir_bits r
     /\ (is_mode (w_s w') <> BAD -> ir_bits (w_r w') < 8) /\ (is_mode (w_s w') = is_mode s \/ is_mode (w_s w') = BAD)
     /\ (ok = true -> is_mode (w_s w') = is_mode s) /\ (ok = false -> is_mode (w_s w') = BAD)) (codelens_body (mkW s c r)).
Proof.
  intros NI s c r HR HI B8 CL.
  destruct CL as (HNL & HND & HH & CTOK & CREP & HLB & HLV & AL & AW & AC & AR).
  unfold ctab_ok in CTOK. destruct (ctab_ok_cases _ _ _ _ CTOK) as (Elc & Hnx & TC). unfold ctab_rep in CREP.
  assert (TC' : tab_ok CODES (fun i => code_at s (is_lencode s) i) (is_lenbits s) (is_next s) = true).
  { rewrite Elc. apply (tab_ok_ext CODES (cat (is_codes s) (CDyn 0)));
      [intros i _; rewrite code_at_cat; reflexivity | exact TC]. }
  unfold codelens_body. rewrite abind_gs. cbv beta.
  apply (dec1_spec NI CODES _ _ s c r _ _ _ HR HI TC' CREP).
  intros here r1 HR1 S1 V1 T1 CB1 CBr DX1. specialize (DX1 B8). cbv beta.
  destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0].
  destruct r1 as [nx hv pt lf hd bt ri ro rt].
  unfold RB, same5 in HR, HR1, S1.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, HR1, S1, V1, T1, CB1, DX1, B8 |- *.
  destruct HR as (HR01 & HR02 & HR03 & HR04 & HR05). destruct HR1 as (HR11 & HR12 & HR13 & HR14 & HR15).
  destruct (code_val here <? 16).
  { cl_red. drop1. cl_rk. cl_ok. }
  cl_red.
  destruct (code_val here =? 16); cbv beta iota.
  { nbR NI HI. cl_red. drop1.
    destruct (_ =? 0); cl_red.
    { cl_rk. cl_bad. }
    drop1. cl_red. cl_tail. }
  destruct (code_val here =? 17); cbv beta iota.
  { nbR NI HI. cl_red. drop1. drop1. cl_red. cl_tail. }
  nbR NI HI. cl_red. drop1. drop1. cl_red. cl_tail.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's last helper *)
(* ------------------------------------------------------------------------ *)

Ltac tb_red := cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].

Lemma tables_reg : forall NI s c r, RB NI r ->
  hpost (fun (_ : unit) w' => RK NI (mkW s c r) w' /\ ir_have (w_r w') = ir_have r /\ ir_bits (w_r w') = ir_bits r
     /\ (is_mode (w_s w') = BAD \/ is_mode (w_s w') = LEN \/ is_mode (w_s w') = is_mode s)) (back_tables_am (mkW s c r)).
Proof.
  intros NI s c r HR. unfold back_tables_am. rewrite abind_gs. cbv beta.
  assert (G : forall w', w_c w' = c \/ (exists m, w_c w' = icset_msg c m) -> RB NI (w_r w') ->
    ir_put (w_r w') = ir_put r -> ir_left (w_r w') = ir_left r -> is_sane (w_s w') = is_sane s ->
    is_wsize (w_s w') = is_wsize s -> is_whave (w_s w') = is_whave s -> is_wnext (w_s w') = is_wnext s ->
    RK NI (mkW s c r) w').
  { intros w' Ec HR' P L E1 E2 E3 E4. unfold RK. cbn [w_s w_c w_r].
    split; [destruct Ec as [-> | (m & ->)]; reflexivity|]. split; [exact HR'|]. repeat split; assumption. }
  destruct (is_mode s =? BAD).
  { cbn [aret hpost w_s w_c w_r]. split; [apply RK_refl; exact HR|]. split; [reflexivity|]. split; [reflexivity|].
    right; right; reflexivity. }
  destruct (arr_get (is_lens s) 256 =? 0); tb_red.
  { cbn [hpost]. split; [apply G; cbn; [right; eexists; reflexivity | exact HR | reflexivity ..]|].
    split; [reflexivity|]. split; [reflexivity|]. left; reflexivity. }
  match goal with |- context [inflate_table LENS ?a ?b ?d ?e ?f ?g ?h] => destruct (inflate_table LENS a b d e f g h)
    as [[[[ret1 tbl1] nx1] lb1] wk1] end.
  cbv beta iota. destruct (negb (ret1 =? 0)); tb_red.
  { cbn [hpost]. split; [apply G; cbn; [right; eexists; reflexivity | exact HR | reflexivity ..]|].
    split; [reflexivity|]. split; [reflexivity|]. left; reflexivity. }
  match goal with |- context [inflate_table DISTS ?a ?b ?d ?e ?f ?g ?h] => destruct (inflate_table DISTS a b d e f g h)
    as [[[[ret2 tbl2] nx2] lb2] wk2] end.
  cbv beta iota. destruct (negb (ret2 =? 0)); tb_red; cbn [hpost].
  - split; [apply G; cbn; [right; eexists; reflexivity | exact HR | reflexivity ..]|].
    split; [reflexivity|]. split; [reflexivity|]. left; reflexivity.
  - split; [apply G; cbn; [left; reflexivity | exact HR | reflexivity ..]|].
    split; [reflexivity|]. split; [reflexivity|]. right; left; reflexivity.
Qed.

Lemma tables_bad : forall s c r, bk_clinv s ->
  apost1 (fun (_ : unit) w' => is_mode (w_s w') <> LEN ->
          AL3 (w_s w') /\ ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w'))) (back_tables_am (mkW s c r)).
Proof.
  intros s c r CL. destruct CL as (_ & _ & _ & _ & _ & _ & _ & AL & AW & AC & AR).
  unfold back_tables_am. rewrite abind_gs. cbv beta.
  destruct (is_mode s =? BAD).
  { cbn [aret apost1 w_s]. intros _. split; [split; [exact AL | split; [exact AW | exact AC]] | exact AR]. }
  destruct (arr_get (is_lens s) 256 =? 0); tb_red.
  { cbn [apost1 w_s]. intros _. split; [split; [exact AL | split; [exact AW | exact AC]] | exact AR]. }
  pose proof (ARRB_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) AR AC AW) as AR1.
  destruct (inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s)) as [[[[ret1 tbl1] nx1] lb1] wk1].
  destruct AR1 as (AR1 & LT1 & LW1 & _).
  cbv beta iota. destruct (negb (ret1 =? 0)); tb_red.
  { cbn [apost1 w_s]. intros _. unfold AL3. cbn [is_lens is_work is_codes iset_mode iset_work iset_lenbits iset_next
                                                 iset_lencode iset_codes].
    split; [split; [exact AL | split; [exact LW1 | exact LT1]] | exact AR1]. }
  match goal with |- context [inflate_table DISTS ?a ?b ?d ?e ?f ?g ?h] =>
    pose proof (ARRB_table DISTS a b d e f g h AR1 LT1 LW1) as AR2; destruct (inflate_table DISTS a b d e f g h)
    as [[[[ret2 tbl2] nx2] lb2] wk2] end.
  destruct AR2 as (AR2 & LT2 & LW2 & _).
  cbv beta iota. destruct (negb (ret2 =? 0)); tb_red; cbn [apost1 w_s].
  - intros _. unfold AL3. cbn [is_lens is_work is_codes iset_mode iset_work iset_distbits iset_next iset_distcode
                               iset_codes iset_lenbits iset_lencode].
    split; [split; [exact AL | split; [exact LW2 | exact LT2]] | exact AR2].
  - intros X. exfalso. apply X. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** CODELENS's body moves [have] on when it answers [true] (the loop's 321 trips suffice) *)
(* ------------------------------------------------------------------------ *)

Ltac prog_tail HB AL HLV :=
  match goal with |- context [if ?nl + ?nd <? ?hv + ?cp then _ else _] =>
    destruct (Z.ltb_spec (nl + nd) (hv + cp)) as [OV|OK]; wred;
    [ cbn [apost1]; intros X; discriminate X | ];
    rewrite lens_repeat_eq; wred;
    match goal with |- context [loopZ cp (lrstep ?Bv) (?l0, hv, cp)] =>
      let EL := fresh "EL" in let RI := fresh "RI" in
      pose proof (lrepeat_inv cp Bv l0 hv HB AL ltac:(lia) ltac:(lia) ltac:(lia) HLV) as RI;
      destruct (loopZ cp (lrstep Bv) (l0, hv, cp)) as [[?l' ?h'] ?c'] eqn:EL;
      let RI' := fresh "RI'" in
      pose proof (RINV_eq _ _ _ _ RI EL) as RI'; clear RI; cbn [RINV] in RI';
      destruct RI' as (?RI1 & _);
      cbn [apost1 w_s is_have]; intros _; lia
    end
  end.

Lemma codelens_prog : forall s c r, bk_clinv s -> is_have s < is_nlen s + is_ndist s ->
  apost1 (fun (ok : bool) w' => ok = true -> is_have s + 1 <= is_have (w_s w')) (codelens_body (mkW s c r)).
Proof.
  intros s c r CL HLT. dst s.
  destruct CL as (HNL & HND & HH & CTOK & CREP & HLB & HLV & AL & AW & AC & AR).
  cbn [is_nlen is_ndist is_have is_lens is_work is_codes is_lenbits] in HNL, HND, HH, HLB, HLV, AL, AW, AC, AR, HLT |- *.
  unfold codelens_body. wred.
  dc1; wred; [| exact I | exact I].
  pose proof (code_val_bound here) as CVB.
  destruct (Z.ltb_spec (code_val here) 16) as [V16|V16]; wred.
  { cbn [apost1 w_s is_have]. intros _. rewrite (wrap32_id (f_have + 1)) by lia. lia. }
  destruct (code_val here =? 16) eqn:E16; wred.
  { nb1; wred; [| exact I | exact I].
    destruct (Z.eqb_spec f_have 0) as [Z0|NZ]; wred.
    { cbn [apost1]. intros X; discriminate X. }
    pose proof (HLV (f_have - 1) ltac:(lia)) as RB.
    match goal with |- context [BITSv ?h 2] => pose proof (BITSv_root h 2 ltac:(lia)) as B2; change (2 ^ 2) with 4 in B2 end.
    prog_tail RB AL HLV. }
  destruct (code_val here =? 17) eqn:E17; wred.
  { nb1; wred; [| exact I | exact I].
    match goal with |- context [BITSv ?h 3] => pose proof (BITSv_root h 3 ltac:(lia)) as B3; change (2 ^ 3) with 8 in B3 end.
    assert (RB : 0 <= 0 <= 15) by lia.
    prog_tail RB AL HLV. }
  nb1; wred; [| exact I | exact I].
  match goal with |- context [BITSv ?h 7] => pose proof (BITSv_root h 7 ltac:(lia)) as B7; change (2 ^ 7) with 128 in B7 end.
  assert (RB : 0 <= 0 <= 15) by lia.
  prog_tail RB AL HLV.
Qed.
