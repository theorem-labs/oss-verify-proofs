(** * spec/zmodel/InfBackFuelTab — TABLE's helpers keep BK_FUEL's invariant (g-residue,           ;        's BK_FUEL)

    The register side of TABLE's header ([table_reg]: 14 bits used, fewer than 8 held after; the order loop
    [lenlens_while1] uses 3 bits a code length, [lw1_reg]), of CODELENS's body ([codelens_reg]) and of the last
    helper ([tables_reg]); the tables' side is BK_TABS (InfBackTabs: [back_table_clinv], [codelens_body_clinv],
    [back_tables_ok]) and, for the answers that end in BAD, [table_bad] / [tables_bad] here (the arrays keep their
    lengths and ARRB).  [RK NI w w']: the input, the registers' [RB], put / left and the window fields kept. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InflateInvTab InflateInvDec InflateInvArms6 InfBack InfBackArrs1 InfBackArrs3 InfBackArrs5 InfBackClinv InfBackTabs
  InfBackFuelRun InfBackFuelBM InfBackFuelHelp InfBackFuelDec InfBackFuelLen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma hpost_mono : forall {A} (Q1 Q2 : A -> iw -> Prop) a, hpost Q1 a -> (forall x w, Q1 x w -> Q2 x w) -> hpost Q2 a.
Proof. intros A Q1 Q2 [x w|w|rc w] H K; cbn [hpost] in *; [exact (K x w H) | exact I | exact I]. Qed.

Lemma hpost_match : forall {A B} (Q1 : A -> iw -> Prop) (Q : B -> iw -> Prop) (a : ares A) (k : A -> iw -> ares B),
  hpost Q1 a -> (forall x w, Q1 x w -> hpost Q (k x w)) ->
  hpost Q (match a with ARun x w => k x w | ALeave w => ALeave w | ARet rc w => ARet rc w end).
Proof. intros A B Q1 Q [x w|w|rc w] k H K; cbn [hpost] in *; [exact (K x w H) | exact I | exact I]. Qed.

Lemma hpost_and : forall {A} (Q1 Q2 : A -> iw -> Prop) a, hpost Q1 a -> hpost Q2 a ->
  hpost (fun x w => Q1 x w /\ Q2 x w) a.
Proof. intros A Q1 Q2 [x w|w|rc w] H K; cbn [hpost] in *; [exact (conj H K) | exact I | exact I]. Qed.

Definition RK (NI : Z) (w w' : iw) : Prop :=
  ic_input (w_c w') = ic_input (w_c w) /\ RB NI (w_r w') /\ ir_put (w_r w') = ir_put (w_r w)
  /\ ir_left (w_r w') = ir_left (w_r w) /\ is_sane (w_s w') = is_sane (w_s w) /\ is_wsize (w_s w') = is_wsize (w_s w)
  /\ is_whave (w_s w') = is_whave (w_s w) /\ is_wnext (w_s w') = is_wnext (w_s w).

Lemma RK_refl : forall NI w, RB NI (w_r w) -> RK NI w w.
Proof. intros NI w HR. unfold RK. split; [reflexivity|]. split; [exact HR|]. repeat split; reflexivity. Qed.

Lemma RK_trans : forall NI w1 w2 w3, RK NI w1 w2 -> RK NI w2 w3 -> RK NI w1 w3.
Proof.
  intros NI w1 w2 w3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8). unfold RK.
  rewrite B1, B3, B4, B5, B6, B7, B8. split; [exact A1|]. split; [exact B2|]. repeat split; assumption.
Qed.

(** [IW] back from [RK], the tables' side and the bits *)
Lemma IW_RK : forall s c r w', IW (mkW s c r) -> RK (ir_next r + ir_have r) (mkW s c r) w' -> IWS (w_s w') ->
  (is_mode (w_s w') <> BAD -> ir_bits (w_r w') < 8) -> IW w'.
Proof.
  intros s c r [s' c' r'] H (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8) HS HB. cbn [w_s w_c w_r] in *.
  destruct (IW_parts s c r H) as (_ & HI & _ & HW & _).
  apply (IW_mk (ir_next r + ir_have r)); [exact K2 | intros i Hi; rewrite K1; exact (HI i Hi) | exact HS | | exact HB].
  unfold IWW in *. rewrite K3, K4, K5, K6, K7, K8. exact HW.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the order loops, the registers *)
(* ------------------------------------------------------------------------ *)

Lemma lw1_reg : forall k NI s c r, RB NI r -> INP NI c -> ir_bits r < 8 ->
  hpost (fun (_ : unit) w' => RK NI (mkW s c r) w' /\ w_c w' = c
          /\ 8 * ir_have (w_r w') + ir_bits (w_r w') <= 8 * ir_have r + ir_bits r /\ ir_bits (w_r w') < 8
          /\ is_mode (w_s w') = is_mode s) (lenlens_while1 k (mkW s c r)).
Proof.
  induction k as [|k IH]; intros NI s c r HR HI B8.
  { cbn [lenlens_while1 aret hpost w_s w_c w_r]. split; [apply RK_refl; exact HR|].
    split; [reflexivity|]. split; [lia|]. split; [exact B8 | reflexivity]. }
  pose proof HR as (R1 & R2 & R3 & R4 & R5).
  cbn [lenlens_while1]. rewrite abind_gs. cbv beta.
  destruct (is_have s <? is_ncode s).
  2:{ cbn [aret hpost w_s w_c w_r]. split; [apply RK_refl; exact HR|].
      split; [reflexivity|]. split; [lia|]. split; [exact B8 | reflexivity]. }
  rewrite abind_run.
  pose proof (NEEDBITS_runb NI 3 s c r HR ltac:(lia) HI) as NB.
  destruct (NEEDBITS 3 (mkW s c r)) as [[] w1|w1|rc w1]; [| exact I | destruct NB].
  destruct NB as (r1 & -> & HR1 & S1 & T1 & Bn & Bc & Hv & Hp & Bg). unfold tcons in T1.
  pose proof HR1 as (Q1 & Q2 & Q3 & Q4 & Q5).
  cbv beta iota delta [abind BITS gr gs set_lens us DROPBITS ur wset_s wset_r w_s w_c w_r].
  destruct (RB_drop NI r1 3 HR1 ltac:(lia)) as [EW HR2]. rewrite EW.
  eapply hpost_mono; [eapply IH; [exact HR2 | exact HI | cbn; lia] |].
  intros [] [s' c' r'] (K1 & K2 & K3 & K4 & K5). cbn [w_s w_c w_r ir_have ir_bits irset_bits irset_hold] in K2, K3, K4, K5 |- *.
  split; [eapply RK_trans; [| exact K1]|].
  { unfold RK. cbn [w_s w_c w_r ir_put ir_left irset_bits irset_hold]. unfold same5 in S1.
    split; [reflexivity|]. split; [exact HR2|]. split; [lia|]. split; [lia|]. repeat split; reflexivity. }
  split; [exact K2|]. split; [lia|]. split; [exact K4 | rewrite K5; reflexivity].
Qed.

Lemma lw2_reg : forall k s c r,
  hpost (fun (_ : unit) w' => w_r w' = r /\ w_c w' = c /\ is_mode (w_s w') = is_mode s
          /\ is_sane (w_s w') = is_sane s /\ is_wsize (w_s w') = is_wsize s /\ is_whave (w_s w') = is_whave s
          /\ is_wnext (w_s w') = is_wnext s) (lenlens_while2 k (mkW s c r)).
Proof.
  induction k as [|k IH]; intros s c r.
  { cbn [lenlens_while2 aret hpost w_s w_c w_r]. repeat split; reflexivity. }
  cbn [lenlens_while2]. rewrite abind_gs. cbv beta.
  destruct (is_have s <? 19).
  2:{ cbn [aret hpost w_s w_c w_r]. repeat split; reflexivity. }
  cbv beta iota delta [abind gs set_lens us wset_s w_s w_c w_r].
  eapply hpost_mono; [apply IH|]. intros [] [s' c' r'] (K1 & K2 & K3 & K4 & K5 & K6 & K7). cbn [w_s w_c w_r] in K1, K2, K3, K4, K5, K6, K7 |- *.
  rewrite K1, K2, K3, K4, K5, K6, K7. repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's header, the registers *)
(* ------------------------------------------------------------------------ *)

Lemma table_reg : forall NI s c r, RB NI r -> INP NI c -> ir_bits r < 8 ->
  hpost (fun (ok : bool) w' => RK NI (mkW s c r) w'
     /\ 8 * ir_have (w_r w') + ir_bits (w_r w') + 14 <= 8 * ir_have r + ir_bits r /\ ir_bits (w_r w') < 8
     /\ (is_mode (w_s w') = is_mode s \/ is_mode (w_s w') = BAD) /\ (ok = true -> is_mode (w_s w') = is_mode s))
    (back_table_am (mkW s c r)).
Proof.
  intros NI s c r HR HI B8. rewrite back_table_am_eq.
  destruct r as [nx0 hv0 pt0 lf0 hd0 bt0 ri0 ro0 rt0].
  unfold RB in HR. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in HR, B8 |- *.
  destruct HR as (HR01 & HR02 & HR03 & HR04 & HR05).
  rewrite abind_run. nbR NI HI.
  cbv beta iota delta [abind BITS gr gs us DROPBITS ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c
                       w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                       irset_bits irset_hold].
  drop1. drop1. drop1.
  destruct (_ || _).
  { cbn [hpost w_s w_c w_r]. unfold RK. cbn [w_s w_c w_r ic_input icset_msg ir_put ir_left ir_have ir_bits].
    split; [|split; [lia | split; [lia | split; [right; reflexivity | intros X; discriminate X]]]].
    split; [reflexivity|]. split; [rb_tac|]. split; [lia|]. split; [lia|]. repeat split; reflexivity. }
  eapply hpost_match.
  { apply (lw1_reg 19 NI); [rb_tac | exact HI | cbn; lia]. }
  intros [] w2 (K1 & K2 & K3 & K4 & K5). destruct w2 as [s2 c2 r2]. cbn [w_s w_c w_r] in K1, K2, K3, K4, K5.
  subst c2. cbv beta.
  eapply hpost_match; [apply lw2_reg|].
  intros [] w3 (M1 & M2 & M3 & M4 & M5 & M6 & M7). destruct w3 as [s3 c3 r3]. cbn [w_s w_c w_r] in M1, M2, M3, M4, M5, M6, M7.
  subst c3 r3. cbv beta.
  unfold tab_codes_k. cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].
  destruct (inflate_table CODES (is_lens s3) 0 19 (is_codes s3) 0 7 (is_work s3)) as [[[[ret tbl] nx1] lb1] wk1].
  cbv beta iota.
  destruct (negb (ret =? 0)); cbn [hpost w_s w_c w_r].
  all: destruct K1 as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8); cbn [w_s w_c w_r ic_input ir_put ir_left] in L1, L2, L3, L4, L5, L6, L7, L8.
  all: unfold RK; cbn [w_s w_c w_r ic_input icset_msg ir_put ir_left ir_have ir_bits irset_ret].
  all: cbn [is_sane is_wsize is_whave is_wnext iset_have iset_ncode iset_ndist iset_nlen] in L5, L6, L7, L8.
  all: split; [split; [exact L1|]; split; [exact L2|]; split; [lia|]; split; [lia|];
               cbn [is_sane is_wsize is_whave is_wnext iset_mode iset_work iset_lenbits iset_next iset_lencode
                    iset_codes iset_have];
               rewrite M4, M5, M6, M7, L5, L6, L7, L8; repeat split; reflexivity|].
  all: cbn [ir_have ir_bits irset_ret] in K3, K4 |- *.
  - split; [lia|]. split; [lia|]. split; [right; reflexivity | intros X; discriminate X].
  - split; [lia|]. split; [lia|]. cbn [is_mode iset_have iset_work iset_lenbits iset_next iset_lencode iset_codes].
    rewrite M3, K5. cbn [is_mode iset_have iset_ncode iset_ndist iset_nlen]. split; [left; reflexivity | intros _; reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(** ** TABLE's header, the arrays when it ends in BAD *)
(* ------------------------------------------------------------------------ *)

Definition badpost (ok : bool) (w' : iw) : Prop :=
  ok = false -> AL3 (w_s w') /\ ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w')) /\ is_mode (w_s w') = BAD.

Lemma tab_codes_bad : forall s c r, LL1 s -> apost1 badpost (tab_codes_k (mkW s c r)).
Proof.
  intros s c r F. destruct F as ((Al1 & Aw1 & Ac1) & AR & _).
  pose proof (ARRB_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) AR Ac1 Aw1) as AR1.
  unfold tab_codes_k. cbv beta iota delta [abind gs us ur aret go_bad set_msg set_mode uc wset_s wset_r wset_c w_s w_c w_r].
  destruct (inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s)) as [[[[ret tbl] nx1] lb1] wk1].
  destruct AR1 as (AR1 & LT1 & LW1 & _). cbv beta iota.
  destruct (negb (ret =? 0)); cbn [apost1 badpost w_s].
  - intros _. unfold AL3. cbn [is_lens is_work is_codes is_mode iset_mode iset_work iset_lenbits iset_next iset_lencode
                               iset_codes].
    split; [split; [exact Al1 | split; [exact LW1 | exact LT1]]|]. split; [exact AR1 | reflexivity].
  - intros X. discriminate X.
Qed.

Lemma table_bad : forall w, AL3 (w_s w) -> ARRB (is_lens (w_s w)) (is_work (w_s w)) (is_codes (w_s w)) ->
  apost1 badpost (back_table_am w).
Proof.
  intros w (A1 & A2 & A3) AR.
  destruct w as [s c r]. cbn [w_s] in A1, A2, A3, AR. rewrite back_table_am_eq.
  dst s. cbn [is_lens is_work is_codes] in *. wred.
  nb1; wred; [| exact I | exact I].
  repeat match goal with |- context [BITSv ?h ?n] =>
    lazymatch goal with
    | _ : 0 <= BITSv h n < _ |- _ => fail
    | _ => pose proof (BITSv_root h n ltac:(lia))
    end
  end.
  match goal with |- context [if (286 <? ?a) || (30 <? ?b) then _ else _] =>
    destruct ((286 <? a) || (30 <? b)) eqn:TM end; wred.
  { cbn [apost1 badpost w_s]. intros _. unfold AL3. cbn [is_lens is_work is_codes is_mode].
    split; [split; [exact A1 | split; [exact A2 | exact A3]]|]. split; [exact AR | reflexivity]. }
  apply Bool.orb_false_elim in TM. destruct TM as [T1 T2]. apply Z.ltb_ge in T1. apply Z.ltb_ge in T2.
  eapply post_match.
  { apply lw1_one; unfold LL1, AL3; cbn [is_lens is_work is_codes is_have is_ncode is_nlen is_ndist].
    - split; [split; [exact A1 | split; [exact A2 | exact A3]]|]. split; [exact AR|].
      split; [lia|]. split; [change (2 ^ 5) with 32 in *; lia|]. split; [change (2 ^ 5) with 32 in *; lia|].
      split; [change (2 ^ 4) with 16 in *; lia|]. intros j Hj; lia.
    - lia.
    - cbn [Z.of_nat Pos.of_succ_nat]. change (2 ^ 4) with 16 in *. lia. }
  intros [] w2 (F2 & H2). destruct w2 as [s2 c2 r2]. cbn [w_s] in F2, H2.
  eapply post_match.
  { apply lw2_one; [exact F2 | destruct F2 as (_ & _ & _ & _ & _ & HN & _); lia |].
    destruct F2 as (_ & _ & Hh0 & _). cbn [Z.of_nat Pos.of_succ_nat]. lia. }
  intros [] w3 (F3 & H3). destruct w3 as [s3 c3 r3]. cbn [w_s] in F3, H3.
  exact (tab_codes_bad s3 c3 r3 F3).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** one DECODE1 *)
(* ------------------------------------------------------------------------ *)

Lemma dec1_spec : forall NI ty {B} (K : Z -> AM B) (Q : B -> iw -> Prop) s c r p root ext,
  RB NI r -> INP NI c -> tab_ok ty (fun i => code_at s p i) root ext = true -> rep_ok (cat (is_codes s) p) root ->
  (forall here r1, RB NI r1 -> same5 r r1 -> ir_have r1 <= ir_have r ->
     ir_bits r1 + 8 * ir_have r1 = ir_bits r + 8 * ir_have r ->
     1 <= code_bits here <= ir_bits r1 -> code_bits here <= root -> (ir_bits r < 8 -> ir_bits r1 - code_bits here < 8) ->
     hpost Q (K here (mkW s c r1))) ->
  hpost Q (abind (DECODE1 p root) K (mkW s c r)).
Proof.
  intros NI ty B K Q s c r p root ext HR HI TL REP HK.
  destruct (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & _).
  pose proof HR as (R1 & R2 & R3 & R4 & R5).
  unfold DECODE1. rewrite abind_run.
  pose proof (DECODE_k_runb NI 8 p (fun hold => BITSv hold root) code_bits 15 s c r HR ltac:(lia) ltac:(cbn; lia)
                (fun h Hh => need1_bound ty _ root ext h TL Hh) HI) as D1.
  destruct (DECODE_k 8 p (fun hold => BITSv hold root) code_bits (mkW s c r)) as [h1 w1|w1|rc w1];
    [| exact I | destruct D1].
  destruct D1 as (r1 & -> & HR1 & S1 & T1 & E1 & N1 & V1 & P1 & L1 & D1).
  cbv beta in E1, D1. cbv beta iota.
  pose proof HR1 as (Q1 & Q2 & Q3 & Q4 & Q5). unfold tcons in T1.
  pose proof (tab_root_entry ty _ root ext (BITSv (ir_hold r1) root) TL (BITSv_root (ir_hold r1) root ltac:(lia))) as RE.
  cbv beta in RE. rewrite <- E1 in RE.
  rewrite code_at_cat in E1. rewrite code_at_cat in D1.
  destruct RE as (HB & _ & _ & CASES).
  apply HK; [exact HR1 | exact S1 | exact V1 | exact T1 | lia | lia |]. intros B8.
  destruct CASES as [[NL TM] | (L' & BB & V & X & SUB)].
  - destruct (dec1_exit _ root REP ltac:(lia) (ir_hold r) (ir_bits r) (ir_hold r1) (ir_bits r1) h1 ltac:(lia)
                Q5 P1 E1 NL ltac:(lia) D1) as [DX | [Eb _]]; lia.
  - destruct (dec1_exit_link _ root ltac:(lia) (ir_hold r) (ir_bits r) (ir_hold r1) (ir_bits r1) h1 ltac:(lia) Q5 P1
                E1 BB D1) as [DX | [Eb1 _]]; lia.
Qed.
