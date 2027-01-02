(** * spec/zmodel/InfBackFuelDec — one table symbol and one run of extra bits, on inflateBack's registers
    (g-residue,           ;        's BK_FUEL)

    [decsym_spec]: LEN's and the distance's [DECODE1 ; (DECODE2 ; DROPBITS root, for a link) ; DROPBITS here.bits]
    over a valid replayable table uses at least one input bit and leaves fewer than 8 bits held when it starts
    with fewer than 8 (InflateInvDec's [dec1_exit] / [dec1_exit_link] / [dec2_exit], as in inflate's [P_LEN]);
    [extra_spec]: [back_extra_am].  Both are stated for any continuation, over abstract records. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InflateInvTab InflateInvDec InfBack InfBackFuelRun InfBackFuelBM InfBackFuelHelp.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma same5_set_dropped : forall r r1 n, same5 r r1 ->
  same5 r (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) n)) (ir_bits r1 - n)).
Proof. intros r r1 n S. unfold same5 in *. cbn. exact S. Qed.

Section Dec.
  Variables (NI : Z) (ty : codetype) (LT : Z -> bool).
  Hypothesis LT_term : forall e mb, is_linkop (code_op e) = false -> term_ok ty mb e = true -> LT e = false.
  Hypothesis LT_link : forall e, 1 <= code_op e <= 15 -> LT e = true.

  Lemma decsym_spec : forall {B} (K : Z -> AM B) (Q : B -> iw -> Prop) s c r p root ext,
    RB NI r -> INP NI c ->
    tab_ok ty (fun i => code_at s p i) root ext = true -> rep_ok (cat (is_codes s) p) root ->
    (forall here r', RB NI r' -> same5 r r' -> ir_have r' <= ir_have r ->
       8 * ir_have r' + ir_bits r' < 8 * ir_have r + ir_bits r ->
       (ir_bits r < 8 -> ir_bits r' < 8) ->
       is_linkop (code_op here) = false -> (exists mb, term_ok ty mb here = true) ->
       hpost Q (K here (mkW s c r'))) ->
    hpost Q (abind (DECODE1 p root) (fun h1 =>
               abind (if LT h1 then abind (DECODE2 p h1) (fun h2 => abind (DROPBITS (code_bits h1)) (fun _ => aret h2))
                      else aret h1)
                     (fun here => abind (DROPBITS (code_bits here)) (fun _ => K here))) (mkW s c r)).
  Proof.
    intros B K Q s c r p root ext HR HI TL REP HK.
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
    destruct RE as (HB & _ & _ & [[NL TM] | (L' & BB & V & X & SUB)]).
    - (* a terminal entry at the root *)
      rewrite (LT_term h1 root NL TM). cbv beta iota delta [abind DROPBITS ur aret wset_r w_s w_c w_r].
      destruct (RB_drop NI r1 (code_bits h1) HR1 ltac:(lia)) as [EW HR2]. rewrite EW.
      apply HK; [exact HR2 | apply same5_set_dropped; exact S1 | cbn; lia | cbn; lia | | exact NL | exists root; exact TM].
      cbn [ir_bits irset_bits]. intros B8.
      destruct (dec1_exit _ root REP ltac:(lia) (ir_hold r) (ir_bits r) (ir_hold r1) (ir_bits r1) h1 ltac:(lia)
                  Q5 P1 E1 NL ltac:(lia) D1) as [DX | [Eb _]]; lia.
    - (* a link: the sub-table's entry *)
      assert (L : 1 <= code_op h1 <= 15) by lia.
      rewrite (LT_link h1 L). cbv beta iota delta [abind]. unfold DECODE2.
      set (ix2 := fun hold => code_val h1 + Z.shiftr (BITSv hold (code_bits h1 + code_op h1)) (code_bits h1)).
      set (nd2 := fun here => wrap32 (code_bits h1 + code_bits here)).
      pose proof (DECODE_k_runb NI 8 p ix2 nd2 30 s c r1 HR1 ltac:(lia) ltac:(cbn; lia)
                    (fun h Hh => need2_bound ty _ root ext h1 h TL Hh L' BB (fun j Hj => proj2 (SUB j Hj))) HI) as D2.
      destruct (DECODE_k 8 p ix2 nd2 (mkW s c r1)) as [h2 w2|w2|rc w2]; [| exact I | destruct D2].
      destruct D2 as (r2 & -> & HR2 & S2 & T2 & E2 & N2 & V2 & P2 & L2 & D2).
      unfold ix2, nd2 in *. clear ix2 nd2. cbv beta in E2, N2, D2.
      pose proof HR2 as (Q21 & Q22 & Q23 & Q24 & Q25). unfold tcons in T2.
      set (j := Z.shiftr (BITSv (ir_hold r2) (code_bits h1 + code_op h1)) (code_bits h1)) in E2.
      pose proof (shiftr_BITSv_sub (ir_hold r2) (code_bits h1) (code_op h1) ltac:(lia) ltac:(lia)) as Hj.
      destruct (SUB j Hj) as [NL2 TM2]. rewrite <- E2 in NL2, TM2.
      pose proof (term_ok_bits _ _ _ TM2) as B2.
      rewrite (wrap32_id (code_bits h1 + code_bits h2)) in N2 by lia.
      cbv beta iota delta [abind DROPBITS ur aret wset_r w_s w_c w_r].
      destruct (RB_drop NI r2 (code_bits h1) HR2 ltac:(lia)) as [EW HR3]. rewrite EW.
      cbn [ir_hold ir_bits irset_bits irset_hold].
      destruct (RB_drop NI _ (code_bits h2) HR3 ltac:(cbn; lia)) as [EW2 HR4].
      cbn [ir_hold ir_bits irset_bits irset_hold] in EW2, HR4. rewrite EW2.
      apply HK; [exact HR4 | unfold same5 in *; cbn; lia | cbn; lia | cbn; lia | | exact NL2 | exists (15 - root); exact TM2].
      cbn [ir_bits irset_bits]. intros B8.
      assert (LK : is_linkop (code_op h1) = true) by (apply is_linkop_true; lia).
      pose proof (code_bits_bound h2) as CB2. pose proof (code_op_bound h1) as OB1.
      rewrite code_at_cat in E2. subst j. rewrite BB in E2.
      assert (D2' : ir_bits r2 = ir_bits r1 \/ (ir_bits r1 + 8 <= ir_bits r2 /\ ir_bits r2 - 8 < root + code_bits (cat (is_codes s) p
                      (code_val h1 + Z.shiftr (BITSv (htrunc (ir_hold r2) (ir_bits r2 - 8)) (root + code_op h1)) root)))).
      { destruct D2 as [DX | [DX DY]]; [left; exact DX | right; split; [exact DX|]].
        cbv beta in DY. rewrite code_at_cat, BB in DY.
        rewrite wrap32_id in DY by (match goal with |- context [root + code_bits ?e] => pose proof (code_bits_bound e) end;
                                    lia).
        exact DY. }
      destruct (dec2_exit _ root REP ltac:(lia) (ir_hold r1) (ir_bits r1) (ir_hold r2) (ir_bits r2) h1 h2 E1 LK
                  ltac:(lia) ltac:(lia) BB ltac:(lia) ltac:(lia) Q25 P2 E2 ltac:(lia) D2') as [DX | [Eb _]]; [lia|].
      destruct (dec1_exit_link _ root ltac:(lia) (ir_hold r) (ir_bits r) (ir_hold r1) (ir_bits r1) h1 ltac:(lia) Q5 P1
                  E1 BB D1) as [DX | [Eb1 _]]; lia.
  Qed.
End Dec.

(** [back_extra_am]: [NEEDBITS(extra); v = BITS(extra); DROPBITS(extra)] when [extra != 0] *)
Lemma extra_spec : forall NI {B} (add : inflate_state -> Z -> inflate_state) (K : AM B) (Q : B -> iw -> Prop) s c r,
  RB NI r -> INP NI c -> 0 <= is_extra s <= 15 ->
  (forall s' r', (s' = s \/ exists v, 0 <= v < 2 ^ is_extra s /\ s' = add s v) -> RB NI r' -> same5 r r' ->
     ir_have r' <= ir_have r -> 8 * ir_have r' + ir_bits r' <= 8 * ir_have r + ir_bits r ->
     (ir_bits r < 8 -> ir_bits r' < 8) -> hpost Q (K (mkW s' c r'))) ->
  hpost Q (abind (back_extra_am add) (fun _ => K) (mkW s c r)).
Proof.
  intros NI B add K Q s c r HR HI HE HK. pose proof HR as (R1 & R2 & R3 & R4 & R5).
  unfold back_extra_am. rewrite abind_run. rewrite abind_run. cbn [gs w_s].
  destruct (is_extra s =? 0).
  { cbn [aret]. apply HK; [left; reflexivity | exact HR | apply same5_refl | lia | lia | tauto]. }
  rewrite abind_run.
  pose proof (NEEDBITS_runb NI (is_extra s) s c r HR ltac:(lia) HI) as NB.
  destruct (NEEDBITS (is_extra s) (mkW s c r)) as [[] w1|w1|rc w1]; [| exact I | destruct NB].
  destruct NB as (r1 & -> & HR1 & S1 & T1 & Bn & Bc & Hv & Hp & Bg). unfold tcons in T1.
  pose proof HR1 as (Q1 & Q2 & Q3 & Q4 & Q5).
  cbv beta iota delta [abind BITS gr us DROPBITS ur aret wset_s wset_r w_s w_c w_r].
  destruct (RB_drop NI r1 (is_extra s) HR1 ltac:(lia)) as [EW HR2]. rewrite EW.
  apply HK; [right | exact HR2 | apply same5_set_dropped; exact S1 | cbn; lia | cbn; lia | cbn; lia].
  eexists. split; [| reflexivity]. apply BITSv_root. lia.
Qed.
