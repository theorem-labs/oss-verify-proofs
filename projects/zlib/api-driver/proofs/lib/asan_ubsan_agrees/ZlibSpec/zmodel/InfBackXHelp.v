(** * spec/zmodel/InfBackXHelp — BK_EXTRA: each input helper keeps [IW] and [XR] (g-residue,           )

    [XR w]: [bk_xinv]'s record part (wsize, the window's length and bytes at every index, the input array exactly
    next + have long, [last] one bit, no message unless BAD, [sane]).  Each helper of inflateBack's arms keeps [IW]
    (BK_FUEL's [*_fuel]) and [XR] (InfBackFuelTab's [RK] with InfBackXAm / InfBackXAll's window, [last] and message
    facts), with the extra facts the arms use. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InfBack InfBackClinv InfBackFuelRun InfBackFuelBM InfBackFuelHelp InfBackFuelLen InfBackFuelTab
  InfBackFuelCl InfBackFuelTab2 InfBackXAm InfBackXAll InfBackXTrip.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition XR (w : iw) : Prop :=
  0 < is_wsize (w_s w) <= 32768 /\ arr_len (is_window (w_s w)) = 32768 /\ WB (is_window (w_s w))
  /\ arr_len (ic_input (w_c w)) = ir_next (w_r w) + ir_have (w_r w)
  /\ (is_last (w_s w) = 0 \/ is_last (w_s w) = 1)
  /\ (is_mode (w_s w) <> BAD -> ic_msg (w_c w) = MSG_NULL)
  /\ 0 <= is_sane (w_s w) < 2 ^ 31.

Lemma AF_XS : forall s c r w', AF s c r w' -> XS (mkW s c r) w'.
Proof.
  intros s c r w' (A1 & A2 & A3 & A4 & A5 & A6). unfold XS. cbn [w_s w_c w_r].
  split; [exact A2|]. split; [exact A5 | exact A6].
Qed.

Lemma XR_step : forall w w', XR w -> RK (ir_next (w_r w) + ir_have (w_r w)) w w' -> XS w w' ->
  is_mode (w_s w) <> BAD -> XR w'.
Proof.
  intros w w' (X1 & X2 & X3 & X4 & X5 & X6 & X7) (K1 & (R1 & R2 & R3 & R4 & R5) & K3 & K4 & K5 & K6 & K7 & K8)
    (S1 & S2 & S3) NB.
  unfold XR. rewrite K6, S1, K1, K5.
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [lia|].
  split; [destruct S2 as [E|E]; [rewrite E; exact X5 | lia]|].
  split; [intros NB'; destruct S3 as [E|E]; [rewrite E; exact (X6 NB) | contradiction] | exact X7].
Qed.

(** the register facts the [*_reg] lemmas ask, from [IW] *)
Lemma IW_reg : forall s c r, IW (mkW s c r) -> RB (ir_next r + ir_have r) r /\ INP (ir_next r + ir_have r) c.
Proof. intros s c r H. destruct (IW_parts s c r H) as (HR & HI & _). split; assumption. Qed.

Ltac q_mode := unfold TYPE, STORED, TABLE, LEN, DONE, BAD; lia.

Lemma type_q : forall w, IW w -> XR w -> is_mode (w_s w) = TYPE ->
  hpost (fun (_ : unit) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w') (back_type_am w).
Proof.
  intros w H X HM. pose proof (hpost_and _ _ _ (type_fuel w H HM) (type_x w H HM)) as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _) & (B1 & B2)).
  split; [exact A1|]. split; [exact A2|]. apply (XR_step w w' X B1 B2). rewrite HM. q_mode.
Qed.

Lemma stored_q : forall w, IW w -> XR w -> is_mode (w_s w) = STORED ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w'
         /\ (ok = true -> is_mode (w_s w') = STORED /\ 0 <= is_length (w_s w') <= 65535)
         /\ (ok = false -> is_mode (w_s w') = BAD)) (back_stored_am w).
Proof.
  intros w H X HM. pose proof (hpost_and _ _ _ (stored_fuel w H HM) (stored_x w H HM)) as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _ & A4 & A5) & (B1 & B2)).
  split; [exact A1|]. split; [exact A2|]. split; [| split; [exact A4 | exact A5]].
  apply (XR_step w w' X B1 B2). rewrite HM. q_mode.
Qed.

Lemma go_bad_q : forall m w, IW w -> XR w -> is_mode (w_s w) <> BAD ->
  hpost (fun (_ : unit) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w') (go_bad m w).
Proof.
  intros m w H X HM. pose proof (hpost_and _ _ _ (go_bad_fuel m w H) (go_bad_x m w H)) as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _) & (B1 & B2)).
  split; [exact A1|]. split; [lia|]. exact (XR_step w w' X B1 B2 HM).
Qed.

Lemma lsym_q : forall w, IW w -> XR w -> is_mode (w_s w) = LEN ->
  hpost (fun (_ : Z) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w'
         /\ is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 16) (back_lsym_am w).
Proof.
  intros w H X HM. pose proof (hpost_and _ _ _ (lsym_fuel w H HM) (lsym_x w H HM)) as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _ & A4 & A5) & (B1 & B2)).
  split; [exact A1|]. split; [exact A2|]. split; [| split; [exact A4 | exact A5]].
  apply (XR_step w w' X B1 B2). rewrite HM. q_mode.
Qed.

Lemma dist_q : forall op w, IW w -> XR w -> is_mode (w_s w) = LEN -> 0 <= is_length (w_s w) < 2 ^ 16 ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w'
         /\ (ok = true -> is_mode (w_s w') = LEN /\ 0 <= is_length (w_s w') < 2 ^ 31)) (back_dist_am op w).
Proof.
  intros op w H X HM HL. pose proof (hpost_and _ _ _ (dist_fuel op w H HM HL) (dist_x op w H HM)) as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _ & A4) & (B1 & B2)).
  split; [exact A1|]. split; [exact A2|]. split; [| exact A4].
  apply (XR_step w w' X B1 B2). rewrite HM. q_mode.
Qed.

Lemma table_q : forall w, IW w -> XR w -> is_mode (w_s w) = TABLE ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w'
         /\ (ok = true -> bk_clinv (w_s w') /\ is_mode (w_s w') = TABLE /\ is_have (w_s w') = 0)) (back_table_am w).
Proof.
  intros [s c r] H X HM. destruct (IW_parts s c r H) as (HR & HI & _ & _ & HB).
  assert (B8 : ir_bits r < 8) by (apply HB; cbn [w_s] in HM; rewrite HM; q_mode).
  assert (AF1 : hpost (fun (_ : bool) w' => AF s c r w') (back_table_am (mkW s c r))).
  { pose proof (table_af s c r) as A. destruct (back_table_am (mkW s c r)); cbn [hpost aall] in *; tauto. }
  pose proof (hpost_and _ _ _ (table_fuel _ H HM) (hpost_and _ _ _ (table_reg _ s c r HR HI B8) AF1)) as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _ & A4) & ((K & _) & F)).
  split; [exact A1|]. split; [exact A2|]. split; [| exact A4].
  apply (XR_step (mkW s c r) w' X K (AF_XS s c r w' F)). cbn [w_s] in HM |- *. rewrite HM. q_mode.
Qed.

Lemma codelens_q : forall w, IW w -> XR w -> is_mode (w_s w) = TABLE -> bk_clinv (w_s w) ->
  is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w' /\ bk_clinv (w_s w')
          /\ (is_mode (w_s w') = TABLE \/ is_mode (w_s w') = BAD)
          /\ (ok = true -> is_mode (w_s w') = TABLE /\ is_have (w_s w) + 1 <= is_have (w_s w'))
          /\ (ok = false -> is_mode (w_s w') = BAD)) (codelens_body w).
Proof.
  intros [s c r] H X HM CL HLT. destruct (IW_parts s c r H) as (HR & HI & _ & _ & HB).
  cbn [w_s] in HM, CL, HLT.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; q_mode).
  assert (AF1 : hpost (fun (_ : bool) w' => AF s c r w') (codelens_body (mkW s c r))).
  { pose proof (codelens_af s c r) as A. destruct (codelens_body (mkW s c r)); cbn [hpost aall] in *; tauto. }
  pose proof (hpost_and _ _ _ (codelens_fuel _ H HM CL HLT) (hpost_and _ _ _ (codelens_reg _ s c r HR HI B8 CL) AF1))
    as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _ & A4 & A5 & A6 & A7) & ((K & _) & F)).
  split; [exact A1|]. split; [exact A2|]. split; [| split; [exact A4 | split; [exact A5 | split; [exact A6 | exact A7]]]].
  apply (XR_step (mkW s c r) w' X K (AF_XS s c r w' F)). cbn [w_s]. rewrite HM. q_mode.
Qed.

Lemma tables_q : forall w, IW w -> XR w -> bk_clinv (w_s w) -> (is_mode (w_s w) = TABLE \/ is_mode (w_s w) = BAD) ->
  (is_mode (w_s w) = TABLE -> is_nlen (w_s w) + is_ndist (w_s w) <= is_have (w_s w)) ->
  hpost (fun (_ : unit) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ XR w') (back_tables_am w).
Proof.
  intros [s c r] H X CL HM HV. destruct (IW_parts s c r H) as (HR & HI & _ & _ & HB).
  cbn [w_s] in CL, HM, HV.
  destruct HM as [HM | HM].
  2:{ unfold back_tables_am. rewrite abind_gs. cbv beta. rewrite HM. cbn [Z.eqb Pos.eqb BAD aret hpost w_r].
      split; [exact H|]. split; [lia | exact X]. }
  assert (AF1 : hpost (fun (_ : unit) w' => AF s c r w') (back_tables_am (mkW s c r))).
  { pose proof (tables_af s c r) as A. destruct (back_tables_am (mkW s c r)); cbn [hpost aall] in *; tauto. }
  pose proof (hpost_and _ _ _ (tables_fuel _ H CL (or_introl HM) HV) (hpost_and _ _ _ (tables_reg _ s c r HR) AF1))
    as G.
  eapply hpost_mono; [exact G|]. intros x w' ((A1 & A2 & _) & ((K & _) & F)).
  split; [exact A1|]. split; [exact A2|].
  apply (XR_step (mkW s c r) w' X K (AF_XS s c r w' F)). cbn [w_s]. rewrite HM. q_mode.
Qed.
