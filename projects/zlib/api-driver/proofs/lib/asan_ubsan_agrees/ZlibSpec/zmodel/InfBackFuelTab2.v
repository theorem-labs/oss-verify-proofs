(** * spec/zmodel/InfBackFuelTab2 — TABLE's helpers on [IW] (g-residue,           ;        's BK_FUEL)

    The register side (InfBackFuelTab / InfBackFuelCl) and the tables' side (InfBackTabs, [table_bad],
    [tables_bad]) of each TABLE helper put together into [IW] after, [muw] not raised (lowered by the header):
    [table_fuel], [codelens_fuel] (with [have]'s progress when it answers [true]) and [tables_fuel]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvKit
  InflateInvRun InfBack InfBackArrs3 InfBackArrs5 InfBackClinv InfBackTabs
  InfBackFuelRun InfBackFuelBM InfBackFuelHelp InfBackFuelDec InfBackFuelLen InfBackFuelTab InfBackFuelCl.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma IWS_tb : forall s, AL3 s -> ARRB (is_lens s) (is_work s) (is_codes s) ->
  (is_mode s = TABLE \/ is_mode s = BAD) -> IWS s.
Proof.
  intros s (A1 & A2 & A3) AR Hm.
  assert (NL : is_mode s <> LEN) by (destruct Hm as [E|E]; rewrite E; mode_tac).
  unfold IWS. split; [destruct Hm as [E|E]; [right; right; left | right; right; right; right; right]; exact E|].
  split; [intros E; contradiction|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [exact AR | intros E; contradiction].
Qed.

Lemma AL3_clinv : forall s, bk_clinv s -> AL3 s /\ ARRB (is_lens s) (is_work s) (is_codes s).
Proof. intros s (_ & _ & _ & _ & _ & _ & _ & A1 & A2 & A3 & AR). split; [split; [exact A1 | split; assumption] | exact AR]. Qed.

Lemma modet_le1 : forall m, modet m <= 1.
Proof. intros m. unfold modet. destruct (_ || _); lia. Qed.

Lemma table_fuel : forall w, IW w -> is_mode (w_s w) = TABLE ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' < muw w
          /\ (ok = true -> bk_clinv (w_s w') /\ is_mode (w_s w') = TABLE /\ is_have (w_s w') = 0)) (back_table_am w).
Proof.
  intros [s c r] H HM. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB).
  pose proof HS as (_ & _ & A1 & A2 & A3 & AR & _). cbn [w_s w_r] in HM |- *.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac).
  pose proof (table_reg _ s c r HR HI B8) as G1.
  assert (G2 : hpost badpost (back_table_am (mkW s c r))) by exact (table_bad (mkW s c r) (conj A1 (conj A2 A3)) AR).
  assert (G3 : hpost (fun ok w' => ok = true -> bk_clinv (w_s w') /\ is_have (w_s w') = 0) (back_table_am (mkW s c r))).
  { destruct (back_table_am (mkW s c r)) as [ok w'|w'|rc w'] eqn:E; cbn [hpost]; [|exact I|exact I].
    intros ->. exact (back_table_clinv (mkW s c r) w' A1 A2 A3 AR E). }
  pose proof (hpost_and _ _ _ G1 (hpost_and _ _ _ G2 G3)) as G. clear G1 G2 G3.
  eapply hpost_mono; [exact G|]. intros ok w' (K1 & K2 & K3).
  destruct K1 as (RK1 & T1 & B1 & M1 & M2). pose proof RK1 as (_ & (Q1 & Q2 & Q3 & Q4 & Q5) & _).
  rewrite HM in M1, M2. rewrite muw_mk, HM, modet_TABLE.
  assert (MU' : muw w' <= 2 * (8 * ir_have (w_r w') + ir_bits (w_r w')) + 1)
    by (unfold muw; pose proof (modet_le1 (is_mode (w_s w'))); lia).
  destruct ok.
  - destruct (K3 eq_refl) as (CL & H0). destruct (AL3_clinv _ CL) as (AL & ARR).
    split; [apply (IW_RK s c r w' H RK1); [apply IWS_tb; [exact AL | exact ARR | left; exact (M2 eq_refl)] | intros _; exact B1]|].
    split; [lia|]. split; [lia|]. intros _. split; [exact CL|]. split; [exact (M2 eq_refl) | exact H0].
  - destruct (K2 eq_refl) as (AL & ARR & MB).
    split; [apply (IW_RK s c r w' H RK1); [apply IWS_tb; [exact AL | exact ARR | right; exact MB] | intros _; exact B1]|].
    split; [lia|]. split; [lia|]. intros X; discriminate X.
Qed.

Lemma codelens_fuel : forall w, IW w -> is_mode (w_s w) = TABLE -> bk_clinv (w_s w) ->
  is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
  hpost (fun (ok : bool) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' <= muw w /\ bk_clinv (w_s w')
          /\ (is_mode (w_s w') = TABLE \/ is_mode (w_s w') = BAD)
          /\ (ok = true -> is_mode (w_s w') = TABLE /\ is_have (w_s w) + 1 <= is_have (w_s w'))
          /\ (ok = false -> is_mode (w_s w') = BAD)) (codelens_body w).
Proof.
  intros [s c r] H HM CL HLT. destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB). cbn [w_s w_r] in HM, CL, HLT |- *.
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac).
  pose proof (codelens_reg _ s c r HR HI B8 CL) as G1.
  assert (G2 : hpost (fun _ w' => bk_clinv (w_s w')) (codelens_body (mkW s c r))).
  { destruct (codelens_body (mkW s c r)) as [ok w'|w'|rc w'] eqn:E; cbn [hpost]; [|exact I|exact I].
    exact (codelens_body_clinv (mkW s c r) w' ok CL HLT E). }
  assert (G3 : hpost (fun ok w' => ok = true -> is_have s + 1 <= is_have (w_s w')) (codelens_body (mkW s c r)))
    by exact (codelens_prog s c r CL HLT).
  pose proof (hpost_and _ _ _ G1 (hpost_and _ _ _ G2 G3)) as G. clear G1 G2 G3.
  eapply hpost_mono; [exact G|]. intros ok w' (K1 & K2 & K3).
  destruct K1 as (RK1 & T1 & B1 & M1 & M2 & M3). rewrite HM in M1, M2. pose proof RK1 as (_ & (Q1 & Q2 & Q3 & Q4 & Q5) & _).
  destruct (AL3_clinv _ K2) as (AL & ARR).
  rewrite muw_mk, HM, modet_TABLE.
  assert (MU' : muw w' <= 2 * (8 * ir_have (w_r w') + ir_bits (w_r w')) + 1)
    by (unfold muw; pose proof (modet_le1 (is_mode (w_s w'))); lia).
  split; [apply (IW_RK s c r w' H RK1); [apply IWS_tb; [exact AL | exact ARR | exact M1] | exact B1]|].
  split; [lia|]. split; [lia|]. split; [exact K2|]. split; [exact M1|].
  split; [intros E; split; [exact (M2 E) | exact (K3 E)] | exact M3].
Qed.

Lemma tables_fuel : forall w, IW w -> bk_clinv (w_s w) -> (is_mode (w_s w) = TABLE \/ is_mode (w_s w) = BAD) ->
  (is_mode (w_s w) = TABLE -> is_nlen (w_s w) + is_ndist (w_s w) <= is_have (w_s w)) ->
  hpost (fun (_ : unit) w' => IW w' /\ ir_have (w_r w') <= ir_have (w_r w) /\ muw w' <= muw w) (back_tables_am w).
Proof.
  intros [s c r] H CL HM HV. cbn [w_s w_r] in CL, HM, HV |- *.
  destruct HM as [HM | HM].
  2:{ unfold back_tables_am. rewrite abind_gs. cbv beta. rewrite HM. cbn [Z.eqb Pos.eqb BAD aret hpost w_r].
      split; [exact H|]. split; lia. }
  destruct (IW_parts s c r H) as (HR & HI & HS & HW & HB).
  assert (B8 : ir_bits r < 8) by (apply HB; rewrite HM; mode_tac).
  pose proof (tables_reg _ s c r HR) as G1.
  assert (G2 : hpost (fun _ w' => is_mode (w_s w') <> LEN ->
                 AL3 (w_s w') /\ ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w'))) (back_tables_am (mkW s c r)))
    by exact (tables_bad s c r CL).
  assert (G3 : hpost (fun _ w' => is_mode (w_s w') = LEN ->
                 tables_ok (w_s w') = true /\ tables_rep (w_s w')
                 /\ arr_len (is_lens (w_s w')) = 320 /\ arr_len (is_work (w_s w')) = 288
                 /\ arr_len (is_codes (w_s w')) = 1444 /\ ARRB (is_lens (w_s w')) (is_work (w_s w')) (is_codes (w_s w')))
                 (back_tables_am (mkW s c r))).
  { destruct (back_tables_am (mkW s c r)) as [[] w'|w'|rc w'] eqn:E; cbn [hpost]; [|exact I|exact I].
    intros ML. exact (back_tables_ok (mkW s c r) w' CL (HV HM) E ML). }
  pose proof (hpost_and _ _ _ G1 (hpost_and _ _ _ G2 G3)) as G. clear G1 G2 G3.
  eapply hpost_mono; [exact G|]. intros [] w' (K1 & K2 & K3).
  destruct K1 as (RK1 & V1 & B1 & M1).
  rewrite muw_mk, HM, modet_TABLE.
  assert (MU' : muw w' <= 2 * (8 * ir_have (w_r w') + ir_bits (w_r w')) + 1)
    by (unfold muw; pose proof (modet_le1 (is_mode (w_s w'))); lia).
  split; [| split; lia].
  apply (IW_RK s c r w' H RK1); [| intros _; lia].
  destruct (Z.eq_dec (is_mode (w_s w')) LEN) as [EL | NL].
  - destruct (K3 EL) as (T1 & T2 & L1 & L2 & L3 & AR). unfold IWS.
    split; [right; right; right; left; exact EL|]. split; [intros _; exact T1|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact AR | intros _; exact T2].
  - destruct (K2 NL) as (AL & ARR). apply IWS_tb; [exact AL | exact ARR |].
    rewrite HM in M1. destruct M1 as [E|[E|E]]; [right; exact E | contradiction | left; exact E].
Qed.
