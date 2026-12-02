(** * spec/zmodel/InfBackFuelRun — the input helpers' register accounting, on inflateBack's registers (g-residue,
              ;        's BK_FUEL)

    InflateInvRun's [PULLBYTE_run] / [NEEDBITS_run] / [DECODE_k_run] and [RINV_drop], word for word, over [RB NI]:
    only the input side of the registers ([next + have = NI], the hold / bits bounds).  InflateInvRun's [RINV] also
    pins [ir_in] / [ir_out] to inflate's call, which inflateBack's registers do not carry. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvRun.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section R.
  Variable NI : Z.

  Definition RB (r : iregs) : Prop :=
    0 <= ir_next r /\ 0 <= ir_have r < 2 ^ 31 /\ ir_next r + ir_have r = NI /\ 0 <= ir_bits r < 64
    /\ 0 <= ir_hold r < 2 ^ ir_bits r.

  Lemma PULLBYTE_runb : forall s c r, RB r -> ir_bits r + 8 < 64 ->
    (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match PULLBYTE (mkW s c r) with
    | ARun _ w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r'
                   /\ ir_bits r' = ir_bits r + 8 /\ ir_have r' = ir_have r - 1 /\ ir_next r' = ir_next r + 1 /\ 0 < ir_have r
                   /\ ir_hold r' = ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r
    | ALeave w' => w' = mkW s c r /\ ir_have r = 0
    | ARet _ _ => False
    end.
  Proof.
    intros s c r HR Hb8 Hinp. unfold PULLBYTE. cbn [w_r w_c].
    destruct (Z.eqb_spec (ir_have r) 0) as [E|NE]; [split; [reflexivity | exact E]|].
    destruct HR as (R1 & R2 & R3 & R10 & R11).
    pose proof (Hinp (ir_next r) ltac:(lia)) as Hb.
    destruct (pull_acc (ir_hold r) (ir_bits r) (arr_get (ic_input c) (ir_next r)) ltac:(lia) ltac:(lia) R11 Hb) as [EW RG].
    eexists. split; [reflexivity|]. cbn.
    rewrite EW. rewrite (wrap32_id (ir_have r - 1)) by lia. rewrite (wrap32_id (ir_bits r + 8)) by lia.
    split.
    { unfold RB. cbn. repeat split; try lia. }
    split; [repeat split; reflexivity|]. split; [unfold tcons; cbn; lia|]. repeat split; try reflexivity. lia.
  Qed.

  Lemma NEEDBITS_k_runb : forall k n s c r, RB r -> 0 <= n <= 56 -> n <= ir_bits r + 8 * Z.of_nat k ->
    (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match NEEDBITS_k k n (mkW s c r) with
    | ARun _ w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r' /\ n <= ir_bits r'
                   /\ (ir_bits r' = ir_bits r \/ ir_bits r' < n + 8) /\ ir_have r' <= ir_have r
                   /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ALeave w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r' /\ ir_have r' = 0
                   /\ ir_bits r' < n /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros n s c r HR Hn Hk Hinp.
    - pose proof HR as HR'. destruct HR' as (_&_&_&R10&R11).
      cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|]. split; [apply tcons_refl|].
      cbn in Hk. split; [lia|]. split; [left; reflexivity |].
      split; [lia|]. split; [apply hpre_same; exact R11 | lia].
    - pose proof HR as HR'. destruct HR' as (_&_&_&R10&R11).
      cbn [NEEDBITS_k abind gr w_r]. destruct (Z.ltb_spec (ir_bits r) n) as [LT|GE].
      + pose proof (PULLBYTE_runb s c r HR ltac:(lia) Hinp) as P. unfold abind.
        destruct (PULLBYTE (mkW s c r)) as [u w1|w1|rc w1]; [| | destruct P].
        * destruct P as (r1 & -> & HR1 & S1 & T1 & B1 & H1 & N1 & Hpos & Hh1).
          pose proof (IH n s c r1 HR1 Hn ltac:(rewrite B1; lia) Hinp) as Q.
          destruct (NEEDBITS_k k n (mkW s c r1)) as [u2 w2|w2|rc2 w2]; [| | destruct Q].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & B2 & C2 & Hh2 & M2 & L2). exists r2. split; [reflexivity|].
             split; [exact HR2|]. split; [exact (same5_trans _ _ _ S1 S2)|]. split; [exact (tcons_trans _ _ _ T1 T2)|].
             split; [exact B2|]. split; [right; destruct C2 as [C2 | C2]; lia|].
             split; [lia|]. split; [| lia].
             apply (hpre_down (ir_hold r2) (ir_hold r1) (ir_hold r) (ir_bits r) (ir_bits r1) ltac:(lia) M2).
             unfold hpre, htrunc. rewrite Hh1. apply pull_prefix; [lia | exact R11].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & Hz & LT2 & M2 & L2). exists r2. split; [reflexivity|].
             split; [exact HR2|]. split; [exact (same5_trans _ _ _ S1 S2) |]. split; [exact (tcons_trans _ _ _ T1 T2)|].
             split; [exact Hz|]. split; [exact LT2|]. split; [| lia].
             apply (hpre_down (ir_hold r2) (ir_hold r1) (ir_hold r) (ir_bits r) (ir_bits r1) ltac:(lia) M2).
             unfold hpre, htrunc. rewrite Hh1. apply pull_prefix; [lia | exact R11].
        * destruct P as [-> Hz]. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl |].
          split; [apply tcons_refl|]. split; [exact Hz|].
          split; [exact LT|]. split; [apply hpre_same; exact R11 | lia].
      + cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|].
        split; [apply tcons_refl|]. split; [lia|]. split; [left; reflexivity |].
        split; [lia|]. split; [apply hpre_same; exact R11 | lia].
  Qed.

  Lemma NEEDBITS_runb : forall n s c r, RB r -> 0 <= n <= 56 ->
    (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match NEEDBITS n (mkW s c r) with
    | ARun _ w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r' /\ n <= ir_bits r'
                   /\ (ir_bits r' = ir_bits r \/ ir_bits r' < n + 8) /\ ir_have r' <= ir_have r
                   /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ALeave w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r' /\ ir_have r' = 0
                   /\ ir_bits r' < n /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
    | ARet _ _ => False
    end.
  Proof.
    intros n s c r HR Hn Hinp. unfold NEEDBITS. apply NEEDBITS_k_runb; try assumption.
    destruct HR as (_ & _ & _ & R10 & _). cbn. lia.
  Qed.

  Lemma DECODE_k_runb : forall k p index need NB s c r, RB r -> 0 <= NB <= 56 -> NB <= ir_bits r + 8 * Z.of_nat k ->
    (forall h, 0 <= h -> need (code_at s p (index h)) <= NB) ->
    (forall i, 0 <= i < NI -> 0 <= arr_get (ic_input c) i < 256) ->
    match DECODE_k k p index need (mkW s c r) with
    | ARun here w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r'
                      /\ here = code_at s p (index (ir_hold r')) /\ need here <= ir_bits r' /\ ir_have r' <= ir_have r
                      /\ hpre (ir_hold r') (ir_bits r) (ir_hold r) /\ ir_bits r <= ir_bits r'
                      /\ (ir_bits r' = ir_bits r
                          \/ (ir_bits r + 8 <= ir_bits r'
                              /\ ir_bits r' - 8 < need (code_at s p (index (htrunc (ir_hold r') (ir_bits r' - 8))))))
    | ALeave w' => exists r', w' = mkW s c r' /\ RB r' /\ same5 r r' /\ tcons r r' /\ ir_have r' = 0
                   /\ ir_bits r' < need (code_at s p (index (ir_hold r'))) /\ hpre (ir_hold r') (ir_bits r) (ir_hold r)
                   /\ ir_bits r <= ir_bits r'
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros p index need NB s c r HR HNB Hk Hneed Hinp.
    - pose proof HR as HR'. destruct HR' as (_&_&_&R10&R11).
      cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|]. split; [apply tcons_refl|].
      split; [reflexivity|].
      cbn in Hk. pose proof (Hneed (ir_hold r) ltac:(lia)). split; [lia|]. split; [lia|].
      split; [apply hpre_same; exact R11|]. split; [lia|]. left; reflexivity.
    - pose proof HR as HR'. destruct HR' as (_&_&_&R10&R11).
      cbn [DECODE_k abind HOLD gr gs w_r w_s].
      destruct (Z.leb_spec (need (code_at s p (index (ir_hold r)))) (ir_bits r)) as [LE|GT].
      + cbn. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl|].
        split; [apply tcons_refl|]. split; [reflexivity|]. split; [exact LE |].
        split; [lia|]. split; [apply hpre_same; exact R11|]. split; [lia|]. left; reflexivity.
      + pose proof (Hneed (ir_hold r) ltac:(lia)) as NH.
        pose proof (PULLBYTE_runb s c r HR ltac:(lia) Hinp) as P. unfold abind.
        destruct (PULLBYTE (mkW s c r)) as [u w1|w1|rc w1]; [| | destruct P].
        * destruct P as (r1 & -> & HR1 & S1 & T1 & B1 & H1 & N1 & Hpos & Hh1).
          assert (PF : forall h2, hpre h2 (ir_bits r1) (ir_hold r1) -> hpre h2 (ir_bits r) (ir_hold r)).
          { intros h2 M2. apply (hpre_down h2 (ir_hold r1) (ir_hold r) (ir_bits r) (ir_bits r1) ltac:(lia) M2).
            unfold hpre, htrunc. rewrite Hh1. apply pull_prefix; [lia | exact R11]. }
          pose proof (IH p index need NB s c r1 HR1 HNB ltac:(rewrite B1; lia) Hneed Hinp) as Q.
          destruct (DECODE_k k p index need (mkW s c r1)) as [h2 w2|w2|rc2 w2]; [| | destruct Q].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & E2 & B2 & Hh2 & M2 & L2 & D2). exists r2. split; [reflexivity|].
             split; [exact HR2|]. split; [exact (same5_trans _ _ _ S1 S2)|]. split; [exact (tcons_trans _ _ _ T1 T2)|].
             split; [exact E2|]. split; [exact B2 |]. split; [lia|].
             split; [exact (PF _ M2)|]. split; [lia|].
             right. destruct D2 as [D2 | [D2a D2b]].
             ++ assert (EB : ir_bits r2 - 8 = ir_bits r) by lia. split; [lia|]. rewrite EB.
                pose proof (PF _ M2) as PM. unfold hpre in PM. rewrite PM. exact GT.
             ++ split; [lia | exact D2b].
          -- destruct Q as (r2 & -> & HR2 & S2 & T2 & Hz & LT2 & M2 & L2). exists r2. split; [reflexivity|].
             split; [exact HR2|]. split; [exact (same5_trans _ _ _ S1 S2) |]. split; [exact (tcons_trans _ _ _ T1 T2)|].
             split; [exact Hz|]. split; [exact LT2|]. split; [exact (PF _ M2) | lia].
        * destruct P as [-> Hz]. exists r. split; [reflexivity|]. split; [exact HR|]. split; [apply same5_refl |].
          split; [apply tcons_refl|]. split; [exact Hz|].
          split; [lia|]. split; [apply hpre_same; exact R11 | lia].
  Qed.

  Lemma RB_drop : forall r n, RB r -> 0 <= n <= ir_bits r ->
    wrap32 (ir_bits r - n) = ir_bits r - n
    /\ RB (irset_bits (irset_hold r (Z.shiftr (ir_hold r) n)) (ir_bits r - n)).
  Proof.
    intros r n HR Hn. destruct HR as (R1 & R2 & R3 & R10 & R11).
    destruct (drop_acc (ir_hold r) (ir_bits r) n Hn ltac:(lia) R11) as [EW RG].
    split; [exact EW|]. destruct r; cbn in *. unfold RB; cbn. repeat split; lia.
  Qed.
End R.
