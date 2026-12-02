(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestart3 — layer 3: DIST and LENEXT restart (pc-inflate,           ; Z1's S2)

    DIST decodes a root entry, then, for a link, a sub-table entry. A leave in the second decode restarts the arm:
    the root decode then hits at once (the hold only gained higher bits, and a link's code length is the root
    width), and the second decode restarts as in [decode_restart]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvDec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma land15_range : forall x, 0 <= Z.land x 15 <= 15.
Proof.
  intros x. assert (E : Z.land x 15 = x mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound x 16 ltac:(lia)). lia.
Qed.

Lemma pull_hold_mod : forall h b bits k, 0 <= k <= bits -> k <= 64 ->
  wrap64 (h + wrap64 (Z.shiftl b bits)) mod 2 ^ k = h mod 2 ^ k.
Proof.
  intros h b bits k Hk Hk64. rewrite !wrap64_mod.
  rewrite (mod_pow2_le _ k 64) by lia. rewrite Zplus_mod. rewrite (mod_pow2_le _ k 64) by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  replace (b * 2 ^ bits) with ((b * 2 ^ (bits - k)) * 2 ^ k)
    by (rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia; f_equal; f_equal; lia).
  rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). rewrite Z.add_0_r. apply Z.mod_mod. apply Z.pow_nonzero; lia.
Qed.

Lemma pull_regs_hold : forall w w1, PULLBYTE w = ARun tt w1 ->
  ir_hold (w_r w1) = wrap64 (ir_hold (w_r w) + wrap64 (Z.shiftl (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (ir_bits (w_r w)))).
Proof.
  intros w w1 E. unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|]. injection E as <-.
  reflexivity.
Qed.

(** A decode that ran: its answer, its exit test, and what it kept. *)
Lemma dk_run : forall k p index need N w e w1, DECODE_k k p index need w = ARun e w1 ->
  (forall h, need (code_at (w_s w) p (index h)) <= N) -> 0 <= ir_bits (w_r w) -> N <= 32 ->
  N <= ir_bits (w_r w) + 8 * Z.of_nat k -> 0 <= ir_hold (w_r w) ->
  e = code_at (w_s w1) p (index (ir_hold (w_r w1))) /\ need e <= ir_bits (w_r w1)
  /\ w_s w1 = w_s w /\ w_c w1 = w_c w /\ ir_bits (w_r w) <= ir_bits (w_r w1) /\ 0 <= ir_hold (w_r w1)
  /\ ir_hold (w_r w1) mod 2 ^ ir_bits (w_r w) = ir_hold (w_r w) mod 2 ^ ir_bits (w_r w).
Proof.
  induction k as [|k IH]; intros p index need N w e w1 E HN Hb HN32 Hk Hh.
  - rewrite dk_zero in E. injection E as <- <-. cbn [Z.of_nat] in Hk. pose proof (HN (ir_hold (w_r w))).
    repeat split; try reflexivity; lia.
  - rewrite dk_unfold in E. destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w)))
      as [Le|Gt].
    + injection E as <- <-. repeat split; try reflexivity; lia.
    + pose proof (HN (ir_hold (w_r w))) as H1.
      destruct (PULLBYTE w) as [[] w2 | w2 | rc w2] eqn:P; try discriminate E.
      destruct (pull_bits w w2 P) as (S2 & C2 & B2 & _). rewrite ?wrap32_id in B2 by lia.
      pose proof (pull_regs_hold w w2 P) as H2.
      destruct (IH p index need N w2 e w1 E ltac:(rewrite S2; exact HN) ltac:(lia) HN32
                  ltac:(rewrite Nat2Z.inj_succ in Hk; lia) ltac:(rewrite H2; apply wrap64_range))
        as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
      split; [exact A1|]. split; [exact A2|]. split; [rewrite A3; exact S2|]. split; [rewrite A4; exact C2|].
      split; [lia|]. split; [exact A6|].
      rewrite B2 in A7. rewrite <- (mod_pow2_le (ir_hold (w_r w1)) (ir_bits (w_r w)) (ir_bits (w_r w) + 8)) by lia.
      rewrite A7, (mod_pow2_le _ _ (ir_bits (w_r w) + 8)) by lia. rewrite H2. apply pull_hold_mod; lia.
Qed.

Lemma dk_leave_hold : forall k p index need N w w', DECODE_k k p index need w = ALeave w' ->
  (forall h, need (code_at (w_s w) p (index h)) <= N) -> 0 <= ir_bits (w_r w) -> N <= 32 -> 0 <= ir_hold (w_r w) ->
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_bits (w_r w) <= ir_bits (w_r w') /\ 0 <= ir_hold (w_r w')
  /\ ir_hold (w_r w') mod 2 ^ ir_bits (w_r w) = ir_hold (w_r w) mod 2 ^ ir_bits (w_r w).
Proof.
  induction k as [|k IH]; intros p index need N w w' E HN Hb HN32 Hh.
  - rewrite dk_zero in E. discriminate E.
  - rewrite dk_unfold in E. destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w)))
      as [Le|Gt]; [discriminate E|].
    pose proof (HN (ir_hold (w_r w))) as H1.
    destruct (PULLBYTE w) as [[] w2 | w2 | rc w2] eqn:P; [| | discriminate E].
    + destruct (pull_bits w w2 P) as (S2 & C2 & B2 & _). rewrite ?wrap32_id in B2 by lia.
      pose proof (pull_regs_hold w w2 P) as H2.
      destruct (IH p index need N w2 w' E ltac:(rewrite S2; exact HN) ltac:(lia) HN32
                  ltac:(rewrite H2; apply wrap64_range)) as (A3 & A4 & A5 & A6 & A7).
      split; [rewrite A3; exact S2|]. split; [rewrite A4; exact C2|]. split; [lia|]. split; [exact A6|].
      rewrite B2 in A7. rewrite <- (mod_pow2_le (ir_hold (w_r w')) (ir_bits (w_r w)) (ir_bits (w_r w) + 8)) by lia.
      rewrite A7, (mod_pow2_le _ _ (ir_bits (w_r w) + 8)) by lia. rewrite H2. apply pull_hold_mod; lia.
    + injection E as <-. unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [| discriminate P].
      injection P as <-. repeat split; try reflexivity; lia.
Qed.

Lemma dk_hit : forall k p index need w, need (code_at (w_s w) p (index (ir_hold (w_r w)))) <= ir_bits (w_r w) ->
  DECODE_k (S k) p index need w = ARun (code_at (w_s w) p (index (ir_hold (w_r w)))) w.
Proof.
  intros k p index need w H. rewrite dk_unfold.
  destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w))); [reflexivity | lia].
Qed.

Lemma BITSv_cong : forall h h' b n, 0 <= h -> 0 <= h' -> 0 <= n <= b -> n <= 32 -> h' mod 2 ^ b = h mod 2 ^ b ->
  BITSv h' n = BITSv h n.
Proof.
  intros h h' b n Hh Hh' Hn Hn32 E. rewrite !BITSv_idx by lia.
  rewrite <- (mod_pow2_le h' n b), <- (mod_pow2_le h n b) by lia. rewrite E. reflexivity.
Qed.

Lemma BITSv_w32 : forall h n, BITSv h n = BITSv (wrap32 h) n.
Proof. intros h n. unfold BITSv. rewrite ?(wrap32_id (wrap32 h)) by apply wrap32_range. reflexivity. Qed.

Lemma wrap32_nonneg : forall h, 0 <= wrap32 h. Proof. intros h. apply wrap32_range. Qed.

(** ** DIST *)

Definition PD (w : iw) : Prop :=
  BitsOK w /\ 0 <= ir_hold (w_r w)
  /\ exists ext, tab_ok DISTS (fun i => cat (is_codes (w_s w)) (is_distcode (w_s w)) i) (is_distbits (w_s w)) ext = true.

Lemma dist_need1 : forall s ext, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true ->
  forall h, code_bits (code_at s (is_distcode s) (BITSv h (is_distbits s))) <= 15.
Proof.
  intros s ext T h. rewrite code_at_cat. destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  destruct (tab_root_entry DISTS _ _ ext (BITSv h (is_distbits s)) T (BITSv_root h (is_distbits s) ltac:(lia))) as (B & _). lia.
Qed.

Lemma dist_link_facts : forall s ext h, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true ->
  Z.land (code_op (code_at s (is_distcode s) (BITSv h (is_distbits s)))) 240 = 0 ->
  let last := code_at s (is_distcode s) (BITSv h (is_distbits s)) in
  code_bits last = is_distbits s /\ 1 <= is_distbits s <= 15 /\ 0 <= code_op last /\
  forall h', wrap32 (code_bits last + code_bits (code_at s (is_distcode s)
               (code_val last + Z.shiftr (BITSv h' (code_bits last + code_op last)) (code_bits last)))) <= 30.
Proof.
  intros s ext h T L last. unfold last in *. rewrite !code_at_cat in *.
  destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  destruct (tab_root_entry DISTS _ _ ext (BITSv h (is_distbits s)) T (BITSv_root h (is_distbits s) ltac:(lia)))
    as (B & Hr & Hext & [(NL & TM) | (O1 & BB & V & X & SUB)]).
  - exfalso. destruct (term_ok_DISTS _ _ TM) as (_ & [(O & _) | (I & _)]).
    + destruct (op_base_tests _ O) as (_ & _ & _ & E240 & _). cbv beta in L. lia.
    + exact (land64_240 _ I L).
  - cbv beta in *. split; [exact BB|]. split; [lia|]. split; [lia|].
    intros h'. rewrite code_at_cat, (BITSv_w32 h').
    apply (need2_bound DISTS _ _ ext _ (wrap32 h') T (wrap32_nonneg h')); [lia | exact BB |].
    intros j Hj. apply (SUB j Hj).
Qed.

Lemma RX_DIST : RXP DIST PD (arm_DIST ivar_slow).
Proof.
  intros dI dO Ws W V' M (Hb & Hh & ext & T) Hm E. pose proof (mo_s _ _ _ _ M) as Hs. unfold BitsOK in Hb.
  set (s := w_s Ws) in *.
  pose proof (dist_need1 s ext T) as N1.
  unfold arm_DIST in E. rewrite gs_bind in E. cbv beta in E. fold s in E.
  apply bind_leave in E. destruct E as [E1 | (here & Ws1 & ED1 & E2)].
  - (* the root decode left *)
    unfold DECODE1 in E1.
    destruct (dk_leave_hold 8 _ _ _ 15 Ws V' E1 N1 Hb ltac:(lia) Hh) as (Sv & _).
    rewrite (disp_at _ DIST) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF DIST) with (arm_DIST ivar_slow). unfold arm_DIST. rewrite !gs_bind.
    change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs. fold s.
    rewrite (abind_run (DECODE1 _ _) _ (partner dI dO W V')), (abind_run (DECODE1 _ _) _ W).
    unfold DECODE1. rewrite (decode_restart 8 _ _ _ 15 dI dO Ws W V' M E1 N1 Hb ltac:(reflexivity) ltac:(cbn; lia)).
    reflexivity.
  - unfold DECODE1 in ED1.
    destruct (dk_run 8 _ _ _ 15 Ws here Ws1 ED1 N1 Hb ltac:(lia) ltac:(cbn; lia) Hh)
      as (He & Hn & S1 & C1 & B1 & Hh1 & Hc1).
    destruct (MonoA_DECODE1 (is_distcode s) (is_distbits s) dI dO Ws W M) as (D1 & _ & _).
    destruct (D1 here Ws1 ED1) as (W1 & EW1 & M1).
    cbv beta in He. rewrite S1 in He. fold s in He, S1.
    apply bind_leave in E2. destruct E2 as [E3 | (here2 & Ws2 & EL & E4)].
    + (* the sub-table decode left *)
      destruct (Z.land (code_op here) 240 =? 0) eqn:Lb; [| discriminate E3].
      pose proof Lb as L. apply Z.eqb_eq in L.
      cbv zeta in E3. apply bind_leave in E3. destruct E3 as [ED2 | (x & w3 & _ & E5)].
      2: { exfalso. eapply NL_use; [| exact E5]. noleave. }
      rewrite He in L.
      destruct (dist_link_facts s ext (ir_hold (w_r Ws1)) T L) as (BB & Hr & Ho & N2).
      rewrite <- He in BB, Ho, N2.
      unfold DECODE2 in ED2.
      destruct (dk_leave_hold 8 _ _ _ 30 Ws1 V' ED2 ltac:(rewrite S1; exact N2) ltac:(lia) ltac:(lia) Hh1)
        as (Sv & Cv & Bv & Hhv & Hcv).
      assert (Hix : BITSv (ir_hold (w_r V')) (is_distbits s) = BITSv (ir_hold (w_r Ws1)) (is_distbits s))
        by (apply (BITSv_cong _ _ (ir_bits (w_r Ws1))); try lia; exact Hcv).
      assert (Hit : code_at (w_s V') (is_distcode s) (BITSv (ir_hold (w_r V')) (is_distbits s)) = here)
        by (rewrite Sv, S1, Hix; symmetry; exact He).
      rewrite (disp_at _ DIST) by (cbn [w_s partner]; rewrite Sv, S1; exact Hm).
      change (sel NF DIST) with (arm_DIST ivar_slow). unfold arm_DIST. rewrite !gs_bind.
      change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, S1, Hs. cbv beta.
      rewrite (abind_run (DECODE1 _ _) _ (partner dI dO W V')), (abind_run (DECODE1 _ _) _ W), EW1.
      unfold DECODE1. rewrite (dk_hit 7 _ _ _ (partner dI dO W V')).
      2: { change (w_s (partner dI dO W V')) with (w_s V'). change (ir_hold (w_r (partner dI dO W V'))) with (ir_hold (w_r V')).
           change (ir_bits (w_r (partner dI dO W V'))) with (ir_bits (w_r V')). cbv beta. rewrite Hit. lia. }
      change (w_s (partner dI dO W V')) with (w_s V'). change (ir_hold (w_r (partner dI dO W V'))) with (ir_hold (w_r V')).
      cbv beta. rewrite Hit, Lb. cbv zeta.
      unfold abind. unfold DECODE2.
      rewrite (partner_icall dI dO W W1 V' ltac:(symmetry; exact (WC_DECODE_k _ _ _ _ _ _ _ EW1))).
      rewrite (decode_restart 8 _ _ _ 30 dI dO Ws1 W1 V' M1 ED2 ltac:(rewrite S1; exact N2)
                 ltac:(lia) ltac:(reflexivity) ltac:(cbn; lia)).
      reflexivity.
    + (* both decodes ran: the leave is in DISTEXT *)
      destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws3 & E5 & E6).
      destruct (leave_noleave _ _ _ _ E6 ltac:(noleave)) as ([] & Ws4 & E7 & E8).
      destruct (negb (Z.land (code_op here2) 64 =? 0)) eqn:Bd.
      { exfalso. eapply NL_use; [| exact E8]. noleave. }
      destruct (leave_noleave _ _ _ _ E8 ltac:(noleave)) as ([] & Ws5 & E9 & E10).
      assert (Bits5 : 0 <= ir_bits (w_r Ws5)).
      { unfold DROPBITS, ur in E5. injection E5 as <-. unfold add_back, aux, us in E7. cbn [iv_aux ivar_slow] in E7.
        injection E7 as <-. unfold us in E9. injection E9 as <-. cbn [w_r wset_s wset_r ir_bits irset_bits].
        apply wrap32_range. }
      assert (Ext5 : is_extra (w_s Ws5) = Z.land (code_op here2) 15).
      { unfold us in E9. injection E9 as <-. reflexivity. }
      unfold arm_DIST. rewrite gs_bind, Hs. cbv beta.
      apply (RXP_peel (DECODE1 (is_distcode s) (is_distbits s)) _ dI dO Ws W V' here Ws1);
        [apply MonoA_DECODE1 | wc6 | exact M | exact ED1 | intros W1' M1'].
      apply (RXP_peel _ _ dI dO Ws1 W1' V' here2 Ws2); [monoa | wc6 | exact M1' | exact EL | intros W2 M2].
      apply (RXP_peel _ _ dI dO Ws2 W2 V' tt Ws3); [apply MonoA_DROPBITS | wc6 | exact M2 | exact E5 | intros W3 M3].
      apply (RXP_peel _ _ dI dO Ws3 W3 V' tt Ws4); [monoa | wc6 | exact M3 | exact E7 | intros W4 M4].
      rewrite Bd.
      apply (RXP_peel _ _ dI dO Ws4 W4 V' tt Ws5); [apply MonoA_us | wc6 | exact M4 | exact E9 | intros W5 M5].
      apply (RXP_last DISTEXT (fun w => BitsOK w /\ 0 <= is_extra (w_s w) <= 15) (arm_DISTEXT ivar_slow) dI dO Ws5 W5 V'
               RX_DISTEXT M5); [| exact E10].
      unfold BitsOK. cbn [w_s w_r wset_s]. split; [exact Bits5|].
      change (is_extra (iset_mode (w_s Ws5) DISTEXT)) with (is_extra (w_s Ws5)). rewrite Ext5. apply land15_range.
Qed.

(** ** What a trip keeps: bits and hold nonnegative, the tables in place *)

Definition TBH (c : arr) (dc : codeptr) (db : Z) (lc : codeptr) (lb : Z) (w : iw) : Prop :=
  0 <= ir_bits (w_r w) /\ 0 <= ir_hold (w_r w) /\ is_codes (w_s w) = c /\ is_distcode (w_s w) = dc
  /\ is_distbits (w_s w) = db /\ is_lencode (w_s w) = lc /\ is_lenbits (w_s w) = lb.

Definition KT {A} (m : AM A) : Prop :=
  forall c dc db lc lb w x w1, m w = ARun x w1 -> TBH c dc db lc lb w -> TBH c dc db lc lb w1.

Lemma KT_bind : forall {A B} (m : AM A) (f : A -> AM B), KT m -> (forall x, KT (f x)) -> KT (abind m f).
Proof.
  intros A B m f Hm Hf c dc db lc lb w x w1 E T. unfold abind in E.
  destruct (m w) as [x0 w0 | w0 | rc w0] eqn:Em; try discriminate E.
  exact (Hf x0 c dc db lc lb w0 x w1 E (Hm c dc db lc lb w x0 w0 Em T)).
Qed.
Lemma KT_if : forall {A} (b : bool) (m1 m2 : AM A), KT m1 -> KT m2 -> KT (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma KT_ret : forall {A} (a : A), KT (aret a).
Proof. intros A a c dc db lc lb w x w1 E T. injection E as _ <-. exact T. Qed.
Lemma KT_gs : forall {A} (f : inflate_state -> A), KT (gs f).
Proof. intros A f c dc db lc lb w x w1 E T. injection E as _ <-. exact T. Qed.
Lemma KT_gr : forall {A} (f : iregs -> A), KT (gr f).
Proof. intros A f c dc db lc lb w x w1 E T. injection E as _ <-. exact T. Qed.
Lemma KT_uc : forall f, KT (uc f).
Proof. intros f c dc db lc lb w x w1 E T. injection E as _ <-. exact T. Qed.
Lemma KT_leave : forall {A}, KT (@aleave A). Proof. intros A c dc db lc lb w x w1 E. discriminate E. Qed.
Lemma KT_return : forall {A} rc, KT (@areturn A rc). Proof. intros A rc c dc db lc lb w x w1 E. discriminate E. Qed.
Lemma KT_us : forall f, (forall s, is_codes (f s) = is_codes s /\ is_distcode (f s) = is_distcode s
  /\ is_distbits (f s) = is_distbits s /\ is_lencode (f s) = is_lencode s /\ is_lenbits (f s) = is_lenbits s) -> KT (us f).
Proof.
  intros f H c dc db lc lb w x w1 E (T1 & T2 & T3 & T4 & T5 & T6 & T7). injection E as _ <-.
  destruct (H (w_s w)) as (A1 & A2 & A3 & A4 & A5). unfold TBH. cbn [w_s w_r wset_s].
  split; [exact T1|]. split; [exact T2|]. rewrite A1, A2, A3, A4, A5. repeat split; assumption.
Qed.
Lemma KT_ur : forall f, (forall r, 0 <= ir_bits r -> 0 <= ir_hold r -> 0 <= ir_bits (f r) /\ 0 <= ir_hold (f r)) -> KT (ur f).
Proof.
  intros f H c dc db lc lb w x w1 E (T1 & T2 & T3). injection E as _ <-. cbn [w_s w_r wset_r].
  destruct (H (w_r w) T1 T2) as (A1 & A2). split; [exact A1|]. split; [exact A2 | exact T3].
Qed.
Lemma KT_PULLBYTE : KT PULLBYTE.
Proof.
  intros c dc db lc lb w x w1 E (T1 & T2 & T3). unfold PULLBYTE in E. destruct (ir_have (w_r w) =? 0); [discriminate E|].
  injection E as _ <-. cbn [w_s w_r wset_r ir_bits ir_hold]. split; [apply wrap32_range|]. split; [apply wrap64_range | exact T3].
Qed.
Lemma KT_NEEDBITS_k : forall k n, KT (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply KT_ret|].
  apply KT_bind; [apply KT_gr | intros b]. apply KT_if; [| apply KT_ret].
  apply KT_bind; [apply KT_PULLBYTE | intros _; apply IH].
Qed.
Lemma KT_DECODE_k : forall k p index need, KT (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply KT_bind; [apply KT_gr | intros h; apply KT_gs].
  - apply KT_bind; [apply KT_gr | intros h]. apply KT_bind; [apply KT_gr | intros b].
    apply KT_bind; [apply KT_gs | intros e]. apply KT_if; [apply KT_ret|].
    apply KT_bind; [apply KT_PULLBYTE | intros _; apply IH].
Qed.

End RtBudS.
Ltac kt_step :=
  match goal with
  | |- KT (aret _) => apply KT_ret
  | |- KT aleave => apply KT_leave
  | |- KT (areturn _) => apply KT_return
  | |- KT (gs _) => apply KT_gs
  | |- KT (gr _) => apply KT_gr
  | |- KT (uc _) => apply KT_uc
  | |- KT (abind _ _) => apply KT_bind; [| intros ?]
  | |- KT (if _ then _ else _) => apply KT_if
  | |- KT (let _ := _ in _) => cbv zeta
  | |- KT (NEEDBITS _) => apply KT_NEEDBITS_k
  | |- KT (DECODE1 _ _) => apply KT_DECODE_k
  | |- KT (DECODE2 _ _) => apply KT_DECODE_k
  | |- KT (BITS _) => unfold BITS
  | |- KT HOLD => unfold HOLD
  | |- KT (set_mode _) => unfold set_mode
  | |- KT (go_bad _) => unfold go_bad, set_msg, set_mode
  | |- KT (aux _ _) => unfold aux
  | |- KT (set_back _ _) => unfold set_back
  | |- KT (add_back _ _) => unfold add_back
  | |- KT (us _) => apply KT_us; intros ?; repeat split
  | |- KT (DROPBITS _) =>
      unfold DROPBITS; apply KT_ur; intros ? ? ?; cbn [ir_bits ir_hold irset_bits irset_hold];
      split; [apply wrap32_range | apply Z.shiftr_nonneg; assumption]
  | |- KT INITBITS => unfold INITBITS; apply KT_ur; intros ? ? ?; cbn; lia
  | |- KT (ur (fun r => irset_ret r _)) => apply KT_ur; intros ? ? ?; cbn [ir_bits ir_hold irset_ret]; lia
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac kt := repeat kt_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** LENEXT, then DIST *)

Definition PLE (w : iw) : Prop := PD w /\ 0 <= is_extra (w_s w) <= 15.

Lemma PD_of_TBH : forall w w1, PD w -> TBH (is_codes (w_s w)) (is_distcode (w_s w)) (is_distbits (w_s w))
  (is_lencode (w_s w)) (is_lenbits (w_s w)) w1 -> PD w1.
Proof.
  intros w w1 (Hb & Hh & ext & T) (B1 & H1 & C1 & D1 & E1 & _). split; [exact B1|]. split; [exact H1|].
  exists ext. rewrite C1, D1, E1. exact T.
Qed.

Lemma TBH_self : forall w, 0 <= ir_bits (w_r w) -> 0 <= ir_hold (w_r w) ->
  TBH (is_codes (w_s w)) (is_distcode (w_s w)) (is_distbits (w_s w)) (is_lencode (w_s w)) (is_lenbits (w_s w)) w.
Proof. intros w H1 H2. repeat split; assumption. Qed.

Lemma RX_LENEXT : RXP LENEXT PLE (arm_LENEXT ivar_slow).
Proof.
  intros dI dO Ws W V' M ((Hb & Hh & ext & T) & He) Hm E. pose proof (mo_s _ _ _ _ M) as Hs. unfold BitsOK in Hb.
  unfold arm_LENEXT in E. rewrite gs_bind in E. cbv beta in E.
  apply bind_leave in E. destruct E as [E1 | ([] & Ws1 & EB & E2)].
  - destruct (negb (is_extra (w_s Ws) =? 0)) eqn:C; [| discriminate E1].
    apply bind_leave in E1. destruct E1 as [NB | (x & w1 & _ & E3)].
    2: { exfalso. eapply NL_use; [| exact E3]. noleave. }
    destruct (nb_leave8 _ Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ LENEXT) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF LENEXT) with (arm_LENEXT ivar_slow). unfold arm_LENEXT. rewrite !gs_bind.
    change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, C.
    unfold abind. rewrite (nb_restart _ dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as ([] & Ws2 & E3 & E4).
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws3 & E5 & E6).
    assert (KB : KT (if negb (is_extra (w_s Ws) =? 0) then
                       NEEDBITS (is_extra (w_s Ws)) ;;
                       do v <- BITS (is_extra (w_s Ws)) ;
                       us (fun s => iset_length s (wrap32 (is_length s + v))) ;;
                       DROPBITS (is_extra (w_s Ws)) ;; add_back ivar_slow (is_extra (w_s Ws))
                     else aret tt)) by kt.
    pose proof (KB _ _ _ _ _ Ws tt Ws1 EB (TBH_self Ws Hb Hh)) as T1.
    assert (KA : KT (aux ivar_slow (fun s => iset_was s (is_length s)))) by kt.
    pose proof (KA _ _ _ _ _ Ws1 tt Ws2 E3 T1) as T2.
    unfold arm_LENEXT. rewrite gs_bind, Hs. cbv beta.
    apply (RXP_peel _ _ dI dO Ws W V' tt Ws1); [monoa | wc6 | exact M | exact EB | intros W1 M1].
    apply (RXP_peel _ _ dI dO Ws1 W1 V' tt Ws2); [monoa | wc6 | exact M1 | exact E3 | intros W2 M2].
    apply (RXP_last DIST PD (arm_DIST ivar_slow) dI dO Ws2 W2 V' RX_DIST M2); [| exact E4].
    apply (PD_of_TBH Ws); [exact (conj Hb (conj Hh (ex_intro _ ext T))) |].
    destruct T2 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). repeat split; assumption.
Qed.

(** ** LEN (the slow machine's), then LENEXT *)

Definition PL (w : iw) : Prop :=
  PD w /\ exists ext, tab_ok LENS (fun i => cat (is_codes (w_s w)) (is_lencode (w_s w)) i) (is_lenbits (w_s w)) ext = true.

Lemma len_need1 : forall s ext, tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true ->
  forall h, code_bits (code_at s (is_lencode s) (BITSv h (is_lenbits s))) <= 15.
Proof.
  intros s ext T h. rewrite code_at_cat. destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  destruct (tab_root_entry LENS _ _ ext (BITSv h (is_lenbits s)) T (BITSv_root h (is_lenbits s) ltac:(lia))) as (B & _).
  lia.
Qed.

Lemma len_link_facts : forall s ext h, tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true ->
  negb (code_op (code_at s (is_lencode s) (BITSv h (is_lenbits s))) =? 0)
    && (Z.land (code_op (code_at s (is_lencode s) (BITSv h (is_lenbits s)))) 240 =? 0) = true ->
  let last := code_at s (is_lencode s) (BITSv h (is_lenbits s)) in
  code_bits last = is_lenbits s /\ 1 <= is_lenbits s <= 15 /\ 0 <= code_op last /\
  forall h', wrap32 (code_bits last + code_bits (code_at s (is_lencode s)
               (code_val last + Z.shiftr (BITSv h' (code_bits last + code_op last)) (code_bits last)))) <= 30.
Proof.
  intros s ext h T L last. unfold last in *. rewrite !code_at_cat in *.
  apply andb_true_iff in L. destruct L as (L1 & L2). apply negb_true_iff, Z.eqb_neq in L1. apply Z.eqb_eq in L2.
  destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  destruct (tab_root_entry LENS _ _ ext (BITSv h (is_lenbits s)) T (BITSv_root h (is_lenbits s) ltac:(lia)))
    as (B & Hr & Hext & [(NL & TM) | (O1 & BB & V & X & SUB)]).
  - exfalso. destruct (term_ok_LENS _ _ TM) as (_ & [(O0 & _) | [(O & _) | (I & _)]]).
    + cbv beta in L1. exact (L1 O0).
    + destruct (op_base_tests _ O) as (_ & _ & _ & E240 & _). cbv beta in L2. lia.
    + exact (land64_240 _ I L2).
  - cbv beta in *. split; [exact BB|]. split; [lia|]. split; [lia|].
    intros h'. rewrite code_at_cat, (BITSv_w32 h').
    apply (need2_bound LENS _ _ ext _ (wrap32 h') T (wrap32_nonneg h')); [lia | exact BB |].
    intros j Hj. apply (SUB j Hj).
Qed.

Lemma set_back0_noop : forall w, is_back (w_s w) = 0 -> set_back ivar_slow 0 w = ARun tt w.
Proof.
  intros [s c r] H. cbn [w_s] in H. unfold set_back, aux, us. cbn [iv_aux ivar_slow w_s wset_s].
  destruct s. cbn in H. subst. reflexivity.
Qed.

Lemma RX_LEN : RXP LEN PL (arm_LEN ivar_slow).
Proof.
  intros dI dO Ws W V' M ((Hb & Hh & extD & TD) & extL & TL) Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold BitsOK in Hb.
  rewrite arm_LEN_slow in E. unfold arm_LEN_s in E.
  destruct (leave_noleave _ _ _ _ E ltac:(noleave)) as ([] & Ws0 & E0 & E1).
  assert (S0 : w_s Ws0 = iset_back (w_s Ws) 0) by (unfold set_back, aux, us in E0; cbn [iv_aux ivar_slow] in E0;
                                                    injection E0 as <-; reflexivity).
  assert (R0 : w_r Ws0 = w_r Ws /\ w_c Ws0 = w_c Ws) by (unfold set_back, aux, us in E0; cbn [iv_aux ivar_slow] in E0;
                                                          injection E0 as <-; split; reflexivity).
  destruct R0 as (R0 & C0).
  destruct (MonoA_us (fun s => iset_back s 0) dI dO Ws W M) as (U1 & _ & _).
  destruct (U1 tt Ws0 ltac:(unfold set_back, aux in E0; cbn [iv_aux ivar_slow] in E0; exact E0)) as (W0 & EW0 & M0).
  pose proof (mo_s _ _ _ _ M0) as Hs0.
  assert (TL0 : exists ext, tab_ok LENS (fun i => cat (is_codes (w_s Ws0)) (is_lencode (w_s Ws0)) i)
                                       (is_lenbits (w_s Ws0)) ext = true)
    by (exists extL; rewrite S0; exact TL).
  destruct TL0 as (ext0 & TL0).
  pose proof (len_need1 (w_s Ws0) ext0 TL0) as N1.
  rewrite gs_bind in E1. cbv beta in E1.
  assert (Hb0 : 0 <= ir_bits (w_r Ws0)) by (rewrite R0; exact Hb).
  assert (Hh0 : 0 <= ir_hold (w_r Ws0)) by (rewrite R0; exact Hh).
  assert (Hm0 : is_mode (w_s Ws0) = LEN) by (rewrite S0; exact Hm).
  assert (Bk0 : is_back (w_s Ws0) = 0) by (rewrite S0; reflexivity).
  apply bind_leave in E1. destruct E1 as [E2 | (here & Ws1 & ED1 & E3)].
  - (* the root decode left *)
    unfold DECODE1 in E2.
    destruct (dk_leave_hold 8 _ _ _ 15 Ws0 V' E2 N1 Hb0 ltac:(lia) Hh0) as (Sv & _).
    rewrite (disp_at _ LEN) by (cbn [w_s partner]; rewrite Sv; exact Hm0).
    change (sel NF LEN) with (arm_LEN ivar_slow). rewrite (arm_LEN_slow (partner dI dO W V')), (arm_LEN_slow W).
    unfold arm_LEN_s.
    rewrite (abind_run (set_back ivar_slow 0) _ (partner dI dO W V')), (abind_run (set_back ivar_slow 0) _ W).
    rewrite (set_back0_noop (partner dI dO W V')) by (cbn [w_s partner]; rewrite Sv; exact Bk0).
    unfold set_back, aux in EW0 |- *. cbn [iv_aux ivar_slow] in EW0 |- *. rewrite EW0.
    rewrite !gs_bind. change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs0. cbv beta.
    rewrite (abind_run (DECODE1 _ _) _ (partner dI dO W V')), (abind_run (DECODE1 _ _) _ W0).
    rewrite (partner_icall dI dO W W0 V' ltac:(symmetry; exact (WC_us _ _ _ _ EW0))).
    unfold DECODE1. rewrite (decode_restart 8 _ _ _ 15 dI dO Ws0 W0 V' M0 E2 N1 Hb0 ltac:(reflexivity) ltac:(cbn; lia)).
    reflexivity.
  - unfold DECODE1 in ED1.
    destruct (dk_run 8 _ _ _ 15 Ws0 here Ws1 ED1 N1 Hb0 ltac:(lia) ltac:(cbn; lia) Hh0)
      as (He & Hn & S1 & C1 & B1 & Hh1 & Hc1).
    destruct (MonoA_DECODE1 (is_lencode (w_s Ws0)) (is_lenbits (w_s Ws0)) dI dO Ws0 W0 M0) as (D1 & _ & _).
    destruct (D1 here Ws1 ED1) as (W1 & EW1 & M1).
    cbv beta in He. rewrite S1 in He.
    apply bind_leave in E3. destruct E3 as [E4 | (here2 & Ws2 & EL & E5)].
    + (* the sub-table decode left *)
      destruct (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) eqn:Lb; [| discriminate E4].
      cbv zeta in E4. apply bind_leave in E4. destruct E4 as [ED2 | (x & w3 & _ & E6)].
      2: { exfalso. eapply NL_use; [| exact E6]. noleave. }
      pose proof Lb as L. rewrite He in L.
      destruct (len_link_facts (w_s Ws0) ext0 (ir_hold (w_r Ws1)) TL0 L) as (BB & Hr & Ho & N2).
      rewrite <- He in BB, Ho, N2.
      unfold DECODE2 in ED2.
      destruct (dk_leave_hold 8 _ _ _ 30 Ws1 V' ED2 ltac:(rewrite S1; exact N2) ltac:(lia) ltac:(lia) Hh1)
        as (Sv & Cv & Bv & Hhv & Hcv).
      assert (Hix : BITSv (ir_hold (w_r V')) (is_lenbits (w_s Ws0)) = BITSv (ir_hold (w_r Ws1)) (is_lenbits (w_s Ws0)))
        by (apply (BITSv_cong _ _ (ir_bits (w_r Ws1))); try lia; exact Hcv).
      assert (Hit : code_at (w_s V') (is_lencode (w_s Ws0)) (BITSv (ir_hold (w_r V')) (is_lenbits (w_s Ws0))) = here)
        by (rewrite Sv, S1, Hix; symmetry; exact He).
      rewrite (disp_at _ LEN) by (cbn [w_s partner]; rewrite Sv, S1; exact Hm0).
      change (sel NF LEN) with (arm_LEN ivar_slow). rewrite (arm_LEN_slow (partner dI dO W V')), (arm_LEN_slow W).
      unfold arm_LEN_s.
      rewrite (abind_run (set_back ivar_slow 0) _ (partner dI dO W V')), (abind_run (set_back ivar_slow 0) _ W).
      rewrite (set_back0_noop (partner dI dO W V')) by (cbn [w_s partner]; rewrite Sv, S1; exact Bk0).
      unfold set_back, aux in EW0 |- *. cbn [iv_aux ivar_slow] in EW0 |- *. rewrite EW0.
      rewrite !gs_bind. change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, S1, Hs0. cbv beta.
      rewrite (abind_run (DECODE1 _ _) _ (partner dI dO W V')), (abind_run (DECODE1 _ _) _ W0), EW1.
      unfold DECODE1. rewrite (dk_hit 7 _ _ _ (partner dI dO W V')).
      2: { change (w_s (partner dI dO W V')) with (w_s V'). change (ir_hold (w_r (partner dI dO W V'))) with (ir_hold (w_r V')).
           change (ir_bits (w_r (partner dI dO W V'))) with (ir_bits (w_r V')). cbv beta. rewrite Sv, S1 in Hit |- *.
           rewrite Hit. lia. }
      change (w_s (partner dI dO W V')) with (w_s V'). change (ir_hold (w_r (partner dI dO W V'))) with (ir_hold (w_r V')).
      cbv beta. rewrite Hit, Lb. cbv zeta.
      unfold abind. unfold DECODE2.
      assert (CW : w_c W = w_c W1).
      { rewrite (WC_DECODE_k _ _ _ _ _ _ _ EW1). exact (eq_sym (WC_us _ _ _ _ EW0)). }
      rewrite (partner_icall dI dO W W1 V' CW).
      rewrite (decode_restart 8 _ _ _ 30 dI dO Ws1 W1 V' M1 ED2 ltac:(rewrite S1; exact N2)
                 ltac:(lia) ltac:(reflexivity) ltac:(cbn; lia)).
      reflexivity.
    + (* the leave is in LENEXT *)
      destruct (leave_noleave _ _ _ _ E5 ltac:(noleave)) as ([] & Ws3 & E6 & E7).
      destruct (leave_noleave _ _ _ _ E7 ltac:(noleave)) as ([] & Ws4 & E8 & E9).
      destruct (leave_noleave _ _ _ _ E9 ltac:(noleave)) as ([] & Ws5 & E10 & E11).
      destruct (code_op here2 =? 0) eqn:O0.
      { exfalso. eapply NL_use; [| exact E11]. noleave. }
      destruct (negb (Z.land (code_op here2) 32 =? 0)) eqn:O32.
      { exfalso. eapply NL_use; [| exact E11]. noleave. }
      destruct (negb (Z.land (code_op here2) 64 =? 0)) eqn:O64.
      { exfalso. eapply NL_use; [| exact E11]. noleave. }
      destruct (leave_noleave _ _ _ _ E11 ltac:(noleave)) as ([] & Ws6 & E12 & E13).
      (* what the steps keep *)
      assert (K1 : KT (DECODE1 (is_lencode (w_s Ws0)) (is_lenbits (w_s Ws0)))) by kt.
      assert (K2 : KT (if negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0) then
                         let last := here in
                         do here <- DECODE2 (is_lencode (w_s Ws0)) last ;
                         DROPBITS (code_bits last) ;; add_back ivar_slow (code_bits last) ;; aret here
                       else aret here)) by kt.
      assert (K3 : KT (DROPBITS (code_bits here2))) by kt.
      assert (K4 : KT (add_back ivar_slow (code_bits here2))) by kt.
      assert (K5 : KT (us (fun s => iset_length s (code_val here2)))) by kt.
      assert (K6 : KT (us (fun s => iset_extra s (Z.land (code_op here2) 15)))) by kt.
      pose proof (TBH_self Ws0 Hb0 Hh0) as T0.
      pose proof (K1 _ _ _ _ _ Ws0 here Ws1 ED1 T0) as T1.
      pose proof (K2 _ _ _ _ _ Ws1 here2 Ws2 EL T1) as T2.
      pose proof (K3 _ _ _ _ _ Ws2 tt Ws3 E6 T2) as T3.
      pose proof (K4 _ _ _ _ _ Ws3 tt Ws4 E8 T3) as T4.
      pose proof (K5 _ _ _ _ _ Ws4 tt Ws5 E10 T4) as T5.
      pose proof (K6 _ _ _ _ _ Ws5 tt Ws6 E12 T5) as T6.
      assert (Ext6 : is_extra (w_s Ws6) = Z.land (code_op here2) 15) by (unfold us in E12; injection E12 as <-; reflexivity).
      rewrite arm_LEN_slow. unfold arm_LEN_s.
      apply (RXP_peel _ _ dI dO Ws W V' tt Ws0); [monoa | wc6 | exact M | exact E0 | intros W0' M0'].
      rewrite gs_bind, (mo_s _ _ _ _ M0'). cbv beta.
      apply (RXP_peel (DECODE1 _ _) _ dI dO Ws0 W0' V' here Ws1);
        [apply MonoA_DECODE1 | wc6 | exact M0' | exact ED1 | intros W1' M1'].
      apply (RXP_peel _ _ dI dO Ws1 W1' V' here2 Ws2); [monoa | wc6 | exact M1' | exact EL | intros W2 M2].
      apply (RXP_peel _ _ dI dO Ws2 W2 V' tt Ws3); [apply MonoA_DROPBITS | wc6 | exact M2 | exact E6 | intros W3 M3].
      apply (RXP_peel _ _ dI dO Ws3 W3 V' tt Ws4); [monoa | wc6 | exact M3 | exact E8 | intros W4 M4].
      apply (RXP_peel _ _ dI dO Ws4 W4 V' tt Ws5); [apply MonoA_us | wc6 | exact M4 | exact E10 | intros W5 M5].
      rewrite O0, O32, O64.
      apply (RXP_peel _ _ dI dO Ws5 W5 V' tt Ws6); [apply MonoA_us | wc6 | exact M5 | exact E12 | intros W6 M6].
      apply (RXP_last LENEXT PLE (arm_LENEXT ivar_slow) dI dO Ws6 W6 V' RX_LENEXT M6); [| exact E13].
      split.
      * apply (PD_of_TBH Ws0).
        { split; [exact Hb0|]. split; [exact Hh0|]. exists extD. rewrite S0. exact TD. }
        destruct T6 as (A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold TBH. cbn [w_s w_r wset_s].
        repeat split; assumption.
      * change (is_extra (w_s (wset_s Ws6 (iset_mode (w_s Ws6) LENEXT)))) with (is_extra (w_s Ws6)).
        rewrite Ext6. apply land15_range.
Qed.

(** ** LEN_, then LEN *)

Lemma RX_LEN_ : RXP LEN_ PL (arm_LEN_ ivar_slow).
Proof.
  intros dI dO Ws W V' M P Hm E.
  change (arm_LEN_ ivar_slow W) with (abind (aret tt) (fun _ => abind (set_mode LEN) (fun _ => arm_LEN ivar_slow)) W).
  apply (RXP_chainK (aret tt) _ tt LEN PL (arm_LEN ivar_slow) dI dO Ws W V' Ws); try assumption;
    [apply MonoA_ret | apply WC6_of_WCk, WC_ret | exact RX_LEN | reflexivity | reflexivity].
Qed.

End RtBudS.
