(* w5b-carry P4 (          ): W5B/P/Z_infl_cost_bound.v reused from c14 W5A/P/Z_infl_cost_bound.v (no ASan image named), md5                                  *)
(* w5a-carry (            ): P/Z_infl_cost_bound.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InftreesCoverage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItProof.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItTable.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeA6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.Z.RefInflateNL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Z_infl_cost.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition TPOST (n : Z) {A} (res : ares A) : Prop :=
  match res with ARun _ w' => PHI w' < n | ALeave _ => True | ARet _ _ => True end.

Section TRules.
  Context {A B : Type}.
  Lemma TPOST_bind_run : forall n (m : AM A) (f : A -> AM B) w a w',
    m w = ARun a w' -> TPOST n (f a w') -> TPOST n (abind m f w).
  Proof. intros n m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  Lemma TPOST_bind_leave : forall n (m : AM A) (f : A -> AM B) w w',
    m w = ALeave w' -> TPOST n (abind m f w).
  Proof. intros n m f w w' E. unfold abind. rewrite E. exact I. Qed.
  Lemma TPOST_of_POST : forall w0 (res : ares A), POST w0 res -> TPOST (PHI w0) res.
  Proof. intros w0 res H. destruct res; cbn [POST TPOST] in *; [exact (proj2 H) | exact I | exact I]. Qed.
End TRules.

Section TableDrop.
  Variable flush : Z.

  Lemma arm_TABLE_drop : forall s c r,
    WINV (mkW s c r) -> is_mode s = TABLE ->
    TPOST (PHI (mkW s c r) - 111) (arm_TABLE ivar_ref flush (mkW s c r)).
  Proof.
    intros s c r HW E. unfold arm_TABLE.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb14].
    pose proof (CORE_length s HC) as HL0.
    destruct (NEEDBITS_spec c 14 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    2:{ eapply TPOST_bind_leave. exact EQ. }
    eapply TPOST_bind_run; [exact EQ|]. cbv beta iota.
    pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
    pose proof HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RHO1] & _).
    Local Ltac trun lem := eapply TPOST_bind_run; [apply lem|]; cbv beta iota.
    aflat. trun BITS_eq. aflat. trun us_eq. aflat. trun DROPBITS_eq.
    aflat. trun BITS_eq. aflat. trun us_eq. aflat. trun DROPBITS_eq.
    aflat. trun BITS_eq. aflat. trun us_eq. aflat. trun DROPBITS_eq.
    aflat. trun gs_eq. sacc.
    rewrite (wrap32_id (ir_bits r1 - 5)) by lia. rewrite (wrap32_id (ir_bits r1 - 5 - 5)) by lia. rewrite (wrap32_id (ir_bits r1 - 5 - 5 - 4)) by lia.
    rewrite !BITSv_mod by (repeat (try apply Z.shiftr_nonneg); lia).
    pose proof (mod_pow2_range (ir_hold r1) 5 ltac:(lia)) as M1.
    pose proof (mod_pow2_range (Z.shiftr (ir_hold r1) 5) 5 ltac:(lia)) as M2.
    pose proof (mod_pow2_range (Z.shiftr (Z.shiftr (ir_hold r1) 5) 5) 4 ltac:(lia)) as M3.
    match goal with |- @TPOST _ _ (_ (mkW _ _ ?r4)) => set (r' := r4) in *; assert (HR' : REGS c r') end.
    { subst r'. apply REGS_holdbits; [apply REGS_holdbits; [apply REGS_holdbits; [exact HR1|]|]|].
      all: repeat (apply HB_drop); try (split; [exact RB1|exact RHO1]); lia. }
    lazymatch goal with |- @TPOST _ _ ((if ?cnd then _ else _) _) => destruct cnd eqn:Cbad end.
    - trun set_msg_eq. rewrite set_mode_eq. cbn [TPOST].
      unfold PHI. cbn [w_s w_c w_r]. subst r'. sacc. rewrite E. mred. lia.
    - apply Bool.orb_false_iff in Cbad as [C1 C2]. apply Z.ltb_ge in C1. apply Z.ltb_ge in C2.
      aflat. trun us_eq. trun set_mode_eq.

      match goal with |- @TPOST _ _ (arm_LENLENS _ _ ?wm) =>
        assert (HWm : WINV wm);
        [| assert (PM : PHI wm = PHI (mkW s c r) - 112);
           [| pose proof (TPOST_of_POST wm _ (arm_LENLENS_safe flush wm _ c r' HWm eq_refl ltac:(lia))) as T;
              rewrite PM in T; destruct (arm_LENLENS ivar_ref flush wm); cbn [TPOST] in *; [lia | exact I | exact I] ] ] end.
      + winv_split.
        * core_keep HC. exact HL0.
        * exact HR'.
        * split; [common_keep HCm|]. subst r'. sacc. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
          intros k Hk. exfalso. lia.
        * subst r'. sacc. rewrite Eo1. exact HWF.
        * subst r'. sacc. rewrite Ep1. exact HWB.
      + unfold PHI. cbn [w_s w_c w_r]. subst r'. sacc. rewrite E. mred. lia.
  Qed.

  Lemma dispatch_TABLE_drop : forall w a w',
    WINV w -> is_mode (w_s w) = TABLE -> dispatch ivar_ref flush w = ARun a w' -> PHI w' + 112 <= PHI w.
  Proof.
    intros [s c r] a w' HW E HD. cbn [w_s] in E.
    pose proof (arm_TABLE_drop s c r HW E) as T.
    assert (ED : dispatch ivar_ref flush (mkW s c r) = arm_TABLE ivar_ref flush (mkW s c r)).
    { unfold dispatch. rewrite abind_run. rewrite gs_eq. cbv beta. rewrite E. reflexivity. }
    rewrite ED in HD. rewrite HD in T. cbn [TPOST] in T. lia.
  Qed.
End TableDrop.

Lemma acost_TABLE_only : forall m, NLm m -> m <> TABLE -> acost m = 0.
Proof.
  intros m [H1 H2] H3. unfold acost.
  destruct (Z.eqb_spec m TABLE); [contradiction|]. destruct (Z.eqb_spec m LENLENS); [contradiction|].
  destruct (Z.eqb_spec m CODELENS); [contradiction|]. reflexivity.
Qed.

Lemma lcost_after_first : forall flush k w,
  WINV w -> NLs (w_s w) -> lcost flush k w <= 3 * (PHI w / 112 + 1).
Proof.
  intros flush k. induction k as [|k IH]; intros w HW HN.
  - cbn [lcost]. pose proof (PHI_nonneg w HW). assert (0 <= PHI w / 112) by (apply Z.div_pos; lia). lia.
  - rewrite lcost_S. pose proof (PHI_nonneg w HW) as P0.
    destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW ltac:(lia)) as DS.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [a w'|w'|rc w'] eqn:HD; cbn [POST] in DS.
    + destruct DS as [HW' HP'].
      pose proof (dispatch_run_nl flush _ _ _ HD) as HN'.
      pose proof (IH w' HW' HN') as IHw. pose proof (PHI_nonneg w' HW') as P1.
      cbn [w_s] in *.
      destruct (Z.eq_dec (is_mode s) TABLE) as [ET|NT].
      * pose proof (dispatch_TABLE_drop flush (mkW s c r) a w' HW ET HD) as DR. cbn [w_s] in DR.
        assert (A3 : acost (is_mode s) = 3) by (rewrite ET; reflexivity).
        rewrite A3.
        assert (PHI w' / 112 + 1 <= PHI (mkW s c r) / 112).
        { replace (PHI w' / 112 + 1) with ((PHI w' + 112) / 112) by (rewrite <- Z.div_add by lia; reflexivity).
          apply Z.div_le_mono; lia. }
        lia.
      * rewrite (acost_TABLE_only (is_mode s) HN NT).
        assert (PHI w' / 112 <= PHI (mkW s c r) / 112) by (apply Z.div_le_mono; lia).
        lia.
    + pose proof (acost_range (is_mode s)). assert (0 <= PHI (mkW s c r) / 112) by (apply Z.div_pos; lia). cbn [w_s] in *. lia.
    + pose proof (acost_range (is_mode s)). assert (0 <= PHI (mkW s c r) / 112) by (apply Z.div_pos; lia). cbn [w_s] in *. lia.
Qed.

Lemma lcost_any : forall flush k w, WINV w -> lcost flush k w <= 3 + 3 * (PHI w / 112 + 1).
Proof.
  intros flush k w HW. destruct k as [|k].
  - cbn [lcost]. pose proof (PHI_nonneg w HW). assert (0 <= PHI w / 112) by (apply Z.div_pos; lia). lia.
  - rewrite lcost_S. pose proof (PHI_nonneg w HW) as P0. pose proof (acost_range (is_mode (w_s w))) as AR.
    destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW ltac:(lia)) as DS.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [a w'|w'|rc w'] eqn:HD; cbn [POST] in DS.
    + destruct DS as [HW' HP'].
      pose proof (dispatch_run_nl flush _ _ _ HD) as HN'.
      pose proof (lcost_after_first flush k w' HW' HN') as L. pose proof (PHI_nonneg w' HW') as P1.
      assert (PHI w' / 112 <= PHI (mkW s c r) / 112) by (apply Z.div_le_mono; lia).
      cbn [w_s] in *. lia.
    + assert (0 <= PHI (mkW s c r) / 112) by (apply Z.div_pos; lia). cbn [w_s] in *. lia.
    + assert (0 <= PHI (mkW s c r) / 112) by (apply Z.div_pos; lia). cbn [w_s] in *. lia.
Qed.

Lemma PHI_bound : forall w, WINV w -> PHI w <= 64 * ir_have (w_r w) + 8 * 63 + 8 * ir_left (w_r w) + 3.
Proof.
  intros [s c r] HW. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (_ & HR & _ & _ & _).
  destruct HR as (_ & _ & _ & _ & _ & _ & [RB RHO] & _ & _ & _).
  unfold PHI. cbn [w_s w_c w_r]. pose proof (rank_range (is_mode s)). unfold HB in *. lia.
Qed.

