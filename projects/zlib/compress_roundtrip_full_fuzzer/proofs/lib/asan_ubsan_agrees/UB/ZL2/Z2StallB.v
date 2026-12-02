(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2StallB — IH3, the precise stall, sweep 2 (pc-inflate,           , DRAFT r0): from a state with no input,
    whose held bits stall its mode (Z2Stall.SCN), a fresh dispatch leaves at once: no input read, no output written,
    the call and the return code kept, and the mode is not DONE. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Local Open Scope Z_scope.

(** No progress: the call, the input and output positions and the return code are kept. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition NPR (w w' : iw) : Prop :=
  w_c w' = w_c w /\ ir_next (w_r w') = ir_next (w_r w) /\ ir_have (w_r w') = ir_have (w_r w)
  /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w) /\ ir_ret (w_r w') = ir_ret (w_r w).

Definition RSX (w : iw) (a : ares unit) : Prop :=
  exists w', a = ALeave w' /\ NPR w w' /\ is_mode (w_s w') <> DONE.

Lemma NPR_refl : forall w, NPR w w.
Proof. intros w. unfold NPR. repeat split. Qed.

Lemma NPR_trans : forall w1 w2 w3, NPR w1 w2 -> NPR w2 w3 -> NPR w1 w3.
Proof.
  intros w1 w2 w3 (A1 & B1 & C1 & D1 & E1 & F1) (A2 & B2 & C2 & D2 & E2 & F2). unfold NPR.
  repeat split; congruence.
Qed.

Lemma ne_DONE : forall m, (m =? DONE) = false -> m <> DONE.
Proof. intros m E H. subst m. rewrite Z.eqb_refl in E. discriminate E. Qed.

Lemma eqb_false : forall x y, x <> y -> (x =? y) = false.
Proof. intros x y H. apply Z.eqb_neq. exact H. Qed.

(** ** Composition *)

Lemma RSX_gs : forall {A} (g : inflate_state -> A) (f : A -> AM unit) w,
  RSX w (f (g (w_s w)) w) -> RSX w (abind (gs g) f w).
Proof. intros A g f w H. exact H. Qed.

Lemma RSX_gr : forall {A} (g : iregs -> A) (f : A -> AM unit) w,
  RSX w (f (g (w_r w)) w) -> RSX w (abind (gr g) f w).
Proof. intros A g f w H. exact H. Qed.

Lemma bind_leave : forall {A B} (m : AM A) (f : A -> AM B) w w', m w = ALeave w' -> abind m f w = ALeave w'.
Proof. intros A B m f w w' E. unfold abind. rewrite E. reflexivity. Qed.

Lemma RSX_lv : forall {A} (m : AM A) (f : A -> AM unit) w, m w = ALeave w -> is_mode (w_s w) <> DONE ->
  RSX w (abind m f w).
Proof. intros A m f w E H. exists w. split; [exact (bind_leave m f w w E) | split; [apply NPR_refl | exact H]]. Qed.

Lemma RSX_run : forall {A} (m : AM A) (f : A -> AM unit) w a w1, m w = ARun a w1 -> NPR w w1 -> RSX w1 (f a w1) ->
  RSX w (abind m f w).
Proof.
  intros A m f w a w1 E N (w' & E' & N' & M'). exists w'. unfold abind. rewrite E.
  split; [exact E' | split; [exact (NPR_trans _ _ _ N N') | exact M']].
Qed.

Lemma RSX_here : forall w, is_mode (w_s w) <> DONE -> RSX w (ALeave w).
Proof. intros w H. exists w. split; [reflexivity | split; [apply NPR_refl | exact H]]. Qed.

Lemma NPR_s : forall w s, NPR w (wset_s w s).
Proof. intros w s. unfold NPR. repeat split. Qed.

(** ** Primitive stalls *)

Lemma NEEDBITS_stall : forall n w, ir_have (w_r w) = 0 -> ir_bits (w_r w) < n -> NEEDBITS n w = ALeave w.
Proof.
  intros n w H0 Hb. unfold NEEDBITS. cbn [NEEDBITS_k]. unfold abind, gr. cbv beta iota.
  replace (ir_bits (w_r w) <? n) with true by (symmetry; apply Z.ltb_lt; exact Hb).
  unfold PULLBYTE. cbv beta zeta. rewrite H0. reflexivity.
Qed.

Lemma DECODE_stall : forall k p index need w, ir_have (w_r w) = 0 ->
  ir_bits (w_r w) < need (code_at (w_s w) p (index (ir_hold (w_r w)))) -> DECODE_k (S k) p index need w = ALeave w.
Proof.
  intros k p index need w H0 Hb. cbn [DECODE_k]. unfold abind, HOLD, gr, gs. cbv beta iota.
  replace (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)) with false
    by (symmetry; apply Z.leb_gt; exact Hb).
  unfold PULLBYTE. cbv beta zeta. rewrite H0. reflexivity.
Qed.

Lemma DECODE_run0 : forall k p index need w,
  need (code_at (w_s w) p (index (ir_hold (w_r w)))) <= ir_bits (w_r w) ->
  DECODE_k (S k) p index need w = ARun (code_at (w_s w) p (index (ir_hold (w_r w)))) w.
Proof.
  intros k p index need w Hb. cbn [DECODE_k]. unfold abind, HOLD, gr, gs. cbv beta iota.
  replace (need (code_at (w_s w) p (index (ir_hold (w_r w)))) <=? ir_bits (w_r w)) with true
    by (symmetry; apply Z.leb_le; exact Hb).
  reflexivity.
Qed.

Lemma DECODE1_stall : forall p nb w, ir_have (w_r w) = 0 ->
  ir_bits (w_r w) < code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) nb)) -> DECODE1 p nb w = ALeave w.
Proof. intros p nb w H0 Hb. unfold DECODE1. exact (DECODE_stall 7 p _ code_bits w H0 Hb). Qed.

Lemma DECODE1_run0 : forall p nb w,
  code_bits (code_at (w_s w) p (BITSv (ir_hold (w_r w)) nb)) <= ir_bits (w_r w) ->
  DECODE1 p nb w = ARun (code_at (w_s w) p (BITSv (ir_hold (w_r w)) nb)) w.
Proof. intros p nb w Hb. unfold DECODE1. exact (DECODE_run0 7 p _ code_bits w Hb). Qed.

Lemma DECODE2_stall : forall p last w, ir_have (w_r w) = 0 ->
  ir_bits (w_r w) < wrap32 (code_bits last + code_bits (code_at (w_s w) p
                       (code_val last + Z.shiftr (BITSv (ir_hold (w_r w)) (code_bits last + code_op last)) (code_bits last)))) ->
  DECODE2 p last w = ALeave w.
Proof. intros p last w H0 Hb. unfold DECODE2. exact (DECODE_stall 7 p _ _ w H0 Hb). Qed.

(** ** The two-level decode, generic in the table (LEN / DIST) *)

Lemma RS_decode : forall iv (pc : inflate_state -> codeptr) (rt : inflate_state -> Z) (lk cond : Z -> bool)
  (tail : Z -> AM unit) w,
  (forall e, cond e = lk (code_op e)) -> ir_have (w_r w) = 0 ->
  dstall (w_s w) (pc (w_s w)) (rt (w_s w)) lk (ir_hold (w_r w)) (ir_bits (w_r w)) -> is_mode (w_s w) <> DONE ->
  RSX w ((do s <- gs (fun s => s) ;
          do here <- DECODE1 (pc s) (rt s) ;
          do here <- (if cond here then
                        let last := here in
                        do here <- DECODE2 (pc s) last ;
                        DROPBITS (code_bits last) ;;
                        add_back iv (code_bits last) ;;
                        aret here
                      else aret here) ;
          tail here)%am w).
Proof.
  intros iv pc rt lk cond tail w Hc H0 D Hm. apply RSX_gs. cbv beta.
  unfold dstall in D. cbv zeta in D. destruct D as [D | (D1 & D2 & D3)].
  - apply RSX_lv; [apply DECODE1_stall; [exact H0 | exact D] | exact Hm].
  - apply (RSX_run _ _ w _ w (DECODE1_run0 _ _ w D2) (NPR_refl w)).
    rewrite Hc, D1. cbv beta iota zeta.
    apply RSX_lv; [| exact Hm]. apply bind_leave. apply DECODE2_stall; [exact H0 | exact D3].
Qed.

(** ** The loops of the code-lengths arms, one round *)

Lemma lenlens_while1_stall : forall k w, (is_have (w_s w) <? is_ncode (w_s w)) = true -> ir_have (w_r w) = 0 ->
  ir_bits (w_r w) < 3 -> lenlens_while1 (S k) w = ALeave w.
Proof.
  intros k w G H0 Hb. cbn [lenlens_while1]. unfold abind at 1, gs at 1. cbv beta iota. rewrite G. cbv beta iota.
  apply bind_leave. apply NEEDBITS_stall; assumption.
Qed.

Lemma codelens_body_stall : forall w, ir_have (w_r w) = 0 -> cstall (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  codelens_body w = ALeave w.
Proof.
  intros w H0 C. unfold cstall in C. cbv zeta in C. unfold codelens_body.
  unfold abind at 1, gs at 1. cbv beta iota.
  destruct C as [C | (C1 & C2 & C3)].
  - apply bind_leave. apply DECODE1_stall; assumption.
  - set (e := code_at (w_s w) (is_lencode (w_s w)) (BITSv (ir_hold (w_r w)) (is_lenbits (w_s w)))) in *.
    unfold abind at 1. rewrite (DECODE1_run0 _ _ w C1). fold e. cbv beta iota.
    rewrite (proj2 (Z.ltb_ge _ _) C2). cbv beta iota.
    destruct (code_val e =? 16) eqn:V16; [| destruct (code_val e =? 17) eqn:V17]; cbv beta iota;
      apply bind_leave; apply bind_leave; apply NEEDBITS_stall; try exact H0;
      try rewrite V16 in C3; try rewrite V17 in C3; exact C3.
Qed.

Lemma codelens_while_stall : forall k w, (is_have (w_s w) <? is_nlen (w_s w) + is_ndist (w_s w)) = true ->
  ir_have (w_r w) = 0 -> cstall (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> codelens_while (S k) w = ALeave w.
Proof.
  intros k w G H0 C. cbn [codelens_while]. unfold abind at 1, gs at 1. cbv beta iota. rewrite G. cbv beta iota.
  apply bind_leave. apply codelens_body_stall; assumption.
Qed.

(** ** The arms *)

End RtBudS.
Ltac scn_red Hs Hm :=
  unfold SCN in Hs; rewrite Hm in Hs;
  cbv beta iota zeta delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
    TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC Z.eqb Pos.eqb orb] in Hs.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac nd Hm := rewrite Hm; apply ne_DONE; reflexivity.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac bi := cbv beta iota delta [negb andb orb].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Arms.
Variable iv : ivariant.
Variable fl : Z.
Variable w : iw.
Hypothesis H0 : ir_have (w_r w) = 0.
Hypothesis HB0 : 0 <= ir_bits (w_r w).
Hypothesis HL0 : 0 <= ir_left (w_r w).
Hypothesis HN0 : 0 <= is_length (w_s w).

Lemma RS_HEAD : is_mode (w_s w) = HEAD -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_HEAD iv w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hw Hb].
  unfold arm_HEAD. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ Hw). bi.
  apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_FLAGS : is_mode (w_s w) = FLAGS -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_FLAGS w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_FLAGS. apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hs] | nd Hm].
Qed.

Lemma RS_TIME : is_mode (w_s w) = TIME -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_TIME w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_TIME. apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hs] | nd Hm].
Qed.

Lemma RS_OS : is_mode (w_s w) = OS -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_OS w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_OS. apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hs] | nd Hm].
Qed.

Lemma RS_EXLEN : is_mode (w_s w) = EXLEN -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_EXLEN w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hf Hb].
  unfold arm_EXLEN. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ Hf). bi.
  apply RSX_lv; [apply bind_leave; apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_EXTRA : is_mode (w_s w) = EXTRA -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_EXTRA w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hf Hl].
  unfold arm_EXTRA. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ Hf). bi.
  apply (RSX_run _ _ w false w); [| apply NPR_refl |].
  - cbv beta iota zeta delta [abind gr gs aret]. rewrite H0.
    replace (0 <? is_length (w_s w)) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z.eqb_refl. rewrite (eqb_false _ _ Hl). reflexivity.
  - cbv beta iota. apply RSX_here. nd Hm.
Qed.

Lemma RS_name_like : forall flag, Z.land (is_flags (w_s w)) flag <> 0 -> name_like flag w = ARun false w.
Proof.
  intros flag Hf. unfold name_like. cbv beta iota zeta delta [abind gr gs aret]. rewrite (eqb_false _ _ Hf). bi.
  rewrite H0. reflexivity.
Qed.

Lemma RS_NAME : is_mode (w_s w) = NAME -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_NAME w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_NAME.
  apply (RSX_run _ _ w false w (RS_name_like 2048 Hs) (NPR_refl w)). cbv beta iota. apply RSX_here. nd Hm.
Qed.

Lemma RS_COMMENT : is_mode (w_s w) = COMMENT -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_COMMENT w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_COMMENT.
  apply (RSX_run _ _ w false w (RS_name_like 4096 Hs) (NPR_refl w)). cbv beta iota. apply RSX_here. nd Hm.
Qed.

Lemma RS_HCRC : is_mode (w_s w) = HCRC -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_HCRC w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hf Hb].
  unfold arm_HCRC. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ Hf). bi.
  apply RSX_lv; [apply bind_leave; apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_DICTID : is_mode (w_s w) = DICTID -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_DICTID iv fl w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_DICTID. apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hs] | nd Hm].
Qed.

Lemma RS_TYPEDO_core : is_last (w_s w) = 0 -> ir_bits (w_r w) < 3 -> is_mode (w_s w) <> DONE ->
  RSX w (arm_TYPEDO iv fl w).
Proof.
  intros Hl Hb Hm. unfold arm_TYPEDO. apply RSX_gs. cbv beta. rewrite Hl, Z.eqb_refl. bi.
  apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hb] | exact Hm].
Qed.

Lemma RS_TYPEDO : is_mode (w_s w) = TYPEDO -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_TYPEDO iv fl w).
Proof. intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hl Hb]. apply RS_TYPEDO_core; [exact Hl | exact Hb | nd Hm]. Qed.

Lemma RS_TYPE : is_mode (w_s w) = TYPE -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_TYPE iv fl w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hl Hb]. unfold arm_TYPE.
  destruct (iv_flush_exits iv && ((fl =? Z_BLOCK) || (fl =? Z_TREES))).
  - apply RSX_here. nd Hm.
  - apply RS_TYPEDO_core; [exact Hl | exact Hb | nd Hm].
Qed.

Lemma bytebits_lt : forall b, 0 <= b < 32 -> wrap32 (b - Z.land b 7) < 32.
Proof.
  intros b Hb. replace 7 with (Z.ones 3) by reflexivity. rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound b (2 ^ 3) ltac:(lia)). pose proof (Z.mod_le b (2 ^ 3) ltac:(lia) ltac:(lia)).
  rewrite wrap32_id by lia. lia.
Qed.

Lemma RS_STORED : is_mode (w_s w) = STORED -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_STORED iv fl w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_STORED. unfold abind at 1. unfold BYTEBITS at 1, ur at 1. cbv beta iota zeta.
  set (w1 := wset_r w _).
  assert (N : NPR w w1) by (unfold NPR; subst w1; cbn; repeat split).
  assert (E : NEEDBITS 32 w1 = ALeave w1).
  { apply NEEDBITS_stall; subst w1; cbn; [exact H0 | apply bytebits_lt; lia]. }
  unfold abind at 1. rewrite E. exists w1. split; [reflexivity | split; [exact N | subst w1; cbn; nd Hm]].
Qed.

Lemma RS_COPY_core : 0 < is_length (w_s w) -> is_mode (w_s w) <> DONE -> RSX w (arm_COPY w).
Proof.
  intros Hl Hm. unfold arm_COPY. apply RSX_gs. cbv beta zeta.
  rewrite (eqb_false (is_length (w_s w)) 0 ltac:(lia)). bi. apply RSX_gr. cbv beta. rewrite H0.
  replace (0 <? is_length (w_s w)) with true by (symmetry; apply Z.ltb_lt; exact Hl).
  replace (ir_left (w_r w) <? 0) with false by (symmetry; apply Z.ltb_ge; exact HL0).
  rewrite Z.eqb_refl. apply RSX_here. exact Hm.
Qed.

Lemma RS_COPY : is_mode (w_s w) = COPY -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_COPY w).
Proof. intros Hm Hs. scn_red Hs Hm. apply RS_COPY_core; [lia | nd Hm]. Qed.

Lemma RS_TABLE : is_mode (w_s w) = TABLE -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_TABLE iv fl w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_TABLE. apply RSX_lv; [apply NEEDBITS_stall; [exact H0 | exact Hs] | nd Hm].
Qed.

Lemma RS_LENLENS : is_mode (w_s w) = LENLENS -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_LENLENS iv fl w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hh Hb]. unfold arm_LENLENS.
  apply RSX_lv; [apply lenlens_while1_stall; [apply Z.ltb_lt; exact Hh | exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_CODELENS : is_mode (w_s w) = CODELENS -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_CODELENS iv fl w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hh C]. unfold arm_CODELENS.
  apply RSX_lv; [apply codelens_while_stall; [apply Z.ltb_lt; exact Hh | exact H0 | exact C] | nd Hm].
Qed.

Lemma RS_LEN_core : dstall (w_s w) (is_lencode (w_s w)) (is_lenbits (w_s w)) lk_len (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  is_mode (w_s w) <> DONE -> RSX w (arm_LEN iv w).
Proof.
  intros D Hm. unfold arm_LEN. apply RSX_gr. cbv beta. rewrite H0.
  replace (6 <=? 0) with false by reflexivity. rewrite Bool.andb_false_r. bi.
  set (w1 := if iv_aux iv then wset_s w (iset_back (w_s w) 0) else w).
  assert (E1 : set_back iv 0 w = ARun tt w1) by (subst w1; unfold set_back, aux; destruct (iv_aux iv); reflexivity).
  assert (N1 : NPR w w1) by (subst w1; destruct (iv_aux iv); [apply NPR_s | apply NPR_refl]).
  apply (RSX_run _ _ w tt w1 E1 N1). cbv beta.
  apply (RS_decode iv (fun s => is_lencode s) (fun s => is_lenbits s) lk_len
           (fun here => negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0))).
  - intros e. reflexivity.
  - subst w1. destruct (iv_aux iv); exact H0.
  - subst w1. destruct (iv_aux iv); exact D.
  - subst w1. destruct (iv_aux iv); exact Hm.
Qed.

Lemma RS_LEN : is_mode (w_s w) = LEN -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_LEN iv w).
Proof. intros Hm Hs. scn_red Hs Hm. apply RS_LEN_core; [exact Hs | nd Hm]. Qed.

Lemma RS_LENEXT : is_mode (w_s w) = LENEXT -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_LENEXT iv w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [He Hb].
  unfold arm_LENEXT. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ He). bi.
  apply RSX_lv; [apply bind_leave; apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_DISTEXT : is_mode (w_s w) = DISTEXT -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_DISTEXT iv w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [He Hb].
  unfold arm_DISTEXT. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ He). bi.
  apply RSX_lv; [apply bind_leave; apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_DIST : is_mode (w_s w) = DIST -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_DIST iv w).
Proof.
  intros Hm Hs. scn_red Hs Hm. unfold arm_DIST.
  apply (RS_decode iv (fun s => is_distcode s) (fun s => is_distbits s) lk_dist
           (fun here => Z.land (code_op here) 240 =? 0)); [intros e; reflexivity | exact H0 | exact Hs | nd Hm].
Qed.

Lemma RS_CHECK : is_mode (w_s w) = CHECK -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_CHECK w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as [Hw Hb].
  unfold arm_CHECK. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ Hw). bi.
  apply RSX_lv; [apply bind_leave; apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

Lemma RS_LENGTH : is_mode (w_s w) = LENGTH -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) ->
  RSX w (arm_LENGTH w).
Proof.
  intros Hm Hs. scn_red Hs Hm. destruct Hs as (Hw & Hf & Hb).
  unfold arm_LENGTH. apply RSX_gs. cbv beta. rewrite (eqb_false _ _ Hw), (eqb_false _ _ Hf). bi.
  apply RSX_lv; [apply bind_leave; apply NEEDBITS_stall; [exact H0 | exact Hb] | nd Hm].
Qed.

End Arms.

(** The arms that first switch the mode (COPY_ -> COPY, LEN_ -> LEN). *)

Lemma RS_COPY_ : forall w, ir_have (w_r w) = 0 -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
  is_mode (w_s w) = COPY_ -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_COPY_ w).
Proof.
  intros w H0 HL0 HN0 Hm Hs. scn_red Hs Hm. unfold arm_COPY_.
  apply (RSX_run _ _ w tt (wset_s w (iset_mode (w_s w) COPY))); [reflexivity | apply NPR_s |]. cbv beta.
  apply RS_COPY_core; cbn; first [exact H0 | exact HL0 | lia | (apply ne_DONE; reflexivity)].
Qed.

Lemma RS_LEN_ : forall iv w, ir_have (w_r w) = 0 -> is_mode (w_s w) = LEN_ ->
  SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (arm_LEN_ iv w).
Proof.
  intros iv w H0 Hm Hs. scn_red Hs Hm. unfold arm_LEN_.
  apply (RSX_run _ _ w tt (wset_s w (iset_mode (w_s w) LEN))); [reflexivity | apply NPR_s |]. cbv beta.
  apply RS_LEN_core; cbn; first [exact H0 | exact Hs | (apply ne_DONE; reflexivity)].
Qed.

(** ** Sweep 2 at the dispatch *)

End RtBudS.
Ltac rs_case M L :=
  let E := fresh "E" in
  match goal with |- context [is_mode ?s =? M] => destruct (is_mode s =? M) eqn:E end;
  cbv beta iota; [apply Z.eqb_eq in E; eapply L; eassumption | ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac rs_none M :=
  let E := fresh "E" in
  match goal with |- context [is_mode ?s =? M] => destruct (is_mode s =? M) eqn:E end;
  cbv beta iota;
  [ exfalso; apply Z.eqb_eq in E;
    match goal with Hs : SCN _ _ _ |- _ => scn_red Hs E; exact Hs end | ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem dispatch_restall : forall iv fl w, ir_have (w_r w) = 0 -> 0 <= ir_bits (w_r w) -> 0 <= ir_left (w_r w) ->
  0 <= is_length (w_s w) -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w)) -> RSX w (dispatch iv fl w).
Proof.
  intros iv fl w H0 HB0 HL0 HN0 Hs. unfold dispatch. apply RSX_gs. cbv beta zeta.
  rs_case HEAD RS_HEAD. rs_case FLAGS RS_FLAGS. rs_case TIME RS_TIME. rs_case OS RS_OS. rs_case EXLEN RS_EXLEN.
  rs_case EXTRA RS_EXTRA. rs_case NAME RS_NAME. rs_case COMMENT RS_COMMENT. rs_case HCRC RS_HCRC.
  rs_case DICTID RS_DICTID. rs_none DICT. rs_case TYPE RS_TYPE. rs_case TYPEDO RS_TYPEDO. rs_case STORED RS_STORED.
  rs_case COPY_ RS_COPY_. rs_case COPY RS_COPY. rs_case TABLE RS_TABLE. rs_case LENLENS RS_LENLENS.
  rs_case CODELENS RS_CODELENS. rs_case LEN_ RS_LEN_. rs_case LEN RS_LEN. rs_case LENEXT RS_LENEXT.
  rs_case DIST RS_DIST. rs_case DISTEXT RS_DISTEXT. rs_none MATCH. rs_none LIT. rs_case CHECK RS_CHECK.
  rs_case LENGTH RS_LENGTH. rs_none DONE. rs_none BAD. rs_none MEM.
  exfalso. unfold SCN in Hs. cbv zeta in Hs.
  repeat match goal with E : (is_mode (w_s w) =? _) = false |- _ => rewrite E in Hs; clear E end.
  cbv beta iota delta [orb] in Hs. exact Hs.
Qed.

End RtBudS.
