(** * R2.ZProg — a leave of the slow machine with ret Z_OK is starved (pc-inflate, 2026-11-03; R2's D, istep_prog)

    [LQ w1]: if the leave keeps ret = Z_OK, then no input is left, or no room is left in an output mode (LIT, MATCH,
    COPY). [prg_dispatch]: every leave of a trip of the slow machine at Z_NO_FLUSH satisfies LQ, from a state with
    0 <= have < 2^32. This is what istep_prog's Z_BUF_ERROR clause needs.

    It reuses        's weakest-precondition kit (R2/ZTrav: Wp, SEB, CL and their rules). Its tactics are Local
    there, so the ones used here are copied. The loop rules are re-proved in a primed form that also reports
    "have = 0" at a leave (a PULLBYTE leaves only with no input), and carries have < 2^32 through the bit loops
    ([SEBP]) for the NAME / COMMENT scans. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  InflateInv InflateInvTbl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZSem ZS2Defs ZS2Defs2 ZS2Defs3 ZS2Defs4 ZS2Defs5 ZTrav ZArmsI.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------- *)
(** *** The kit's tactics (copied from R2/ZTrav, where they are Local)    *)
(* ------------------------------------------------------------------- *)
Local Ltac wnormt t :=
  eval cbn [w_s w_c w_r wset_s wset_c wset_r
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
       icset_adler icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret] in t.

Local Ltac wnorm :=
  lazymatch goal with
  | |- Wp ?Qr ?Ql ?m ?w => let w' := wnormt w in change (Wp Qr Ql m w')
  | _ => idtac
  end.

Local Ltac wred := cbn [w_s w_c w_r wset_s wset_c wset_r
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
       icset_adler icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret scrub CL SEB] in *.

(** SEB plus the have bound. *)
Definition SEBP (w w' : iw) : Prop := SEB w w' /\ (ir_have (w_r w) < 2 ^ 32 -> ir_have (w_r w') < 2 ^ 32).

Lemma SEBP_refl : forall w, SEBP w w.
Proof. intros w. split; [apply SEB_refl | intros H; exact H]. Qed.
Lemma SEBP_trans : forall w1 w2 w3, SEBP w1 w2 -> SEBP w2 w3 -> SEBP w1 w3.
Proof. intros w1 w2 w3 [A1 B1] [A2 B2]. split; [exact (SEB_trans _ _ _ A1 A2) | intros H; exact (B2 (B1 H))]. Qed.

Local Ltac seb_fin w' HS :=
  let s := fresh "s" in let c := fresh "c" in
  let n := fresh "n" in let h := fresh "h" in let p := fresh "p" in let l := fresh "l" in
  let ho := fresh "ho" in let b := fresh "b" in let i := fresh "i" in let o := fresh "o" in let rt := fresh "rt" in
  let HB := fresh "HB" in let HS' := fresh "HS" in
  destruct HS as [HS' HB];
  destruct w' as [s c [n h p l ho b i o rt]];
  let Es := fresh "Es" in let Ec := fresh "Ec" in let Ep := fresh "Ep" in let El := fresh "El" in
  let Ei := fresh "Ei" in let Eo := fresh "Eo" in let Er := fresh "Er" in let Eh := fresh "Eh" in
  let Eh0 := fresh "Eh0" in let Enx := fresh "Enx" in
  destruct HS' as (Es & Ec & Ep & El & Ei & Eo & Er & Eh & Eh0 & Enx);
  cbn [w_s w_c w_r ir_put ir_left ir_in ir_out ir_ret ir_have ir_bits ir_next] in *;
  subst s c p l i o rt; cbv beta; wnorm.
Local Ltac seb_intro := let w' := fresh "w" in let HS := fresh "HS" in intros w' HS; seb_fin w' HS.
Local Ltac seb_intro1 :=
  let w' := fresh "w" in let HS := fresh "HS" in let HN := fresh "HN" in intros w' HS HN; seb_fin w' HS.

Local Ltac wraw_e E :=
  cbv beta iota zeta in E;
  repeat (match type of E with context [match ?x with _ => _ end] =>
            let Hx := fresh "Hx" in destruct x eqn:Hx; cbv beta iota zeta in E end);
  first [ injection E as <- <-; cbv beta; wnorm | discriminate E ].

Local Ltac wraw :=
  apply wp_raw;
  [ let a := fresh "a" in let w1 := fresh "w" in let E := fresh "E" in intros a w1 E; wraw_e E
  | let w1 := fresh "w" in let E := fresh "E" in intros w1 E; wraw_e E ].

Check 4001%nat.

(* ------------------------------------------------------------------- *)
(** *** The primed loop rules                                            *)
(* ------------------------------------------------------------------- *)
Lemma wp_pullP : forall Qr Ql w,
  (forall w', SEBP w w' -> ir_have (w_r w) <> 0 -> Qr tt w') -> (ir_have (w_r w) = 0 -> Ql w) -> Wp Qr Ql PULLBYTE w.
Proof.
  intros Qr Ql w HR HL. unfold PULLBYTE. split.
  - intros a w1. cbv beta zeta. destruct (ir_have (w_r w) =? 0) eqn:Eh; intros E; [discriminate E|].
    injection E as <- <-. apply Z.eqb_neq in Eh. apply HR; [|exact Eh].
    split; [| intros _; cbn [w_r wset_r ir_have]; exact (proj2 (wrap32_range _))].
    unfold SEB. cbn [w_s w_c w_r wset_r ir_put ir_left ir_in ir_out ir_ret ir_have ir_bits ir_next].
    repeat split; try reflexivity.
    all: first [ intros H0; exact (proj1 (wrap32_range _)) | exfalso; apply Eh; assumption | lia ].
  - intros w1. cbv beta zeta. destruct (ir_have (w_r w) =? 0) eqn:Eh; intros E; [|discriminate E].
    injection E as <-. apply HL. apply Z.eqb_eq. exact Eh.
Qed.

Lemma wp_needbits_kP : forall k n Qr Ql w,
  (forall w', SEBP w w' -> (ir_have (w_r w) = 0 -> (0 < k)%nat -> n <= ir_bits (w_r w)) -> Qr tt w') ->
  (forall w', SEBP w w' -> ir_bits (w_r w') < n -> ir_have (w_r w') = 0 -> Ql w') -> Wp Qr Ql (NEEDBITS_k k n) w.
Proof.
  induction k as [|k IH]; intros n Qr Ql w HR HL; cbn [NEEDBITS_k].
  - apply wp_ret. apply HR; [apply SEBP_refl | intros _ H; inversion H].
  - apply wp_bind. apply wp_gr. cbv beta.
    destruct (ir_bits (w_r w) <? n) eqn:Eb.
    + apply wp_bind. apply wp_pullP.
      * intros w' S1 Hh. cbv beta. apply IH.
        -- intros w'' S2 _. apply HR; [eapply SEBP_trans; eassumption | intros H0; contradiction].
        -- intros w'' S2 Hb Hh2. apply HL; [eapply SEBP_trans; eassumption | exact Hb | exact Hh2].
      * intros Hh0. apply HL; [apply SEBP_refl | apply Z.ltb_lt; exact Eb | exact Hh0].
    + apply wp_ret. apply HR; [apply SEBP_refl | intros _ _; apply Z.ltb_ge; exact Eb].
Qed.

Lemma wp_decode_kP : forall k p index need Qr Ql w,
  (forall a w', SEBP w w' -> Qr a w') -> (forall w', SEBP w w' -> ir_have (w_r w') = 0 -> Ql w') ->
  Wp Qr Ql (DECODE_k k p index need) w.
Proof.
  induction k as [|k IH]; intros p index need Qr Ql w HR HL; cbn [DECODE_k]; unfold HOLD.
  - apply wp_bind. apply wp_gr. cbv beta. apply wp_gs. apply HR. apply SEBP_refl.
  - apply wp_bind. apply wp_gr. cbv beta. apply wp_bind. apply wp_gr. cbv beta. apply wp_bind. apply wp_gs. cbv beta.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    + apply wp_ret. apply HR. apply SEBP_refl.
    + apply wp_bind. apply wp_pullP.
      * intros w' S1 _. cbv beta. apply IH.
        -- intros a w'' S2. apply HR. eapply SEBP_trans; eassumption.
        -- intros w'' S2 Hh. apply HL; [eapply SEBP_trans; eassumption | exact Hh].
      * intros Hh. apply HL; [apply SEBP_refl | exact Hh].
Qed.

Check 4002%nat.

(** one step, with the primed rules; a leave of a bit loop leaves "have = 0 ->" in front of the leave goal *)
Local Ltac wstep arm_tac loop_tac :=
  lazymatch goal with
  | |- Wp _ _ (abind _ _) _ => apply wp_bind
  | |- Wp _ _ (aret _) _ => apply wp_ret; cbv beta iota zeta
  | |- Wp _ _ aleave _ => apply wp_leave; cbv beta
  | |- Wp _ _ (areturn _) _ => apply wp_return
  | |- Wp _ _ (gs _) _ => apply wp_gs; cbv beta iota zeta; wnorm
  | |- Wp _ _ (gc _) _ => apply wp_gc; cbv beta iota zeta; wnorm
  | |- Wp _ _ (gr _) _ => apply wp_gr; cbv beta iota zeta; wnorm
  | |- Wp _ _ (us _) _ => apply wp_us; cbv beta iota zeta; wnorm
  | |- Wp _ _ (uc _) _ => apply wp_uc; cbv beta iota zeta; wnorm
  | |- Wp _ _ (ur _) _ => apply wp_ur; cbv beta iota zeta; wnorm
  | |- Wp _ _ (amodify _) _ => apply wp_mod; cbv beta iota zeta; wnorm
  | |- Wp _ _ aget _ => apply wp_aget; cbv beta iota zeta; wnorm
  | |- Wp _ _ PULLBYTE _ => apply wp_pullP; [ seb_intro1 | cbv beta ]
  | |- Wp _ _ (NEEDBITS_k _ _) _ => apply wp_needbits_kP; seb_intro1
  | |- Wp _ _ (DECODE_k _ _ _ _) _ => apply wp_decode_kP; [ let v := fresh "v" in intros v; seb_intro | seb_intro ]
  | |- Wp _ _ (codelens_while _) _ => loop_tac
  | |- Wp _ _ (lenlens_while1 _) _ => loop_tac
  | |- Wp _ _ (lenlens_while2 _) _ => loop_tac
  | |- Wp _ _ (match (if ?c then _ else _) with _ => _ end) _ =>
      let Hc := fresh "Hc" in destruct c eqn:Hc; cbv beta iota zeta
  | |- Wp _ _ (if ?c then _ else _) _ =>
      let Hc := fresh "Hc" in destruct c eqn:Hc; cbv beta iota zeta; try (exfalso; cbn in Hc; discriminate Hc)
  | |- Wp _ _ (match ?x with _ => _ end) _ => let Hx := fresh "Hx" in destruct x eqn:Hx; cbv beta iota zeta
  | |- Wp _ _ (fun _ => _) _ => wraw
  | |- Wp _ _ ?m _ =>
      first [ arm_tac
            | progress unfold NEEDBITS, DECODE1, DECODE2, set_mode, set_msg, go_bad, set_adler_check, BITS, HOLD,
                DROPBITS, INITBITS, BYTEBITS, CRC2, CRC4, crc_input, aux, set_back, add_back, set_lens, lens_repeat,
                name_like, codelens_body
            | fail 1 "wstep: no rule for" m ]
  end.

Local Ltac wsolve arm_tac loop_tac := repeat (wstep arm_tac loop_tac).

Local Ltac have_chain :=
  let H0 := fresh "H0" in intros H0;
  repeat match goal with
         | E : 0 <= ?a -> 0 <= ?h, H : 0 <= ?a |- _ => specialize (E H)
         | E : ?a = 0 -> ?h = 0 /\ _, H : ?a = 0 |- _ => let X := fresh in destruct (E H) as [X _]; clear E
         | E : ?a = 0 -> ?h = 0, H : ?a = 0 |- _ => specialize (E H)
         end; assumption.

Local Ltac cl_close :=
  repeat (match goal with |- context [match ?x with (_, _) => _ end] => destruct x; cbv beta iota end);
  unfold CL, scrub; wred; repeat split; try reflexivity; try assumption; try have_chain;
  try (match goal with |- ir_next _ <= _ => lia end);
  first [ left; reflexivity | right; reflexivity | idtac ].

Check 4003%nat.

(* ------------------------------------------------------------------- *)
(** *** The primed code-length loops: a leave reports have = 0           *)
(* ------------------------------------------------------------------- *)
Lemma wp_codelens_bodyP : forall Qr Ql w,
  (forall a w', CL w w' -> (a = true -> is_mode (w_s w') = is_mode (w_s w)) -> Qr a w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> ir_have (w_r w') = 0 -> Ql w') ->
  Wp Qr Ql codelens_body w.
Proof.
  intros Qr Ql w HR HL. unfold codelens_body. wsolve fail fail.
  all: first [ apply HR | (let Hh0 := fresh "Hh0" in intros Hh0; apply HL) | apply HL ]; cl_close.
  all: first [ intros ?; wred; reflexivity | let E := fresh in intros E; discriminate E ].
Qed.

Lemma wp_codelens_whileP : forall k Qr Ql w,
  (forall w', CL w w' -> Qr tt w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> ir_have (w_r w') = 0 -> Ql w') ->
  Wp Qr Ql (codelens_while k) w.
Proof.
  induction k as [|k IH]; intros Qr Ql w HR HL; cbn [codelens_while].
  - apply wp_ret. apply HR. apply CL_refl.
  - apply wp_bind. apply wp_gs. cbv beta.
    destruct (is_have (w_s w) <? is_nlen (w_s w) + is_ndist (w_s w)).
    + apply wp_bind. apply wp_codelens_bodyP.
      * intros c w' C1 M1. cbv beta. destruct c.
        -- specialize (M1 eq_refl). apply IH.
           ++ intros w'' C2. apply HR. eapply CL_trans; eassumption.
           ++ intros w'' C2 M2 Hh. apply HL; [eapply CL_trans; eassumption | rewrite M2; exact M1 | exact Hh].
        -- apply wp_ret. apply HR. exact C1.
      * intros w' C1 M1 Hh. apply HL; assumption.
    + apply wp_ret. apply HR. apply CL_refl.
Qed.

Lemma wp_lenlens_while1P : forall k Qr Ql w,
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Qr tt w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> ir_have (w_r w') = 0 -> Ql w') ->
  Wp Qr Ql (lenlens_while1 k) w.
Proof.
  induction k as [|k IH]; intros Qr Ql w HR HL; cbn [lenlens_while1].
  - apply wp_ret. apply HR; [apply CL_refl | reflexivity].
  - wsolve fail ltac:(apply IH).
    all: try (let w'' := fresh "w" in let C2 := fresh "C2" in let M2 := fresh "M2" in let Hh := fresh "Hh" in
              intros w'' C2 M2 Hh;
              apply HL; [ eapply CL_trans; [| exact C2] | rewrite M2; wred; reflexivity | exact Hh ]).
    all: try (let w'' := fresh "w" in let C2 := fresh "C2" in let M2 := fresh "M2" in intros w'' C2 M2;
              apply HR; [ eapply CL_trans; [| exact C2] | rewrite M2; wred; reflexivity ]).
    all: first [ apply HR | (let Hh0 := fresh "Hh0" in intros Hh0; apply HL) | apply HL | idtac ]; cl_close.
Qed.

Lemma wp_lenlens_while2P : forall k Qr Ql w,
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Qr tt w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> ir_have (w_r w') = 0 -> Ql w') ->
  Wp Qr Ql (lenlens_while2 k) w.
Proof.
  induction k as [|k IH]; intros Qr Ql w HR HL; cbn [lenlens_while2].
  - apply wp_ret. apply HR; [apply CL_refl | reflexivity].
  - wsolve fail ltac:(apply IH).
    all: try (let w'' := fresh "w" in let C2 := fresh "C2" in let M2 := fresh "M2" in let Hh := fresh "Hh" in
              intros w'' C2 M2 Hh;
              apply HL; [ eapply CL_trans; [| exact C2] | rewrite M2; wred; reflexivity | exact Hh ]).
    all: try (let w'' := fresh "w" in let C2 := fresh "C2" in let M2 := fresh "M2" in intros w'' C2 M2;
              apply HR; [ eapply CL_trans; [| exact C2] | rewrite M2; wred; reflexivity ]).
    all: first [ apply HR | (let Hh0 := fresh "Hh0" in intros Hh0; apply HL) | apply HL | idtac ]; cl_close.
Qed.

Check 4004%nat.

Local Ltac cl_loop :=
  first [ apply wp_codelens_whileP | apply wp_lenlens_while1P | apply wp_lenlens_while2P ];
  let w' := fresh "w" in let HC := fresh "HC" in intros w' HC;
  let HMd := fresh "HMd" in (try intros HMd);
  let L := fresh "L" in let H := fresh "H" in let Mo := fresh "Mo" in let Mg := fresh "Mg" in
  let n := fresh "n" in let h := fresh "h" in let ho := fresh "ho" in let b := fresh "b" in
  let Ew := fresh "Ew" in let EMo := fresh "EMo" in let Ehc := fresh "Ehc" in let Ehz := fresh "Ehz" in
  let Enc := fresh "Enc" in
  destruct (CL_form _ _ HC) as (L & H & Mo & Mg & n & h & ho & b & Ew & [EMo|EMo] & Ehc & Ehz & Enc); clear HC;
  subst w' Mo;
  try (cbn [w_s is_mode iset_mode] in HMd; rewrite HMd);
  cbv beta; wnorm.

Local Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.
Local Ltac call_arm c lem := idtac;
  lazymatch goal with |- Wp _ _ ?m _ => let h := head_of m in tryif constr_eq h c then eapply lem else fail end.

Local Ltac mode_close :=
  first [ reflexivity | assumption | (left; assumption) | (right; reflexivity) | (left; reflexivity)
        | (apply Z.eqb_eq; assumption) | (right; apply Z.eqb_eq; assumption) | (left; apply Z.eqb_eq; assumption) ].

(* ------------------------------------------------------------------- *)
(** *** The leave predicate, arm by arm                                  *)
(* ------------------------------------------------------------------- *)
Definition LQ (w1 : iw) : Prop :=
  ir_ret (w_r w1) = Z_OK ->
  ir_have (w_r w1) = 0
  \/ (ir_left (w_r w1) = 0 /\ (is_mode (w_s w1) = LIT \/ is_mode (w_s w1) = MATCH \/ is_mode (w_s w1) = COPY)).

(** booleans in hypotheses to arithmetic *)
Local Ltac bfacts :=
  repeat match goal with
         | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
         | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
         | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
         | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
         | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
         | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
         | H : negb _ = true |- _ => apply negb_true_iff in H
         | H : negb _ = false |- _ => apply negb_false_iff in H
         end.

(** the have bound for a chained arm's premise *)
Local Ltac hb_close :=
  lazymatch goal with |- 0 <= _ < _ => idtac | |- _ <= _ < _ => idtac end;
  wred;
  repeat match goal with H : ?P -> ?Q, H' : ?P |- _ => specialize (H H') end;
  change (2 ^ 32) with 4294967296 in *;
  first [ lia
        | (match goal with |- context [wrap32 ?e] => pose proof (wrap32_range e); lia end)
        | (match goal with |- ?G => idtac "HBGOAL" G end;
           try (match goal with H : ?T |- _ => idtac "  HYP" H ":" T; fail end); fail) ].

(** the output modes *)
Local Ltac omode :=
  first [ (left; assumption) | (right; left; assumption) | (right; right; assumption)
        | (left; reflexivity) | (right; left; reflexivity) | (right; right; reflexivity) ].

(** a leave *)
Local Ltac lq_close :=
  unfold LQ; wred;
  first
    [ (let Hh := fresh "Hh" in let Hr := fresh "Hr" in intros Hh Hr; left; exact Hh)
    | (let Hr := fresh "Hr" in intros Hr; exfalso; cbv in Hr; discriminate Hr)
    | (let Hr := fresh "Hr" in intros Hr; right; split; [ bfacts; assumption | omode ])
    | (let Hr := fresh "Hr" in intros Hr; left; bfacts; lia)
    | (let Hr := fresh "Hr" in intros Hr; right; split; [ bfacts; lia | omode ])
    | (let Hr := fresh "Hr" in intros Hr;
       repeat match goal with H : context [if ?b then _ else _] |- _ => let E := fresh "E" in destruct b eqn:E end;
       bfacts; first [ (left; lia) | (right; split; [lia | omode]) ])
    | (let Hr := fresh "Hr" in intros Hr; left;
       match goal with Hx : scan_zero ?i ?n ?h = (?c, ?l) |- _ =>
         let SF := fresh "SF" in let SF2 := fresh "SF2" in
         assert (SF : 0 < h < 2 ^ 32) by (bfacts; lia);
         pose proof (scan_facts i n h SF) as SF2; rewrite Hx in SF2; cbn [fst snd] in SF2;
         destruct SF2 as (_ & _ & _ & [L0 | Lc]); [ bfacts; contradiction | rewrite Lc, Z.sub_diag; reflexivity ]
       end)
    | (let Hr := fresh "Hr" in intros Hr;
       repeat match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
       repeat match goal with H : context [if ?b then _ else _] |- _ => let E := fresh "E" in destruct b eqn:E end;
       rewrite ?Z.sub_diag in *; change (wrap32 0) with 0 in *;
       bfacts; first [ (left; reflexivity) | (exfalso; lia) | (left; lia) ])
    | (match goal with |- ?G => idtac "LQGOAL" G end;
       try (match goal with H : ?T |- _ => idtac "  HYP" H ":" T; fail end); fail) ].

Section PrgI.
  Local Notation WQ m w := (Wp (fun _ _ => True) LQ m w).
  Local Notation HB w := (0 <= ir_have (w_r w) < 2 ^ 32).
  Local Ltac side := first [ exact I | mode_close | hb_close | lq_close ].
  Local Ltac go arm := wsolve arm cl_loop; try side.

  Lemma prg_DONE : forall w, is_mode (w_s w) = DONE -> WQ arm_DONE w.
  Proof. intros w HM. unfold arm_DONE. go fail. Qed.
  Lemma prg_LENGTH : forall w, is_mode (w_s w) = LENGTH -> WQ arm_LENGTH w.
  Proof. intros w HM. unfold arm_LENGTH. go ltac:(call_arm arm_DONE prg_DONE). Qed.
  Lemma prg_CHECK : forall w, is_mode (w_s w) = CHECK -> WQ arm_CHECK w.
  Proof. intros w HM. unfold arm_CHECK. go ltac:(call_arm arm_LENGTH prg_LENGTH). Qed.
  Check 4010%nat.
  Lemma prg_LIT : forall w, is_mode (w_s w) = LIT -> WQ arm_LIT w.
  Proof. intros w HM. unfold arm_LIT. go fail. Qed.
  Lemma prg_MATCH : forall w, is_mode (w_s w) = MATCH -> WQ (arm_MATCH ivar_slow) w.
  Proof. intros w HM. unfold arm_MATCH. go fail. Qed.
  Check 4011%nat.
  Lemma prg_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> WQ (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM. unfold arm_DISTEXT. go ltac:(call_arm arm_MATCH prg_MATCH). Qed.
  Lemma prg_DIST : forall w, is_mode (w_s w) = DIST -> WQ (arm_DIST ivar_slow) w.
  Proof. intros w HM. unfold arm_DIST. go ltac:(call_arm arm_DISTEXT prg_DISTEXT). Qed.
  Lemma prg_LENEXT : forall w, is_mode (w_s w) = LENEXT -> WQ (arm_LENEXT ivar_slow) w.
  Proof. intros w HM. unfold arm_LENEXT. go ltac:(call_arm arm_DIST prg_DIST). Qed.
  Lemma prg_LEN : forall w, is_mode (w_s w) = LEN -> WQ (arm_LEN ivar_slow) w.
  Proof. intros w HM. unfold arm_LEN. go ltac:(call_arm arm_LENEXT prg_LENEXT). Qed.
  Lemma prg_LEN_ : forall w, is_mode (w_s w) = LEN_ -> WQ (arm_LEN_ ivar_slow) w.
  Proof. intros w HM. unfold arm_LEN_. go ltac:(call_arm arm_LEN prg_LEN). Qed.
  Check 4012%nat.
  Lemma prg_CODELENS : forall w, is_mode (w_s w) = CODELENS -> WQ (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_CODELENS. go ltac:(call_arm arm_LEN_ prg_LEN_). Qed.
  Lemma prg_LENLENS : forall w, is_mode (w_s w) = LENLENS -> WQ (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_LENLENS. go ltac:(call_arm arm_CODELENS prg_CODELENS). Qed.
  Lemma prg_TABLE : forall w, is_mode (w_s w) = TABLE -> WQ (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_TABLE. go ltac:(call_arm arm_LENLENS prg_LENLENS). Qed.
  Check 4013%nat.
  Lemma prg_COPY : forall w, is_mode (w_s w) = COPY -> WQ arm_COPY w.
  Proof. intros w HM. unfold arm_COPY. go fail. Qed.
  Lemma prg_COPY_ : forall w, is_mode (w_s w) = COPY_ -> WQ arm_COPY_ w.
  Proof. intros w HM. unfold arm_COPY_. go ltac:(call_arm arm_COPY prg_COPY). Qed.
  Lemma prg_STORED : forall w, is_mode (w_s w) = STORED -> WQ (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_STORED. go ltac:(call_arm arm_COPY_ prg_COPY_). Qed.
  Lemma prg_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO ->
    WQ (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_TYPEDO. go fail. Qed.
  Lemma prg_TYPE : forall w, is_mode (w_s w) = TYPE -> WQ (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_TYPE. go ltac:(call_arm arm_TYPEDO prg_TYPEDO). Qed.
  Lemma prg_DICT : forall w, is_mode (w_s w) = DICT -> WQ (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_DICT. go ltac:(call_arm arm_TYPE prg_TYPE). Qed.
  Lemma prg_DICTID : forall w, is_mode (w_s w) = DICTID -> WQ (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM. unfold arm_DICTID. go ltac:(call_arm arm_DICT prg_DICT). Qed.
  Check 4014%nat.
  Lemma prg_HCRC : forall w, is_mode (w_s w) = HCRC -> HB w -> WQ arm_HCRC w.
  Proof. intros w HM [HH0 HH1]. unfold arm_HCRC. go fail. Qed.
  Lemma prg_COMMENT : forall w, is_mode (w_s w) = COMMENT -> HB w -> WQ arm_COMMENT w.
  Proof. intros w HM [HH0 HH1]. unfold arm_COMMENT. go ltac:(call_arm arm_HCRC prg_HCRC). Qed.
  Lemma prg_NAME : forall w, is_mode (w_s w) = NAME -> HB w -> WQ arm_NAME w.
  Proof. intros w HM [HH0 HH1]. unfold arm_NAME. go ltac:(call_arm arm_COMMENT prg_COMMENT). Qed.
  Lemma prg_EXTRA : forall w, is_mode (w_s w) = EXTRA -> HB w -> WQ arm_EXTRA w.
  Proof. intros w HM [HH0 HH1]. unfold arm_EXTRA. go ltac:(call_arm arm_NAME prg_NAME). Qed.
  Lemma prg_EXLEN : forall w, is_mode (w_s w) = EXLEN -> HB w -> WQ arm_EXLEN w.
  Proof. intros w HM [HH0 HH1]. unfold arm_EXLEN. go ltac:(call_arm arm_EXTRA prg_EXTRA). Qed.
  Lemma prg_OS : forall w, is_mode (w_s w) = OS -> HB w -> WQ arm_OS w.
  Proof. intros w HM [HH0 HH1]. unfold arm_OS. go ltac:(call_arm arm_EXLEN prg_EXLEN). Qed.
  Lemma prg_TIME : forall w, is_mode (w_s w) = TIME -> HB w -> WQ arm_TIME w.
  Proof. intros w HM [HH0 HH1]. unfold arm_TIME. go ltac:(call_arm arm_OS prg_OS). Qed.
  Lemma prg_FLAGS : forall w, is_mode (w_s w) = FLAGS -> HB w -> WQ arm_FLAGS w.
  Proof. intros w HM [HH0 HH1]. unfold arm_FLAGS. go ltac:(call_arm arm_TIME prg_TIME). Qed.
  Lemma prg_HEAD : forall w, is_mode (w_s w) = HEAD -> HB w -> WQ (arm_HEAD ivar_slow) w.
  Proof. intros w HM [HH0 HH1]. unfold arm_HEAD. go fail. Qed.
  Check 4015%nat.

  Lemma prg_dispatch : forall w, HB w -> WQ (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w [HH0 HH1]. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go ltac:(first [ call_arm arm_DONE prg_DONE
                   | call_arm arm_LENGTH prg_LENGTH
                   | call_arm arm_CHECK prg_CHECK
                   | call_arm arm_LIT prg_LIT
                   | call_arm arm_MATCH prg_MATCH
                   | call_arm arm_DISTEXT prg_DISTEXT
                   | call_arm arm_DIST prg_DIST
                   | call_arm arm_LENEXT prg_LENEXT
                   | call_arm arm_LEN prg_LEN
                   | call_arm arm_LEN_ prg_LEN_
                   | call_arm arm_CODELENS prg_CODELENS
                   | call_arm arm_LENLENS prg_LENLENS
                   | call_arm arm_TABLE prg_TABLE
                   | call_arm arm_COPY prg_COPY
                   | call_arm arm_COPY_ prg_COPY_
                   | call_arm arm_STORED prg_STORED
                   | call_arm arm_TYPEDO prg_TYPEDO
                   | call_arm arm_TYPE prg_TYPE
                   | call_arm arm_DICT prg_DICT
                   | call_arm arm_DICTID prg_DICTID
                   | call_arm arm_HCRC prg_HCRC
                   | call_arm arm_COMMENT prg_COMMENT
                   | call_arm arm_NAME prg_NAME
                   | call_arm arm_EXTRA prg_EXTRA
                   | call_arm arm_EXLEN prg_EXLEN
                   | call_arm arm_OS prg_OS
                   | call_arm arm_TIME prg_TIME
                   | call_arm arm_FLAGS prg_FLAGS
                   | call_arm arm_HEAD prg_HEAD ]).
  Qed.
End PrgI.

(** A leave of a trip of the slow machine with ret Z_OK is starved: no input left, or no room left in LIT / MATCH /
    COPY. *)
Theorem prg_leave : forall w w1, 0 <= ir_have (w_r w) < 2 ^ 32 ->
  dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> LQ w1.
Proof. intros w w1 H E. exact (proj2 (prg_dispatch w H) w1 E). Qed.

Check 4005%nat.

(* ------------------------------------------------------------------- *)
(** *** The out register: only CHECK resets it, and then the mode is      *)
(**     LENGTH, DONE or BAD for the rest of the call                       *)
(* ------------------------------------------------------------------- *)
Definition OI (NO : Z) (w : iw) : Prop :=
  ir_out (w_r w) = NO \/ is_mode (w_s w) = LENGTH \/ is_mode (w_s w) = DONE \/ is_mode (w_s w) = BAD.

Local Ltac oi_close :=
  unfold OI; wred;
  first [ (left; assumption) | (left; reflexivity)
        | (right; left; first [reflexivity | assumption])
        | (right; right; left; first [reflexivity | assumption])
        | (right; right; right; first [reflexivity | assumption])
        | (match goal with |- ?G => idtac "OIGOAL" G end;
           try (match goal with H : ?T |- _ => idtac "  HYP" H ":" T; fail end); fail) ].

Section OutI.
  Variable NO : Z.
  Local Notation WO m w := (Wp (fun _ w1 => OI NO w1) (OI NO) m w).
  Local Ltac side := first [ mode_close | oi_close ].
  Local Ltac go arm := wsolve arm cl_loop; try side.
  (** an arm other than LENGTH / DONE / BAD: the out register is NO *)
  Local Ltac pre w HM HO :=
    let HO' := fresh "HO'" in let H := fresh "H" in
    assert (HO' : ir_out (w_r w) = NO)
      by (destruct HO as [H|[H|[H|H]]]; [exact H | | |]; exfalso;
          first [ rewrite HM in H | (let HM' := fresh in destruct HM as [HM'|HM']; rewrite HM' in H) ];
          cbv in H; discriminate H).

  Lemma oi_DONE : forall w, is_mode (w_s w) = DONE -> OI NO w -> WO arm_DONE w.
  Proof. intros w HM HO. unfold arm_DONE. go fail. Qed.
  Lemma oi_LENGTH : forall w, is_mode (w_s w) = LENGTH -> OI NO w -> WO arm_LENGTH w.
  Proof. intros w HM HO. unfold arm_LENGTH. go ltac:(call_arm arm_DONE oi_DONE). Qed.
  Lemma oi_CHECK : forall w, is_mode (w_s w) = CHECK -> OI NO w -> WO arm_CHECK w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_CHECK. go ltac:(call_arm arm_LENGTH oi_LENGTH). Qed.
  Check 4020%nat.
  Lemma oi_LIT : forall w, is_mode (w_s w) = LIT -> OI NO w -> WO arm_LIT w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LIT. go fail. Qed.
  Lemma oi_MATCH : forall w, is_mode (w_s w) = MATCH -> OI NO w -> WO (arm_MATCH ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_MATCH. go fail. Qed.
  Lemma oi_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> OI NO w -> WO (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DISTEXT. go ltac:(call_arm arm_MATCH oi_MATCH). Qed.
  Lemma oi_DIST : forall w, is_mode (w_s w) = DIST -> OI NO w -> WO (arm_DIST ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DIST. go ltac:(call_arm arm_DISTEXT oi_DISTEXT). Qed.
  Lemma oi_LENEXT : forall w, is_mode (w_s w) = LENEXT -> OI NO w -> WO (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LENEXT. go ltac:(call_arm arm_DIST oi_DIST). Qed.
  Lemma oi_LEN : forall w, is_mode (w_s w) = LEN -> OI NO w -> WO (arm_LEN ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LEN. go ltac:(call_arm arm_LENEXT oi_LENEXT). Qed.
  Lemma oi_LEN_ : forall w, is_mode (w_s w) = LEN_ -> OI NO w -> WO (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LEN_. go ltac:(call_arm arm_LEN oi_LEN). Qed.
  Check 4021%nat.
  Lemma oi_CODELENS : forall w, is_mode (w_s w) = CODELENS -> OI NO w -> WO (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_CODELENS. go ltac:(call_arm arm_LEN_ oi_LEN_). Qed.
  Lemma oi_LENLENS : forall w, is_mode (w_s w) = LENLENS -> OI NO w -> WO (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LENLENS. go ltac:(call_arm arm_CODELENS oi_CODELENS). Qed.
  Lemma oi_TABLE : forall w, is_mode (w_s w) = TABLE -> OI NO w -> WO (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TABLE. go ltac:(call_arm arm_LENLENS oi_LENLENS). Qed.
  Lemma oi_COPY : forall w, is_mode (w_s w) = COPY -> OI NO w -> WO arm_COPY w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_COPY. go fail. Qed.
  Lemma oi_COPY_ : forall w, is_mode (w_s w) = COPY_ -> OI NO w -> WO arm_COPY_ w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_COPY_. go ltac:(call_arm arm_COPY oi_COPY). Qed.
  Lemma oi_STORED : forall w, is_mode (w_s w) = STORED -> OI NO w -> WO (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_STORED. go ltac:(call_arm arm_COPY_ oi_COPY_). Qed.
  Lemma oi_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> OI NO w ->
    WO (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TYPEDO. go fail. Qed.
  Lemma oi_TYPE : forall w, is_mode (w_s w) = TYPE -> OI NO w -> WO (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TYPE. go ltac:(call_arm arm_TYPEDO oi_TYPEDO). Qed.
  Lemma oi_DICT : forall w, is_mode (w_s w) = DICT -> OI NO w -> WO (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DICT. go ltac:(call_arm arm_TYPE oi_TYPE). Qed.
  Lemma oi_DICTID : forall w, is_mode (w_s w) = DICTID -> OI NO w -> WO (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DICTID. go ltac:(call_arm arm_DICT oi_DICT). Qed.
  Check 4022%nat.
  Lemma oi_HCRC : forall w, is_mode (w_s w) = HCRC -> OI NO w -> WO arm_HCRC w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_HCRC. go fail. Qed.
  Lemma oi_COMMENT : forall w, is_mode (w_s w) = COMMENT -> OI NO w -> WO arm_COMMENT w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_COMMENT. go ltac:(call_arm arm_HCRC oi_HCRC). Qed.
  Lemma oi_NAME : forall w, is_mode (w_s w) = NAME -> OI NO w -> WO arm_NAME w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_NAME. go ltac:(call_arm arm_COMMENT oi_COMMENT). Qed.
  Lemma oi_EXTRA : forall w, is_mode (w_s w) = EXTRA -> OI NO w -> WO arm_EXTRA w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_EXTRA. go ltac:(call_arm arm_NAME oi_NAME). Qed.
  Lemma oi_EXLEN : forall w, is_mode (w_s w) = EXLEN -> OI NO w -> WO arm_EXLEN w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_EXLEN. go ltac:(call_arm arm_EXTRA oi_EXTRA). Qed.
  Lemma oi_OS : forall w, is_mode (w_s w) = OS -> OI NO w -> WO arm_OS w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_OS. go ltac:(call_arm arm_EXLEN oi_EXLEN). Qed.
  Lemma oi_TIME : forall w, is_mode (w_s w) = TIME -> OI NO w -> WO arm_TIME w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TIME. go ltac:(call_arm arm_OS oi_OS). Qed.
  Lemma oi_FLAGS : forall w, is_mode (w_s w) = FLAGS -> OI NO w -> WO arm_FLAGS w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_FLAGS. go ltac:(call_arm arm_TIME oi_TIME). Qed.
  Lemma oi_HEAD : forall w, is_mode (w_s w) = HEAD -> OI NO w -> WO (arm_HEAD ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_HEAD. go fail. Qed.
  Check 4023%nat.

  Lemma oi_dispatch : forall w, OI NO w -> WO (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HO. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go ltac:(first [ call_arm arm_DONE oi_DONE
                   | call_arm arm_LENGTH oi_LENGTH
                   | call_arm arm_CHECK oi_CHECK
                   | call_arm arm_LIT oi_LIT
                   | call_arm arm_MATCH oi_MATCH
                   | call_arm arm_DISTEXT oi_DISTEXT
                   | call_arm arm_DIST oi_DIST
                   | call_arm arm_LENEXT oi_LENEXT
                   | call_arm arm_LEN oi_LEN
                   | call_arm arm_LEN_ oi_LEN_
                   | call_arm arm_CODELENS oi_CODELENS
                   | call_arm arm_LENLENS oi_LENLENS
                   | call_arm arm_TABLE oi_TABLE
                   | call_arm arm_COPY oi_COPY
                   | call_arm arm_COPY_ oi_COPY_
                   | call_arm arm_STORED oi_STORED
                   | call_arm arm_TYPEDO oi_TYPEDO
                   | call_arm arm_TYPE oi_TYPE
                   | call_arm arm_DICT oi_DICT
                   | call_arm arm_DICTID oi_DICTID
                   | call_arm arm_HCRC oi_HCRC
                   | call_arm arm_COMMENT oi_COMMENT
                   | call_arm arm_NAME oi_NAME
                   | call_arm arm_EXTRA oi_EXTRA
                   | call_arm arm_EXLEN oi_EXLEN
                   | call_arm arm_OS oi_OS
                   | call_arm arm_TIME oi_TIME
                   | call_arm arm_FLAGS oi_FLAGS
                   | call_arm arm_HEAD oi_HEAD ]).
  Qed.
End OutI.

(** OI along the slow machine's trips. *)
Theorem oi_steps : forall NO w v, Steps ivar_slow Z_NO_FLUSH w v -> OI NO w -> OI NO v.
Proof.
  intros NO w v H. induction H as [w | w u v Ed _ IH]; intros HO; [exact HO|].
  apply IH. exact (proj1 (oi_dispatch NO w HO) tt u Ed).
Qed.

Theorem oi_leave : forall NO w w1, OI NO w -> dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> OI NO w1.
Proof. intros NO w w1 HO E. exact (proj2 (oi_dispatch NO w HO) w1 E). Qed.

Check 4006%nat.

(* ------------------------------------------------------------------- *)
(** *** The ret register: Z_OK, Z_STREAM_END or Z_DATA_ERROR, or the mode *)
(**     is BAD (an inflate_table code, about to become Z_DATA_ERROR); a     *)
(**     leave always has one of the three                                  *)
(* ------------------------------------------------------------------- *)
Definition RL (w : iw) : Prop :=
  ir_ret (w_r w) = Z_OK \/ ir_ret (w_r w) = Z_STREAM_END \/ ir_ret (w_r w) = Z_DATA_ERROR.
Definition RV (w : iw) : Prop := RL w \/ is_mode (w_s w) = BAD.

Local Ltac rv_close :=
  first
    [ (unfold RV, RL; wred;
       first [ (left; left; assumption) | (left; left; reflexivity) | (left; right; left; first [reflexivity | assumption])
             | (left; right; right; first [reflexivity | assumption]) | (right; first [reflexivity | assumption])
             | (left; left; bfacts; assumption) ])
    | (unfold RL; wred;
       first [ (left; assumption) | (left; reflexivity) | (right; left; first [reflexivity | assumption])
             | (right; right; first [reflexivity | assumption]) | (left; bfacts; assumption) ])
    | (unfold RV, RL in *; wred; assumption)
    | (match goal with |- ?G => idtac "RVGOAL" G end;
       try (match goal with H : ?T |- _ => idtac "  HYP" H ":" T; fail end); fail) ].

Section RetV.
  Local Notation WR m w := (Wp (fun _ w1 => RV w1) RL m w).
  Local Ltac side := first [ mode_close | rv_close ].
  Local Ltac go arm := wsolve arm cl_loop; try side.
  (** an arm other than BAD: the ret register is one of the three *)
  Local Ltac pre w HM HO :=
    let HO' := fresh "HO'" in let H := fresh "H" in
    assert (HO' : RL w)
      by (destruct HO as [H|H]; [exact H|]; exfalso;
          first [ rewrite HM in H | (let HM' := fresh in destruct HM as [HM'|HM']; rewrite HM' in H) ];
          cbv in H; discriminate H);
    let H1 := fresh "HR" in destruct HO' as [H1|[H1|H1]].

  Lemma rv_DONE : forall w, is_mode (w_s w) = DONE -> RV w -> WR arm_DONE w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DONE; go fail. Qed.
  Lemma rv_LENGTH : forall w, is_mode (w_s w) = LENGTH -> RV w -> WR arm_LENGTH w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LENGTH; go ltac:(call_arm arm_DONE rv_DONE). Qed.
  Lemma rv_CHECK : forall w, is_mode (w_s w) = CHECK -> RV w -> WR arm_CHECK w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_CHECK; go ltac:(call_arm arm_LENGTH rv_LENGTH). Qed.
  Check 4030%nat.
  Lemma rv_LIT : forall w, is_mode (w_s w) = LIT -> RV w -> WR arm_LIT w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LIT; go fail. Qed.
  Lemma rv_MATCH : forall w, is_mode (w_s w) = MATCH -> RV w -> WR (arm_MATCH ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_MATCH; go fail. Qed.
  Lemma rv_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> RV w -> WR (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DISTEXT; go ltac:(call_arm arm_MATCH rv_MATCH). Qed.
  Lemma rv_DIST : forall w, is_mode (w_s w) = DIST -> RV w -> WR (arm_DIST ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DIST; go ltac:(call_arm arm_DISTEXT rv_DISTEXT). Qed.
  Lemma rv_LENEXT : forall w, is_mode (w_s w) = LENEXT -> RV w -> WR (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LENEXT; go ltac:(call_arm arm_DIST rv_DIST). Qed.
  Lemma rv_LEN : forall w, is_mode (w_s w) = LEN -> RV w -> WR (arm_LEN ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LEN; go ltac:(call_arm arm_LENEXT rv_LENEXT). Qed.
  Lemma rv_LEN_ : forall w, is_mode (w_s w) = LEN_ -> RV w -> WR (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LEN_; go ltac:(call_arm arm_LEN rv_LEN). Qed.
  Check 4031%nat.
  Lemma rv_CODELENS : forall w, is_mode (w_s w) = CODELENS -> RV w -> WR (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_CODELENS; go ltac:(call_arm arm_LEN_ rv_LEN_). Qed.
  Lemma rv_LENLENS : forall w, is_mode (w_s w) = LENLENS -> RV w -> WR (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_LENLENS; go ltac:(call_arm arm_CODELENS rv_CODELENS). Qed.
  Lemma rv_TABLE : forall w, is_mode (w_s w) = TABLE -> RV w -> WR (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TABLE; go ltac:(call_arm arm_LENLENS rv_LENLENS). Qed.
  Lemma rv_COPY : forall w, is_mode (w_s w) = COPY -> RV w -> WR arm_COPY w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_COPY; go fail. Qed.
  Lemma rv_COPY_ : forall w, is_mode (w_s w) = COPY_ -> RV w -> WR arm_COPY_ w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_COPY_; go ltac:(call_arm arm_COPY rv_COPY). Qed.
  Lemma rv_STORED : forall w, is_mode (w_s w) = STORED -> RV w -> WR (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_STORED; go ltac:(call_arm arm_COPY_ rv_COPY_). Qed.
  Lemma rv_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> RV w ->
    WR (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TYPEDO; go fail. Qed.
  Lemma rv_TYPE : forall w, is_mode (w_s w) = TYPE -> RV w -> WR (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TYPE; go ltac:(call_arm arm_TYPEDO rv_TYPEDO). Qed.
  Lemma rv_DICT : forall w, is_mode (w_s w) = DICT -> RV w -> WR (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DICT; go ltac:(call_arm arm_TYPE rv_TYPE). Qed.
  Lemma rv_DICTID : forall w, is_mode (w_s w) = DICTID -> RV w -> WR (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_DICTID; go ltac:(call_arm arm_DICT rv_DICT). Qed.
  Check 4032%nat.
  Lemma rv_HCRC : forall w, is_mode (w_s w) = HCRC -> RV w -> WR arm_HCRC w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_HCRC; go fail. Qed.
  Lemma rv_COMMENT : forall w, is_mode (w_s w) = COMMENT -> RV w -> WR arm_COMMENT w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_COMMENT; go ltac:(call_arm arm_HCRC rv_HCRC). Qed.
  Lemma rv_NAME : forall w, is_mode (w_s w) = NAME -> RV w -> WR arm_NAME w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_NAME; go ltac:(call_arm arm_COMMENT rv_COMMENT). Qed.
  Lemma rv_EXTRA : forall w, is_mode (w_s w) = EXTRA -> RV w -> WR arm_EXTRA w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_EXTRA; go ltac:(call_arm arm_NAME rv_NAME). Qed.
  Lemma rv_EXLEN : forall w, is_mode (w_s w) = EXLEN -> RV w -> WR arm_EXLEN w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_EXLEN; go ltac:(call_arm arm_EXTRA rv_EXTRA). Qed.
  Lemma rv_OS : forall w, is_mode (w_s w) = OS -> RV w -> WR arm_OS w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_OS; go ltac:(call_arm arm_EXLEN rv_EXLEN). Qed.
  Lemma rv_TIME : forall w, is_mode (w_s w) = TIME -> RV w -> WR arm_TIME w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_TIME; go ltac:(call_arm arm_OS rv_OS). Qed.
  Lemma rv_FLAGS : forall w, is_mode (w_s w) = FLAGS -> RV w -> WR arm_FLAGS w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_FLAGS; go ltac:(call_arm arm_TIME rv_TIME). Qed.
  Lemma rv_HEAD : forall w, is_mode (w_s w) = HEAD -> RV w -> WR (arm_HEAD ivar_slow) w.
  Proof. intros w HM HO. pre w HM HO; unfold arm_HEAD; go fail. Qed.
  Check 4033%nat.

  Lemma rv_dispatch : forall w, RV w -> WR (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HO. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go ltac:(first [ call_arm arm_DONE rv_DONE
                   | call_arm arm_LENGTH rv_LENGTH
                   | call_arm arm_CHECK rv_CHECK
                   | call_arm arm_LIT rv_LIT
                   | call_arm arm_MATCH rv_MATCH
                   | call_arm arm_DISTEXT rv_DISTEXT
                   | call_arm arm_DIST rv_DIST
                   | call_arm arm_LENEXT rv_LENEXT
                   | call_arm arm_LEN rv_LEN
                   | call_arm arm_LEN_ rv_LEN_
                   | call_arm arm_CODELENS rv_CODELENS
                   | call_arm arm_LENLENS rv_LENLENS
                   | call_arm arm_TABLE rv_TABLE
                   | call_arm arm_COPY rv_COPY
                   | call_arm arm_COPY_ rv_COPY_
                   | call_arm arm_STORED rv_STORED
                   | call_arm arm_TYPEDO rv_TYPEDO
                   | call_arm arm_TYPE rv_TYPE
                   | call_arm arm_DICT rv_DICT
                   | call_arm arm_DICTID rv_DICTID
                   | call_arm arm_HCRC rv_HCRC
                   | call_arm arm_COMMENT rv_COMMENT
                   | call_arm arm_NAME rv_NAME
                   | call_arm arm_EXTRA rv_EXTRA
                   | call_arm arm_EXLEN rv_EXLEN
                   | call_arm arm_OS rv_OS
                   | call_arm arm_TIME rv_TIME
                   | call_arm arm_FLAGS rv_FLAGS
                   | call_arm arm_HEAD rv_HEAD ]).
  Qed.
End RetV.

Theorem rv_steps : forall w v, Steps ivar_slow Z_NO_FLUSH w v -> RV w -> RV v.
Proof.
  intros w v H. induction H as [w | w u v Ed _ IH]; intros HO; [exact HO|].
  apply IH. exact (proj1 (rv_dispatch w HO) tt u Ed).
Qed.

Theorem rv_leave : forall w w1, RV w -> dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> RL w1.
Proof. intros w w1 HO E. exact (proj2 (rv_dispatch w HO) w1 E). Qed.

Check 4007%nat.
