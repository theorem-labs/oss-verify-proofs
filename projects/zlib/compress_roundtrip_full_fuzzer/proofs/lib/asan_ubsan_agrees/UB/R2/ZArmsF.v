(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsF — the chunk-relaxed property under a state condition, and the MATCH chain (pc-inflate,           ;
      Z1's S2)

    - [MonoCP P dsp m]: [MonoC dsp m] for the smaller states that satisfy [P].
    - [MonoCP_bind]: a [MonoA] head with a postcondition [Q] on the smaller run, then [MonoCP (Q a)] tails.
    - [Keeps m]: [m] keeps [match_rng] (the ranges MATCH needs) on every [ARun].
    - [monoa] / [keeps]: tactics that close [MonoA] / [Keeps] goals built from the primitives.
    - [MonoCP_DISTEXT], [MonoCP_DIST], [MonoCP_LENEXT], [MonoCP_LENs]: the arms that run into MATCH within one trip,
      under [match_rng] at the start (the slow machine for LEN). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition MonoCP (P : iw -> Prop) (dsp m : AM unit) : Prop := forall dI dO V u, More dI dO V u -> P V ->
  (forall V1, m V = ARun tt V1 -> exists u1', m u = ARun tt u1'
     /\ exists u1, More dI dO V1 u1 /\ (u1 = u1' \/ dsp u1 = ARun tt u1'))
  /\ (forall rc V1, m V = ARet rc V1 -> exists u1, m u = ARet rc u1 /\ More dI dO V1 u1)
  /\ (forall V1, m V = ALeave V1 -> (exists u1, m u = ALeave u1 /\ More dI dO V1 u1) \/ Starved V1).

Lemma MonoCP_MonoC : forall P dsp m, MonoC dsp m -> MonoCP P dsp m.
Proof. intros P dsp m H dI dO V u M _. exact (H dI dO V u M). Qed.

Lemma MonoCP_MonoA : forall P dsp m, MonoA m -> MonoCP P dsp m.
Proof. intros P dsp m H. apply MonoCP_MonoC, MonoA_MonoC, H. Qed.

Lemma MonoCP_weak : forall (P P' : iw -> Prop) dsp m, (forall V, P' V -> P V) -> MonoCP P dsp m -> MonoCP P' dsp m.
Proof. intros P P' dsp m W H dI dO V u M HP. exact (H dI dO V u M (W V HP)). Qed.

Lemma MonoCP_if : forall P dsp (b : bool) (m1 m2 : AM unit), MonoCP P dsp m1 -> MonoCP P dsp m2 ->
  MonoCP P dsp (if b then m1 else m2).
Proof. intros P dsp b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma MonoCP_bind : forall {A} (P : iw -> Prop) (Q : A -> iw -> Prop) dsp (m : AM A) (f : A -> AM unit),
  MonoA m -> (forall V a V1, P V -> m V = ARun a V1 -> Q a V1) -> (forall a, MonoCP (Q a) dsp (f a)) ->
  MonoCP P dsp (abind m f).
Proof.
  intros A P Q dsp m f Hm HQ Hf dI dO V u M HP. unfold abind.
  destruct (Hm dI dO V u M) as (R1 & R2 & R3).
  split; [|split].
  - intros V2 E. destruct (m V) as [a V1 | V1 | rc V1] eqn:Em; try discriminate E.
    destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
    exact (proj1 (Hf a dI dO V1 u1 M1 (HQ V a V1 HP Em)) V2 E).
  - intros rc V2 E. destruct (m V) as [a V1 | V1 | rc1 V1] eqn:Em; try discriminate E.
    + destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
      exact (proj1 (proj2 (Hf a dI dO V1 u1 M1 (HQ V a V1 HP Em))) rc V2 E).
    + injection E as -> ->. destruct (R2 rc V2 eq_refl) as (u1 & Eu & M1). rewrite Eu.
      exists u1. split; [reflexivity | exact M1].
  - intros V2 E. destruct (m V) as [a V1 | V1 | rc1 V1] eqn:Em; try discriminate E.
    + destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
      exact (proj2 (proj2 (Hf a dI dO V1 u1 M1 (HQ V a V1 HP Em))) V2 E).
    + injection E as ->. destruct (R3 V2 eq_refl) as [(u1 & Eu & M1) | S]; [left | right; exact S].
      rewrite Eu. exists u1. split; [reflexivity | exact M1].
Qed.

(** ** [MonoA] by composition *)

(** Syntactic guards everywhere: [apply] alone would unfold an arm to match [abind] and walk into it. *)
Ltac monoa_step :=
  match goal with
  | |- MonoA (NEEDBITS _) => apply MonoA_NEEDBITS
  | |- MonoA (BITS _) => apply MonoA_BITS
  | |- MonoA (DROPBITS _) => apply MonoA_DROPBITS
  | |- MonoA INITBITS => apply MonoA_INITBITS
  | |- MonoA BYTEBITS => apply MonoA_BYTEBITS
  | |- MonoA HOLD => apply MonoA_HOLD
  | |- MonoA (gr ir_bits) => apply MonoA_bits
  | |- MonoA PULLBYTE => apply MonoA_PULLBYTE
  | |- MonoA (DECODE1 _ _) => apply MonoA_DECODE1
  | |- MonoA (DECODE2 _ _) => apply MonoA_DECODE2
  | |- MonoA (set_mode _) => apply MonoA_set_mode
  | |- MonoA (set_msg _) => apply MonoA_set_msg
  | |- MonoA (go_bad _) => apply MonoA_go_bad
  | |- MonoA (set_adler_check _) => apply MonoA_set_adler_check
  | |- MonoA (ur (fun r => irset_ret r _)) => apply MonoA_set_ret
  | |- MonoA arm_LIT => apply MonoA_LIT
  | |- MonoA (aret _) => apply MonoA_ret
  | |- MonoA aleave => apply MonoA_leave
  | |- MonoA (areturn _) => apply MonoA_return
  | |- MonoA (gs _) => apply MonoA_gs
  | |- MonoA (us _) => apply MonoA_us
  | |- MonoA (if _ then _ else _) => apply MonoA_if
  | |- MonoA (match ?x with pair _ _ => _ end) => destruct x
  | |- MonoA (match ?x with Some _ => _ | None => _ end) => destruct x
  | |- MonoA (abind _ _) => apply MonoA_bind; [| intros ?]
  | |- MonoA (aux _ _) => unfold aux
  | |- MonoA (set_back _ _) => unfold set_back
  | |- MonoA (add_back _ _) => unfold add_back
  | |- MonoA (let _ := _ in _) => cbv zeta
  end.
Ltac monoa := repeat monoa_step.

(** ** [Keeps]: the ranges MATCH needs survive *)

Definition srng (s : inflate_state) : Prop :=
  0 <= is_offset s < 2 ^ 32 /\ 0 <= is_length s < 2 ^ 32
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32 /\ 0 <= is_wsize s < 2 ^ 32.

Lemma match_rng_srng : forall w, match_rng w <-> (0 <= ir_left (w_r w) <= ir_out (w_r w) /\ ir_out (w_r w) < 2 ^ 64)
                                               /\ srng (w_s w).
Proof. intros w. unfold match_rng, srng. tauto. Qed.

Definition Keeps {A} (m : AM A) : Prop := forall V a V1, match_rng V -> m V = ARun a V1 -> match_rng V1.

Lemma Keeps_bind : forall {A B} (m : AM A) (f : A -> AM B), Keeps m -> (forall a, Keeps (f a)) -> Keeps (abind m f).
Proof.
  intros A B m f Hm Hf V b V2 R E. unfold abind in E.
  destruct (m V) as [a V1 | V1 | rc V1] eqn:Em; try discriminate E.
  exact (Hf a V1 b V2 (Hm V a V1 R Em) E).
Qed.

Lemma Keeps_if : forall {A} (b : bool) (m1 m2 : AM A), Keeps m1 -> Keeps m2 -> Keeps (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma Keeps_ret : forall {A} (a : A), Keeps (aret a).
Proof. intros A a V b V1 R E. unfold aret in E. injection E as _ <-. exact R. Qed.

Lemma Keeps_leave : forall {A}, Keeps (@aleave A).
Proof. intros A V b V1 R E. discriminate E. Qed.

Lemma Keeps_return : forall {A} rc, Keeps (@areturn A rc).
Proof. intros A rc V b V1 R E. discriminate E. Qed.

Lemma Keeps_gs : forall {A} (f : inflate_state -> A), Keeps (gs f).
Proof. intros A f V b V1 R E. unfold gs in E. injection E as _ <-. exact R. Qed.

Lemma Keeps_gr : forall {A} (f : iregs -> A), Keeps (gr f).
Proof. intros A f V b V1 R E. unfold gr in E. injection E as _ <-. exact R. Qed.

Lemma Keeps_uc : forall f, Keeps (uc f).
Proof. intros f V b V1 R E. unfold uc in E. injection E as _ <-. exact R. Qed.

Lemma Keeps_us : forall f, (forall s, srng s -> srng (f s)) -> Keeps (us f).
Proof.
  intros f Hf V b V1 R E. unfold us in E. injection E as _ <-.
  apply match_rng_srng in R. apply match_rng_srng. destruct R as [R1 R2]. split; [exact R1 | apply Hf, R2].
Qed.

Lemma Keeps_ur : forall f, (forall r, ir_left (f r) = ir_left r /\ ir_out (f r) = ir_out r) -> Keeps (ur f).
Proof.
  intros f Hf V b V1 R E. unfold ur in E. injection E as _ <-.
  apply match_rng_srng in R. apply match_rng_srng. destruct R as [R1 R2]. destruct (Hf (w_r V)) as [E1 E2].
  split; [cbn [w_r wset_r]; rewrite E1, E2; exact R1 | exact R2].
Qed.

Lemma Keeps_PULLBYTE : Keeps PULLBYTE.
Proof.
  intros V b V1 R E. unfold PULLBYTE in E. destruct (ir_have (w_r V) =? 0); [discriminate E|].
  injection E as _ <-. exact R.
Qed.

Lemma Keeps_NEEDBITS_k : forall k n, Keeps (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply Keeps_ret|].
  apply Keeps_bind; [apply Keeps_gr | intros b]. apply Keeps_if; [apply Keeps_bind; [apply Keeps_PULLBYTE | intros _; apply IH] | apply Keeps_ret].
Qed.

Lemma Keeps_NEEDBITS : forall n, Keeps (NEEDBITS n).
Proof. intros n. apply Keeps_NEEDBITS_k. Qed.

Lemma Keeps_DECODE_k : forall k p index need, Keeps (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply Keeps_bind; [apply Keeps_gr | intros h]. apply Keeps_gs.
  - apply Keeps_bind; [apply Keeps_gr | intros h]. apply Keeps_bind; [apply Keeps_gr | intros b].
    apply Keeps_bind; [apply Keeps_gs | intros e]. apply Keeps_if; [apply Keeps_ret|].
    apply Keeps_bind; [apply Keeps_PULLBYTE | intros _; apply IH].
Qed.

Lemma Keeps_DROPBITS : forall n, Keeps (DROPBITS n).
Proof. intros n. apply Keeps_ur. intros r. split; reflexivity. Qed.

Lemma Keeps_BYTEBITS : Keeps BYTEBITS.
Proof. apply Keeps_ur. intros r. split; reflexivity. Qed.

Lemma Keeps_INITBITS : Keeps INITBITS.
Proof. apply Keeps_ur. intros r. split; reflexivity. Qed.

Lemma land_ffff_range : forall x, 0 <= Z.land x 65535 < 2 ^ 32.
Proof.
  intros x. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 16) ltac:(lia)). lia.
Qed.

Lemma code_val_range : forall c, 0 <= code_val c < 2 ^ 32.
Proof. intros c. apply land_ffff_range. Qed.

Lemma srng_intro : forall s, 0 <= is_offset s < 2 ^ 32 -> 0 <= is_length s < 2 ^ 32 -> 0 <= is_wnext s < 2 ^ 32 ->
  0 <= is_whave s < 2 ^ 32 -> 0 <= is_wsize s < 2 ^ 32 -> srng s.
Proof. intros s H1 H2 H3 H4 H5. unfold srng. tauto. Qed.

(** Each field of [f s] is the same field of [s] (by computation) or a [wrap32] / [code_val]. *)
Ltac srng_tac :=
  let s := fresh "s" in let H1 := fresh "H" in let H2 := fresh "H" in let H3 := fresh "H" in
  let H4 := fresh "H" in let H5 := fresh "H" in
  intros s (H1 & H2 & H3 & H4 & H5);
  repeat match goal with |- context [match ?x with pair _ _ => _ end] => destruct x end;
  apply srng_intro;
  first [ exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | apply wrap32_range | apply code_val_range
        | apply land_ffff_range ].

Ltac keeps_step :=
  match goal with
  | |- Keeps (NEEDBITS _) => apply Keeps_NEEDBITS
  | |- Keeps (DROPBITS _) => apply Keeps_DROPBITS
  | |- Keeps BYTEBITS => apply Keeps_BYTEBITS
  | |- Keeps INITBITS => apply Keeps_INITBITS
  | |- Keeps PULLBYTE => apply Keeps_PULLBYTE
  | |- Keeps (aret _) => apply Keeps_ret
  | |- Keeps aleave => apply Keeps_leave
  | |- Keeps (areturn _) => apply Keeps_return
  | |- Keeps (gs _) => apply Keeps_gs
  | |- Keeps (gr _) => apply Keeps_gr
  | |- Keeps (uc _) => apply Keeps_uc
  | |- Keeps (ur (fun r => irset_ret r _)) => apply Keeps_ur; intros ?; split; reflexivity
  | |- Keeps (if _ then _ else _) => apply Keeps_if
  | |- Keeps (match ?x with pair _ _ => _ end) => destruct x
  | |- Keeps (match ?x with Some _ => _ | None => _ end) => destruct x
  | |- Keeps (DECODE1 _ _) => unfold DECODE1; apply Keeps_DECODE_k
  | |- Keeps (DECODE2 _ _) => unfold DECODE2; apply Keeps_DECODE_k
  | |- Keeps (BITS _) => unfold BITS; apply Keeps_gr
  | |- Keeps HOLD => unfold HOLD; apply Keeps_gr
  | |- Keeps (go_bad _) =>
      unfold go_bad, set_msg, set_mode; apply Keeps_bind; [apply Keeps_uc | intros ?; apply Keeps_us; srng_tac]
  | |- Keeps (set_mode _) => unfold set_mode; apply Keeps_us; srng_tac
  | |- Keeps (us _) => apply Keeps_us; srng_tac
  | |- Keeps (abind _ _) => apply Keeps_bind; [| intros ?]
  | |- Keeps (aux _ _) => unfold aux
  | |- Keeps (set_back _ _) => unfold set_back
  | |- Keeps (add_back _ _) => unfold add_back
  | |- Keeps (let _ := _ in _) => cbv zeta
  end.
Ltac keeps := repeat keeps_step.

(** ** MATCH under the ranges *)

Lemma MonoCP_MATCH : forall iv fl,
  MonoCP (fun V => is_mode (w_s V) = MATCH /\ match_rng V) (dispatch iv fl) (arm_MATCH iv).
Proof.
  intros iv fl dI dO V u M [Hm Hr]. destruct (MonoC_MATCH iv fl dI dO V u Hm M Hr) as (R1 & R2 & R3).
  split; [exact R1 | split].
  - intros rc V1 E. exfalso. exact (R2 rc V1 E).
  - intros V1 E. right. exact (R3 V1 E).
Qed.

Lemma MonoCP_to_MATCH : forall iv fl,
  MonoCP match_rng (dispatch iv fl) (set_mode MATCH ;; arm_MATCH iv).
Proof.
  intros iv fl. eapply MonoCP_bind with (Q := fun _ V1 => is_mode (w_s V1) = MATCH /\ match_rng V1).
  - apply MonoA_set_mode.
  - intros V a V1 R E. unfold set_mode, us in E. injection E as _ <-. split; [reflexivity|].
    apply match_rng_srng in R. apply match_rng_srng. exact R.
  - intros _. apply MonoCP_MATCH.
Qed.

Lemma MonoCP_bindK : forall {A} dsp (m : AM A) (f : A -> AM unit), MonoA m -> Keeps m ->
  (forall a, MonoCP match_rng dsp (f a)) -> MonoCP match_rng dsp (abind m f).
Proof. intros A dsp m f H1 H2 H3. apply (MonoCP_bind match_rng (fun _ => match_rng)); [exact H1 | exact H2 | exact H3]. Qed.

Lemma MonoCP_ext : forall P dsp (m m' : AM unit), (forall w, m w = m' w) -> MonoCP P dsp m' -> MonoCP P dsp m.
Proof. intros P dsp m m' E H dI dO V u M HP. rewrite !E. exact (H dI dO V u M HP). Qed.

(** ** The arms that run into MATCH within one trip *)

(** Stops (leaves the goal) at an arm name: the caller applies that arm's lemma. *)
Ltac mcp_step :=
  match goal with
  | |- MonoCP _ _ (abind (set_mode MATCH) (fun _ => arm_MATCH _)) => apply MonoCP_to_MATCH
  | |- MonoCP _ _ (if _ then _ else _) => apply MonoCP_if
  | |- MonoCP _ _ (match ?x with pair _ _ => _ end) => destruct x
  | |- MonoCP _ _ (match ?x with Some _ => _ | None => _ end) => destruct x
  | |- MonoCP _ _ (abind _ _) =>
      first [ solve [apply MonoCP_MonoA; monoa] | apply MonoCP_bindK; [solve [monoa] | solve [keeps] | intros ?] ]
  | |- MonoCP _ _ (aux _ _) => unfold aux
  | |- MonoCP _ _ (set_back _ _) => unfold set_back
  | |- MonoCP _ _ (add_back _ _) => unfold add_back
  | |- MonoCP _ _ (let _ := _ in _) => cbv zeta
  | |- MonoCP _ _ (aret _) => apply MonoCP_MonoA, MonoA_ret
  | |- MonoCP _ _ (set_mode _) => apply MonoCP_MonoA, MonoA_set_mode
  | |- MonoCP _ _ (go_bad _) => apply MonoCP_MonoA, MonoA_go_bad
  | |- MonoCP _ _ aleave => apply MonoCP_MonoA, MonoA_leave
  end.
Ltac mcp := repeat mcp_step.

Lemma MonoCP_DISTEXT : forall iv fl, MonoCP match_rng (dispatch iv fl) (arm_DISTEXT iv).
Proof. intros iv fl. unfold arm_DISTEXT. mcp. Qed.

Lemma MonoCP_DIST : forall iv fl, MonoCP match_rng (dispatch iv fl) (arm_DIST iv).
Proof. intros iv fl. unfold arm_DIST. mcp. apply MonoCP_DISTEXT. Qed.

Lemma MonoCP_LENEXT : forall iv fl, MonoCP match_rng (dispatch iv fl) (arm_LENEXT iv).
Proof. intros iv fl. unfold arm_LENEXT. mcp. apply MonoCP_DIST. Qed.

(** LEN on the slow machine: the fast test is off, so the trip is its slow branch. *)
Definition arm_LEN_s : AM unit :=
  set_back ivar_slow 0 ;;
  do s <- gs (fun s => s) ;
  do here <- DECODE1 (is_lencode s) (is_lenbits s) ;
  do here <- (if negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0) then
                let last := here in
                do here <- DECODE2 (is_lencode s) last ;
                DROPBITS (code_bits last) ;;
                add_back ivar_slow (code_bits last) ;;
                aret here
              else aret here) ;
  DROPBITS (code_bits here) ;;
  add_back ivar_slow (code_bits here) ;;
  us (fun s => iset_length s (code_val here)) ;;
  if code_op here =? 0 then set_mode LIT
  else if negb (Z.land (code_op here) 32 =? 0) then set_back ivar_slow (-1) ;; set_mode TYPE
  else if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_literal_length_code
  else
    us (fun s => iset_extra s (Z.land (code_op here) 15)) ;;
    set_mode LENEXT ;; arm_LENEXT ivar_slow.

Lemma arm_LEN_slow : forall w, arm_LEN ivar_slow w = arm_LEN_s w.
Proof. intros w. reflexivity. Qed.

Lemma MonoCP_LENs : forall fl, MonoCP match_rng (dispatch ivar_slow fl) (arm_LEN ivar_slow).
Proof.
  intros fl. apply (MonoCP_ext _ _ _ arm_LEN_s arm_LEN_slow). unfold arm_LEN_s. mcp. apply MonoCP_LENEXT.
Qed.
