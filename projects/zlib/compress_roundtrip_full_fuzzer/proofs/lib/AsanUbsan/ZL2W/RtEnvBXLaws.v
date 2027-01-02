(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtEnvBXLaws.v from ZL2W/RtEnvAXLaws.v, stage md5                                  *)
(** * ZL2W.RtEnvBXLaws — DRAFT part 1 (g-residue,           ;           s2: RtEnvBX's RtM3A laws).  NEW.

    RtM3A's laws at the real ASan env RtEnvBX (r6), the runtime abstract.  The runtime facts the laws need are
    NAMED hypotheses here, discharged at the carried W5B.A.RT_iface RT by the bridge / A world:
    - [af_acc_live] (      's name): a live block is addressable;
    - [ART_live_place]: a live block lies above the image, below the stack window, apart from user-space shadow;
    - [ART_live_disj]: two distinct live blocks are disjoint.
    Part 1: the laws that need no write (env reading, frame algebra, client laws, LA1 / LA3 / LA4, LF1-LF3, the walks'
    client lemmas).  Part 2 (next): the write laws (own_write, push, client_write, L_cwl, LA6), with the runtime's
    write facts.
    G1 (          ): the caller's image statics (RtEnvBX's rcX_st, keptAX's last disjunct, envAX conjunct 27) lie
    below RTA_SEGTOP, so every kept-byte lemma closes their case by placement alone; no new runtime hypothesis.
    r12 (                  /        form (a) /        G7; g-residue): the slot's runtime cells (RtEnvBX's ffcellsAX:
    the flag-pointer word at FF + 2040 and the class-5 flag byte rcX_flag) are kept bytes (keptAX's last disjunct);
    the runtime parameter [rt_flag5] (envAX conjunct 29) and three runtime facts of it, named here and discharged at
    the product runtime RTB: [ART_flag_place] (the flag byte lies with the runtime's metadata: above the image, below
    the stack window, apart from the shadow region, the live blocks and every class-5 slot), [ART_flag_set] (a
    handed-out slot's flag byte is 1) and [ART_flag_frames] (a set flag byte of a slot is a hand-out).  LF8 / LF9 at
    RtEnvBX: [AXL_ffheld_frame], [AXL_ffcells_apart].  rt_sameX gains rt_flag5's equality (the flag bytes' places are
    fixed when the fake stack is mapped).  G7: envAX conjuncts 19 / 21 are apart forms; every lemma that read
    "SHTOP <= rcX_ff c" or "shad FF + 176 <= FF" takes the two cases (condition 8's census).
    r13 (R1 option 2, the Σ half): the runtime parameter [rt_allowB] (envAX conjunct 30); rt_sameX gains
    "rt_allowB Σ -> rt_allowB Σ'" (a shadow write of the code's own frame keeps the accounting's runtime half).
    r13 rev b (             , J's ghost-equivalence route): two more runtime parameters [rt_allowX] / [ARTMX] (RT's
    rt_allow / ARTM at the instance); rt_sameX gains "rt_allowX Σ' = rt_allowX Σ" and "ARTMX carried", so J's ghost
    follows a shadow write by GH_move. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** a zero shadow granule survives a step that keeps its shadow byte *)
Lemma zsh_agree : forall (m m' : mem) a, m' (wa (shad a)) = m (wa (shad a)) -> zshR psegs m a 1 -> zshR psegs m' a 1.
Proof.
  intros m m' a E (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi. cbn in Hi.
  assert (i = 0%nat) by lia. subst i. rewrite <- (H 0%nat Hi). unfold mrd.
  replace (shad a + Z.of_nat 0) with (shad a) by lia. rewrite E. reflexivity.
Qed.

Section LawsAX.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_ff5 : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
(** r12: the class-5 flag byte of a slot *)
Variable rt_flag5 : rts -> Z -> Z.
(** r13: the runtime state's half of the ASan accounting *)
Variable rt_allowB : rts -> Prop.
(** r13 rev b (             , the ghost-equivalence route at J): the runtime state's allowance and model half, as
    rt_sameX reads them (at the instance: RT's rt_allow and ARTM) *)
Variable rt_allowX : rts -> list (Z * Z).
Variable ARTMX : rts -> Model -> Prop.

Local Notation env := (envAX (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5
                        rt_allowB).
Local Notation frame := (frameAX (St := St)).
Local Notation client := (clientAX (St := St)).
Local Notation ffr := (ffrAX (St := St)).

Hypothesis af_acc_live : forall Σ m p n, ART Σ m -> In (p, n) (rt_live Σ) -> acc psegs m p n.
Hypothesis ART_live_place : forall Σ m p n, ART Σ m -> In (p, n) (rt_live Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_live_disj : forall Σ m p n q k, ART Σ m -> In (p, n) (rt_live Σ) -> In (q, k) (rt_live Σ) ->
  (p, n) <> (q, k) -> p + n <= q \/ q + k <= p.
(** r12: a slot's flag byte lies with the runtime's fake-stack metadata (RT_B: fl_base FSB 5 + the slot's index, in
    meta_B's flag range; meta_place_B, with the fake stack's grant above the image) *)
Hypothesis ART_flag_place : forall Σ m f, ART Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).

(** an owned block is a live runtime block *)
Lemma owned_live : forall c s m O sp tp lo p n, env c s m O sp tp lo -> In (p, n) O ->
  exists Σ, ART Σ m /\ In (addr p, n) (rt_live Σ) /\ rt_sp0 Σ - STACK_WIN_X <= lo.
Proof.
  intros c s m O sp tp lo p n (Σ & AR & _ & _ & _ & _ & WIN & _ & _ & _ & INC & _) Hin. exists Σ.
  split; [exact AR|]. split; [| exact WIN]. apply INC. apply in_or_app. left. apply in_map_iff.
  exists (p, n). split; [reflexivity| exact Hin].
Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws that read env only                                               *)
(* ------------------------------------------------------------------------- *)

Lemma AXL_mem_inv : law_mem_inv psegs env.
Proof. intros c s m O sp tp lo (Σ & _ & MI & _). exact MI. Qed.

Lemma AXL_stk : law_stk psegs env.
Proof. intros c s m O sp tp lo (Σ & _ & _ & ST & _). exact ST. Qed.

Lemma AXL_stack_sep : law_stack_sep addr env.
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
  destruct Hiv as ([p n] & <- & Hin). cbn [fst snd].
  destruct (owned_live c s m O sp tp lo p n E Hin) as (Σ & AR & IN & WIN).
  destruct (ART_live_place Σ m _ _ AR IN) as (_ & H & _). left. lia.
Qed.

Lemma AXL_perm : law_perm env.
Proof.
  intros c s m O O' sp tp lo P
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  assert (PM : Permutation (map (oblk addr) O ++ rcX_live c) (map (oblk addr) O' ++ rcX_live c))
    by (apply Permutation_app_tail; apply Permutation_map; exact P).
  assert (PF : Permutation (fp_of addr O) (fp_of addr O')) by (unfold fp_of; apply Permutation_map; exact P).
  exists Σ. split; [exact AR|]. split; [exact MI|]. split; [exact ST|]. split; [exact LOSP|]. split; [exact SEG|].
  split; [exact WIN|]. split; [exact CE1|]. split; [exact CE2|]. split; [exact BU|].
  split; [intros x Hx; apply INC; exact (Permutation_in _ (Permutation_sym PM) Hx)|].
  split; [exact FRS|]. split; [exact SC|]. split; [exact DYN|]. split; [exact TOP|]. split; [exact AL|].
  split; [exact (Permutation_Forall PF OSH)|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|].
  split; [exact FFL|]. split; [exact FFSH|]. split; [exact FF5|]. split; [exact SPB|].
  destruct ND as [ND1 ND2]. split; [exact (Permutation_NoDup PM ND1)| exact ND2].
Qed.

Lemma AXL_pop : law_pop psegs env.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND)
    (Σ0 & _ & _ & _ & LOSP0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPB0 & _) Hsp STK.
  exists Σ. split; [exact AR|]. split; [exact MI|].
  split; [exact (stk_merge psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  split; [lia|]. split; [exact SEG|]. split; [exact WIN|]. split; [exact CE1|]. split; [exact CE2|].
  split; [exact BU|]. split; [exact INC|]. split; [exact FRS|]. split; [exact SC|]. split; [exact DYN|].
  split; [exact TOP|]. split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|].
  split; [exact FFS|]. split; [exact FFL|]. split; [exact FFSH|]. split; [exact FF5|]. split; [exact SPB0| exact ND].
Qed.

Lemma AXL_sha_env : law_sha_env env.
Proof.
  intros c s m O sp tp lo (Σ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC & DYN & _). split; [exact SC| exact DYN].
Qed.

Lemma AXL_lo_img : law_lo_img env rta_img_hi.
Proof.
  intros c s m O sp tp lo (Σ & _ & _ & _ & _ & SEG & _). unfold RTA_SEGTOP in SEG. unfold rta_img_hi. lia.
Qed.

(** (LA3) every owned block is addressable *)
Lemma AXL_sha_owned : law_sha_owned addr env.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB af_acc_live.
  intros c s m O sp tp lo E. apply Forall_forall. intros [p n] Hin. cbn [fst snd].
  destruct (owned_live c s m O sp tp lo p n E Hin) as (Σ & AR & IN & _). exact (af_acc_live Σ m _ _ AR IN).
Qed.

(** (LA4) *)
Lemma AXL_sha_place : law_sha_place env client.
Proof.
  intros c s m O sp tp lo a n x (Σ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _) (_ & H0 & H1) Hx.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2). lia.
Qed.

(** (LF1-LF3) *)
Lemma AXL_ff_place : law_ff_place env ffr.
Proof.
  intros c s m O sp tp lo FF
    (Σ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TOP & _ & _ & _ & _ & FFS & FFL & FFSH & _) (-> & F0 & F1).
  split; [exact FFL|].
  (* r12 (G7): the slot's shadow lies below lo in both cases (below the slot, or in the shadow region below
     SHTOP <= lo); the frame and its shadow apart *)
  assert (SH : shad (rcX_ff c) + rta_ff_sh <= SHTOP)
    by (clear - F0 F1; unfold SHTOP, shad, SHB, rta_ff_sh, rta_ff_size, UTOP in *; Z.div_mod_to_equations; lia).
  unfold rta_ff_size, rta_ff_sh, rta_ff_cls in *.
  destruct FFSH as [H|H]; (split; [lia|]); [left| right]; lia.
Qed.

Lemma AXL_ff_client : law_ff_client client ffr.
Proof. exact AX_ff_client. Qed.

Lemma AXL_ff_frame : law_ff_frame frame ffr.
Proof. intros c s s' m m' sp X FF _ H. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* The frame algebra                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma AXL_frame_refl : law_frame_refl frame.
Proof. exact AX_frame_refl. Qed.

Lemma AXL_frame_trans : law_frame_trans frame.
Proof. exact AX_frame_trans. Qed.

Lemma keptAX_mono : forall c (sp sp' a : Z), sp' <= sp -> keptAX c sp a -> keptAX c sp' a.
Proof.
  intros c sp sp' a Hsp [[H|[H|H]]|[(x & [H|[H|H]] & Bx & ->)|H]].
  - left. left. lia.
  - left. right. left. exact H.
  - left. right. right. exact H.
  - right. left. exists x. split; [left; lia| split; [exact Bx| reflexivity]].
  - right. left. exists x. split; [right; left; exact H| split; [exact Bx| reflexivity]].
  - right. left. exists x. split; [right; right; exact H| split; [exact Bx| reflexivity]].
  - right. right. exact H.
Qed.

Lemma AXL_frame_mono : law_frame_mono frame.
Proof.
  intros c s s' m m' sp sp' X X' (F1 & F3) Hsp HX. split.
  - intros a Ha Hk Ho. apply F1; [exact Ha| exact (keptAX_mono c _ _ a Hsp Hk)| apply HX; exact Ho].
  - intros a H0 HL H1 H2 H3 Ho Z.
    destruct (Z_le_gt_dec (a + 8) (bv_unsigned sp')) as [L|G]; [exact (F3 a H0 HL L H2 H3 (HX _ Ho) Z)|].
    (* the granule straddles sp' or lies above it: its byte max a sp' is kept at sp', and its shadow byte is shad a *)
    set (x := Z.max a (bv_unsigned sp')).
    assert (Hx : a <= x < a + 8) by (unfold x; lia).
    assert (SX : shad x = shad a).
    { unfold shad. f_equal. clearbody x.
      pose proof (Z.div_mod a 8 ltac:(lia)) as Da. pose proof (Z.div_mod x 8 ltac:(lia)) as Dx.
      pose proof (Z.mod_pos_bound x 8 ltac:(lia)) as Bx. rewrite H3 in Da. lia. }
    assert (KX : keptAX c (bv_unsigned sp') (shad a))
      by (right; left; exists x; split; [left; unfold x; lia| split; [unfold x; lia| exact (eq_sym SX)]]).
    pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
    assert (SR : 0 <= shad a < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
    destruct (F1 (shad a) SR KX (HX _ Ho)) as [E _]. exact (zsh_agree m m' a E Z).
Qed.

Lemma AXL_frame_above : law_frame_above frame.
Proof.
  intros c s s' m m' sp X x (F1 & _) Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F1 (bv_unsigned x) ltac:(lia) ltac:(left; left; exact Hsp) Ho) as [E _].
  rewrite wa_unsigned_idA0 in E. exact E.
Qed.

(* ------------------------------------------------------------------------- *)
(* Client laws and the walks' client lemmas                                  *)
(* ------------------------------------------------------------------------- *)

Lemma AXL_client_frame : law_client_frame frame client.
Proof. intros c s s' m m' sp X E n _ H. exact H. Qed.

Lemma client_kept : forall c s (sp : word) E n x, client c s sp E n -> E <= x < E + n -> keptAX c (bv_unsigned sp) x.
Proof.
  intros c s sp E n x ([[H1 H2]|[(p & k & Hin & H1 & H2)|[[H1 H2]|(Hn & _)]]] & _ & _) Hx; left.
  - left. lia.
  - right. left. exists p, k. split; [exact Hin| lia].
  - right. right. lia.
  - exfalso. lia.
Qed.

Lemma AXL_client_keep : law_client_keep frame client.
Proof.
  intros c s s' m m' sp X E n x (F1 & _) Hc Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F1 (bv_unsigned x) ltac:(lia) (client_kept c s sp E n _ Hc Hx) Ho) as [Ex _].
  rewrite wa_unsigned_idA0 in Ex. exact Ex.
Qed.

Lemma AXL_client_stack : law_client_stack env client.
Proof.
  intros c s m O sp tp lo E n
    (Σ & _ & _ & _ & LOSP & SEG & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CBL & _ & FFL & _)
    ([[H1 H2]|[(p & k & Hin & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & _ & _).
  - right. exact H1.
  - left. rewrite Forall_forall in CBL. destruct (CBL (p, k) Hin) as (_ & B). cbn [fst snd] in B. lia.
  - left. unfold rta_ff_size in *. lia.
  - left. unfold RTA_SEGTOP in *. lia.
Qed.

Lemma AXL_client_laws : client_laws env frame client.
Proof. split; [exact AXL_client_frame| split; [exact AXL_client_keep| exact AXL_client_stack]]. Qed.

Lemma AXL_cmono : forall c s (sp sp' : word) a n, client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp ->
  client c s sp' a n.
Proof.
  intros c s sp sp' a n ([[H1 H2]|H] & H3 & H4) Hs; (split; [| split; assumption]); [left; split; lia| right; exact H].
Qed.

Lemma AXL_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Proof.
  intros c s sp A n A2 n2 ([[H1 H2]|[(p & k & Hin & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & H3 & H4) B1 B2 B3;
    (split; [| split; lia]).
  - left. split; lia.
  - right. left. exists p, k. split; [exact Hin| split; lia].
  - right. right. left. split; lia.
  - right. right. right. split; [lia| split; lia].
Qed.

Lemma AXL_cstate : forall c s s' sp a n, client c s sp a n -> client c s' sp a n.
Proof. intros c s s' sp a n H. exact H. Qed.

Lemma AXL_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Proof.
  intros c s0 s m O sp tp lo fp A n
    (Σ & _ & _ & _ & _ & _ & _ & _ & _ & BU & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPB & _) H1 H2.
  pose proof (bv_unsigned_in_range 64 fp) as R. unfold bv_modulus in R. cbn in R.
  split; [left; split; lia| split; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* Part 2: the user-write laws                                               *)
(* ------------------------------------------------------------------------- *)

(** a live block lies apart from this invocation's slot (handed out, or the one handed out next) *)
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART Σ m -> In (p, n) (rt_live Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.

(** user memory: a live block, the stack window, this invocation's slot (but its flag word) *)
Definition uivX (Σ : rts) (iv : Z * Z) : Prop :=
  (exists p n, In (p, n) (rt_live Σ) /\ p <= fst iv /\ snd iv <= p + n)
  \/ (rt_sp0 Σ - STACK_WIN_X <= fst iv /\ snd iv <= UTOP)
  \/ (exists f, rt_slot5 Σ f /\ f <= fst iv /\ snd iv <= f + rta_ff_size - 8).

(** the runtime state survives writes of (nonempty ranges of) user memory apart from the shadow *)
Hypothesis ART_user_write : forall Σ m m' W, ART Σ m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (uivX Σ) W -> Forall apart_shA W -> ART Σ m'.

(** the fields of the runtime state a shadow write of the code's own frame keeps *)
(* r12 (appended): and the slots' flag bytes' places (fixed when the fake stack is mapped) *)
Definition rt_sameX (Σ Σ' : rts) : Prop :=
  rt_live Σ' = rt_live Σ /\ rt_frames Σ' = rt_frames Σ /\ rt_sp0 Σ' = rt_sp0 Σ /\ (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f)
  /\ rt_flag5 Σ' = rt_flag5 Σ
  (* r13 (appended): the accounting's runtime half *)
  /\ (rt_allowB Σ -> rt_allowB Σ')
  (* r13 rev b (appended): the allowance kept and the model half carried, so J's ghost follows by GH_move *)
  /\ rt_allowX Σ' = rt_allowX Σ /\ (forall mo, ARTMX Σ mo -> ARTMX Σ' mo).

(** (LA6, the stack) poisoning the shadow of stack bytes at or above an 8-aligned [L] in the stack window, at or
    below the ceiling: the runtime moves to a state whose ceiling stays at or above [L] (the poisoned granules become
    the explicit virtual shadow above it) *)
Hypothesis ART_stack_shadow_write : forall Σ m m' W L A n, ART Σ m -> 0 < n ->
  rt_sp0 Σ - STACK_WIN_X <= L -> L <= A -> A + n <= UTOP -> L mod 8 = 0 -> L <= rt_ceil Σ ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ART Σ' m' /\ rt_sameX Σ Σ' /\ L <= rt_ceil Σ' /\ rt_ceil Σ' <= UTOP.

(** (LA6, the fake frame) writing the shadow of this invocation's slot (handed out, or the one handed out next) *)
Hypothesis ART_slot_shadow_write : forall Σ m m' W f, ART Σ m -> rt_slot5 Σ f ->
  munch W m m' -> sub_fp W [sha_of f rta_ff_size] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ART Σ' m' /\ rt_sameX Σ Σ' /\ rt_ceil Σ' = rt_ceil Σ.

Lemma sha_consts_munch : forall W (m m' : mem), sha_consts m -> munch W m m' -> Forall img_apartA W ->
  Forall tbl_apartA W -> sha_consts m'.
Proof.
  intros W m m' (S & (FA & G & F & B1 & B2) & T) MU HI HT.
  apply sha_cells_consts. apply (sha_cells_munch W m); [| exact MU| exact HI| exact HT].
  split; [exact S|]. split; [| exact T]. exists FA. split; [exact G|]. split; [exact F|].
  unfold rta_img_lo, rta_img_hi, RTA_SEGTOP in *. lia.
Qed.

(** empty write ranges name no byte: drop them *)
Definition nonempX (iv : Z * Z) : bool := fst iv <? snd iv.

Lemma outside_filterX : forall W x, outside (List.filter nonempX W) x -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; [exact I|]. revert H. cbn [List.filter].
  change (nonempX (l, h)) with (l <? h). destruct (l <? h) eqn:E; intros H; cbn [outside] in *.
  - destruct H as [H1 H2]. split; [exact H1| exact (IH x H2)].
  - apply Z.ltb_ge in E. split; [lia| exact (IH x H)].
Qed.

Lemma Forall_filterX : forall (P : Z * Z -> Prop) W, Forall (fun iv => snd iv <= fst iv \/ P iv) W ->
  Forall P (List.filter nonempX W).
Proof.
  intros P W H. induction H as [|[l h] W Hx HW IH]; [constructor|]. cbn [List.filter].
  change (nonempX (l, h)) with (l <? h). destruct (l <? h) eqn:E; [| exact IH].
  constructor; [| exact IH]. apply Z.ltb_lt in E. cbn [fst snd] in Hx. destruct Hx as [Hx|Hx]; [lia| exact Hx].
Qed.

(** env across a user write *)
Lemma env_munch : forall c s m m' O sp tp lo W, env c s m O sp tp lo -> munch W m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Forall (fun iv => snd iv <= fst iv \/ (apart_shA iv /\ img_apartA iv)) W ->
  (forall Σ, ART Σ m -> rt_sp0 Σ - STACK_WIN_X <= lo -> incl (map (oblk addr) O ++ rcX_live c) (rt_live Σ) ->
     incl (rt_frames Σ) [(rcX_ff c, 5%nat)] -> rt_slot5 Σ (rcX_ff c) ->
     Forall (fun iv => snd iv <= fst iv \/ uivX Σ iv) W) ->
  env c s m' O sp tp lo.
Proof.
  intros c s m m' O sp tp lo W
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) MU WM MI' HSI HU.
  set (W' := List.filter nonempX W).
  assert (MU' : munch W' m m') by (eapply munch_weaken; [| exact MU]; intros x Hx; exact (outside_filterX W x Hx)).
  pose proof (Forall_filterX _ W HSI) as HSI'. fold W' in HSI'.
  assert (HS : Forall apart_shA W') by (eapply Forall_impl; [| exact HSI']; intros iv [H _]; exact H).
  assert (HI : Forall img_apartA W') by (eapply Forall_impl; [| exact HSI']; intros iv [_ H]; exact H).
  pose proof (Forall_filterX _ W (HU Σ AR WIN INC FRS FF5)) as HU'. fold W' in HU'.
  exists Σ. split; [exact (ART_user_write Σ m m' W' AR MU' WM MI' HU' HS)|]. split; [exact MI'|].
  split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|]. split; [exact LOSP|]. split; [exact SEG|]. split; [exact WIN|].
  split; [exact CE1|]. split; [exact CE2|]. split; [exact BU|]. split; [exact INC|]. split; [exact FRS|].
  split; [exact (sha_consts_munch W' m m' SC MU' HI (sh_tbl W' HS))|]. split; [exact DYN|]. split; [exact TOP|].
  split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|].
  split; [exact FFL|]. split; [exact FFSH|]. split; [exact FF5|].
  split; [exact SPB| exact (tail14_upd _ _ _ _ _ _ _ _ _ _ ND (fun HL => LIB_A_munchX W' m m' HL MU' HI))].
Qed.

(** the slot is handed out or the next one *)
Lemma slot_cases : forall Σ c, incl (rt_frames Σ) [(rcX_ff c, 5%nat)] -> rt_slot5 Σ (rcX_ff c) ->
  rt_slot5 Σ (rcX_ff c).
Proof.
  intros Σ c _ FF5. exact FF5.
Qed.

Lemma nodup_app_disjX : forall {A : Type} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
Qed.

(** an owned block lies apart from the caller's blocks and from the slot, below lo, apart from the image *)
Lemma owned_facts : forall c s m O sp tp lo p n, env c s m O sp tp lo -> In (p, n) O ->
  addr p + n <= lo /\ RTA_SEGTOP <= addr p
  /\ (forall q k, In (q, k) (rcX_live c) -> addr p + n <= q \/ q + k <= addr p)
  /\ (addr p + n <= rcX_ff c \/ rcX_ff c + rta_ff_size <= addr p).
Proof.
  intros c s m O sp tp lo p n
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) Hin.
  assert (INO : In (addr p, n) (map (oblk addr) O))
    by (apply in_map_iff; exists (p, n); split; [reflexivity| exact Hin]).
  assert (IN : In (addr p, n) (map (oblk addr) O ++ rcX_live c)) by (apply in_or_app; left; exact INO).
  destruct (ART_live_place Σ m _ _ AR (INC _ IN)) as (P1 & P2 & _).
  split; [lia|]. split; [exact P1|]. split.
  - intros q k Hq. assert (INq : In (q, k) (map (oblk addr) O ++ rcX_live c)) by (apply in_or_app; right; exact Hq).
    assert (NE : (addr p, n) <> (q, k)).
    { intros EQ. rewrite EQ in INO. exact (nodup_app_disjX _ _ _ (proj1 ND) INO Hq). }
    exact (ART_live_disj Σ m _ _ _ _ AR (INC _ IN) (INC _ INq) NE).
  - destruct (ART_live_ff_apart Σ m _ _ _ AR (INC _ IN) (slot_cases Σ c FRS FF5)) as [H|H]; [left; exact H|].
    right. unfold rta_ff_size, rta_ff_cls in *. lia.
Qed.

(** the env's placement conjuncts the write laws read *)
Lemma env_basic : forall c s m O sp tp lo, env c s m O sp tp lo ->
  lo <= bv_unsigned sp /\ RTA_SEGTOP <= lo /\ SHTOP <= lo /\ bv_unsigned sp <= rcX_b c /\ rcX_b c <= UTOP
  /\ lo mod 8 = 0 /\ Forall apart_shA (fp_of addr O)
  (* r12 (G7): the slot's place, apart *)
  /\ ((RTA_SEGTOP <= rcX_ff c /\ rcX_ff c + rta_ff_cls <= shad 0) \/ SHTOP <= rcX_ff c) /\ rcX_ff c + rta_ff_size <= lo
  /\ lo = rcX_lo c /\ rcX_ff c + rta_ff_cls <= lo
  /\ Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                       /\ forall a, fst pn <= a < fst pn + snd pn -> rt_cstatic a) (rcX_st c)
  /\ tp = Z_to_bv 64 TP_AX.
Proof.
  intros c s m O sp tp lo
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  destruct ND as (_ & ELO & FFC & STI & TPA & _).
  split; [exact LOSP|]. split; [exact SEG|]. split; [exact TOP|]. split; [exact SPB|]. split; [exact BU|].
  split; [exact AL|]. split; [exact OSH|]. split; [exact FFS|]. split; [exact FFL|].
  split; [exact ELO|]. split; [exact FFC|]. split; [exact STI| exact TPA].
Qed.

(** r12 (G7): the slot lies above the image, and its whole class frame below the low shadow or above the shadow *)
Lemma ff_two_cases : forall c, ((RTA_SEGTOP <= rcX_ff c /\ rcX_ff c + rta_ff_cls <= shad 0) \/ SHTOP <= rcX_ff c) ->
  RTA_SEGTOP <= rcX_ff c /\ (rcX_ff c + rta_ff_cls <= shad 0 \/ SHTOP <= rcX_ff c).
Proof.
  intros c [(H1 & H2)|H]; [split; [exact H1| left; exact H2]|].
  assert (SG : RTA_SEGTOP < SHTOP) by (unfold RTA_SEGTOP, SHTOP, shad, SHB, UTOP; Z.div_mod_to_equations; lia).
  split; [lia| right; exact H].
Qed.

(** r12: the config's flag byte: above the image, below lo, apart from the shadow region, from every live block of the
    env's runtime state (the owned and the caller's blocks) and from the slot's whole class frame *)
Lemma flag_facts : forall c s m O sp tp lo, env c s m O sp tp lo ->
  RTA_SEGTOP <= rcX_flag c /\ rcX_flag c + 1 <= lo /\ apart_shA (rcX_flag c, rcX_flag c + 1)
  /\ (forall p n, In (p, n) (map (oblk addr) O ++ rcX_live c) -> rcX_flag c + 1 <= p \/ p + n <= rcX_flag c)
  /\ (rcX_flag c + 1 <= rcX_ff c \/ rcX_ff c + rta_ff_cls <= rcX_flag c).
Proof.
  intros c s m O sp tp lo
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  destruct ND as (_ & _ & _ & _ & _ & FLG & _). rewrite FLG.
  destruct (ART_flag_place Σ m (rcX_ff c) AR FF5) as (P1 & P2 & P3 & P4 & P5).
  split; [exact P1|]. split; [lia|]. split; [exact P3|].
  split; [intros p n Hin; exact (P4 p n (INC _ Hin))| exact (P5 _ FF5)].
Qed.

(** r12: an owned block lies apart from the slot's runtime cells (the flag word in the slot's class frame, the flag
    byte with the runtime's metadata) *)
Lemma owned_cells_apart : forall c s m O sp tp lo p n, env c s m O sp tp lo -> In (p, n) O ->
  Forall (fun iv => snd iv <= addr p \/ addr p + n <= fst iv) (ffcellsAX c (rcX_ff c)).
Proof.
  intros c s m O sp tp lo p n E Hin.
  pose proof (flag_facts c s m O sp tp lo E) as (_ & _ & _ & G4 & _).
  assert (IN : In (addr p, n) (map (oblk addr) O ++ rcX_live c))
    by (apply in_or_app; left; apply in_map_iff; exists (p, n); split; [reflexivity| exact Hin]).
  destruct E as
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  pose proof (ART_live_ff_apart Σ m _ _ _ AR (INC _ IN) FF5) as LF.
  unfold ffcellsAX. constructor; [| constructor; [| constructor]]; cbn [fst snd].
  - unfold rta_ff_cls in LF. destruct LF; lia.
  - destruct (G4 _ _ IN); lia.
Qed.

(** G1: a caller static lies in the image, below every env's floor and every owned / caller block *)
Lemma static_facts : forall c s m O sp tp lo p k, env c s m O sp tp lo -> In (p, k) (rcX_st c) ->
  0x10000 <= p /\ p + k <= RTA_SEGTOP /\ (forall a, p <= a < p + k -> rt_cstatic a).
Proof.
  intros c s m O sp tp lo p k E Hin.
  destruct (env_basic _ _ _ _ _ _ _ E) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STI & _).
  rewrite Forall_forall in STI. exact (STI (p, k) Hin).
Qed.

Lemma segtop_lt_shad0 : RTA_SEGTOP < shad 0.
Proof. unfold RTA_SEGTOP, shad, SHB. Z.div_mod_to_equations. lia. Qed.

(** a caller block: above the image, below lo, apart from the shadow region *)
Lemma caller_facts : forall c s m O sp tp lo q k, env c s m O sp tp lo -> In (q, k) (rcX_live c) ->
  RTA_SEGTOP <= q /\ q + k <= lo /\ apart_shA (q, q + k).
Proof.
  intros c s m O sp tp lo q k
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) Hq.
  assert (IN : In (q, k) (map (oblk addr) O ++ rcX_live c)) by (apply in_or_app; right; exact Hq).
  destruct (ART_live_place Σ m _ _ AR (INC _ IN)) as (P1 & _ & _).
  rewrite Forall_forall in CBL, CSH. destruct (CBL (q, k) Hq) as (_ & B). pose proof (CSH (q, k) Hq) as S.
  cbn [fst snd] in B. unfold chunkA in S. cbn [fst snd] in S. split; [exact P1| split; [exact B| exact S]].
Qed.

(** r9b: a caller block lies apart from the slot's whole class-5 frame *)
Lemma caller_ff_apart : forall c s m O sp tp lo q k, env c s m O sp tp lo -> In (q, k) (rcX_live c) ->
  q + k <= rcX_ff c \/ rcX_ff c + rta_ff_cls <= q.
Proof.
  intros c s m O sp tp lo q k
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) Hq.
  assert (IN : In (q, k) (map (oblk addr) O ++ rcX_live c)) by (apply in_or_app; right; exact Hq).
  exact (ART_live_ff_apart Σ m q k (rcX_ff c) AR (INC _ IN) FF5).
Qed.

(** r9b: no kept byte is a shadow byte of the slot's class-frame tail [ff + 1568, ff + 2048) (the fake-stack
    routines write all 256 of the frame's shadow bytes; their footprints name the first 196) *)
Lemma kept_not_tail_sh : forall c s m O sp tp lo a, env c s m O sp tp lo -> keptAX c (bv_unsigned sp) a ->
  ~ (shad (rcX_ff c) + rta_ff_sh <= a < shad (rcX_ff c) + rta_ff_cls / 8).
Proof.
  intros c s m O sp tp lo a E Hk [H1 H2].
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL & ELO & FFC & STI & _).
  (* r12 (G7): the slot above the image, its class frame below the low shadow or above the shadow *)
  destruct (ff_two_cases c FFS) as (FS0 & FS1).
  assert (SH : shad (rcX_ff c) + rta_ff_cls / 8 <= SHTOP)
    by (clear - FFC LOSP SPB BU; unfold SHTOP, shad, SHB, rta_ff_cls in *; Z.div_mod_to_equations; lia).
  assert (S0 : shad 0 <= shad (rcX_ff c))
    by (clear - FS0; unfold RTA_SEGTOP, shad, SHB in *; Z.div_mod_to_equations; lia).
  pose proof (flag_facts c s m O sp tp lo E) as (G1 & G2 & G3 & _).
  unfold rta_ff_sh, rta_ff_cls in *. change (2048 / 8) with 256 in *.
  destruct Hk as [[Hs|[(p & k & Hin & Hp)|Hf]]|[(x & Cx & Bx & ->)|[(p & k & Hin & Hp)|(iv & Hiv & Hiv2)]]].
  - lia.
  - destruct (caller_facts c s m O sp tp lo p k E Hin) as (_ & _ & QS). unfold apart_shA in QS. cbn [fst snd] in QS. lia.
  - unfold rta_ff_size in *. lia.
  - assert (XB : rcX_ff c + 1561 <= x < rcX_ff c + 2048)
      by (clear - H1 H2; unfold shad, rta_ff_sh, rta_ff_cls in *; Z.div_mod_to_equations; lia).
    destruct Cx as [Cs|[(q & j & Hq & Hqx)|Cf]].
    + lia.
    + destruct (caller_ff_apart c s m O sp tp lo q j E Hq) as [HA|HA]; unfold rta_ff_cls in HA; lia.
    + unfold rta_ff_size in *. lia.
  - destruct (static_facts c s m O sp tp lo p k E Hin) as (_ & P2 & _). pose proof segtop_lt_shad0. lia.
  - (* r12: the slot's runtime cells: the flag-pointer word (two cases, G7) and the flag byte (outside the shadow) *)
    unfold ffcellsAX in Hiv. destruct Hiv as [<-|[<-|[]]]; cbn [fst snd] in Hiv2.
    + destruct FS1 as [L|L]; lia.
    + unfold apart_shA in G3. cbn [fst snd] in G3. lia.
Qed.

Lemma outside_appX : forall (X Y : list (Z * Z)) a, outside X a -> outside Y a -> outside (X ++ Y) a.
Proof.
  induction X as [|[l h] X IH]; intros Y a HX HY; [exact HY|]. cbn [outside app] in *. destruct HX as [H1 H2].
  split; [exact H1| exact (IH Y a H2 HY)].
Qed.

(** a kept byte is no free-stack byte of any env of the call's config *)
Lemma kept_out_free : forall c s0 m0 O0 sp0 tp lo (sp a : Z), env c s0 m0 O0 sp0 tp lo -> keptAX c sp a ->
  ~ (lo <= a < sp).
Proof.
  intros c s0 m0 O0 sp0 tp lo sp a E Hk [H1 H2].
  pose proof (flag_facts c s0 m0 O0 sp0 tp lo E) as (G1 & G2 & _).
  destruct E as
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  destruct Hk as [[H|[(p & k & Hin & Hp)|H]]|[(x & _ & Bx & ->)|[(p & k & Hin & Hp)|(iv & Hiv & Hiv2)]]].
  - lia.
  - rewrite Forall_forall in CBL. destruct (CBL (p, k) Hin) as (_ & B). cbn [fst snd] in B. lia.
  - unfold rta_ff_size in *. lia.
  - pose proof (shad_lt_top x Bx) as (S1 & S2). lia.
  - destruct ND as (_ & _ & _ & STI & _). rewrite Forall_forall in STI. destruct (STI (p, k) Hin) as (_ & P2 & _).
    cbn [fst snd] in P2. lia.
  - (* r12: the slot's runtime cells lie below lo *)
    destruct ND as (_ & _ & FFC & _). unfold ffcellsAX in Hiv. unfold rta_ff_cls in FFC.
    destruct Hiv as [<-|[<-|[]]]; cbn [fst snd] in Hiv2; lia.
Qed.

(** a kept byte is no byte of the free stack or of an owned block *)
Lemma kept_out_own : forall c s m O sp tp lo a, env c s m O sp tp lo -> keptAX c (bv_unsigned sp) a ->
  outside ((lo, bv_unsigned sp) :: fp_of addr O) a.
Proof.
  intros c s m O sp tp lo a E Hk. cbn [outside]. split; [exact (kept_out_free c s m O sp tp lo _ a E Hk)|].
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  apply outside_apart. apply Forall_forall. intros iv Hiv. pose proof Hiv as Hiv'. unfold fp_of in Hiv'.
  apply in_map_iff in Hiv'. destruct Hiv' as ([p n] & <- & Hin). cbn [fst snd].
  destruct (owned_facts c s m O sp tp lo p n E Hin) as (B1 & B2 & BL & BF).
  destruct Hk as [[H|[(q & k & Hq & Hqa)|H]]|[(x & _ & Bx & ->)|[(q & k & Hq & Hqa)|(jv & Hjv & Hjv2)]]].
  - right. lia.
  - destruct (BL q k Hq); lia.
  - destruct BF; unfold rta_ff_size in *; lia.
  - rewrite Forall_forall in OSH. pose proof (OSH _ Hiv) as HS. unfold apart_shA in HS. cbn [fst snd] in HS.
    pose proof (shad_lt_top x Bx) as (S1 & S2). lia.
  - destruct (static_facts c s m O sp tp lo q k E Hq) as (_ & Q2 & _). left. lia.
  - (* r12: an owned block lies apart from the slot's runtime cells *)
    pose proof (owned_cells_apart c s m O sp tp lo p n E Hin) as OC. rewrite Forall_forall in OC.
    destruct (OC jv Hjv); lia.
Qed.

(** the shadow byte of a user-space byte is no byte of the free stack or of an owned block *)
Lemma shad_out_own : forall c s m O sp tp lo x, env c s m O sp tp lo -> 0 <= x < UTOP ->
  outside ((lo, bv_unsigned sp) :: fp_of addr O) (shad x).
Proof.
  intros c s m O sp tp lo x E Bx.
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  pose proof (shad_lt_top x Bx) as (S1 & S2).
  cbn [outside]. split; [lia|]. apply outside_apart. eapply Forall_impl; [| exact OSH].
  intros iv HS. unfold apart_shA in HS. lia.
Qed.

(** a write is a frame step whose footprint covers it outside the kept bytes and the user-space shadow *)
Lemma frame_of_munch : forall c s m m' (sp : word) X W, munch W m m' -> wmono psegs m m' ->
  (forall a, 0 <= a < 2 ^ 64 -> keptAX c (bv_unsigned sp) a -> outside X a -> outside W a) ->
  (forall a, 0 <= a -> rcX_lo c <= a -> a + 8 <= UTOP -> outside X (shad a) -> outside W (shad a)) ->
  frame c s s m m' sp X.
Proof.
  intros c s m m' sp X W MU WM H1 H2. split.
  - intros a Ha Hk Ho. split; [| exact (WM (wa a))]. apply MU. rewrite wa_unsigned by lia. exact (H1 a Ha Hk Ho).
  - intros a A0 AL0 _ A2 _ Ho Z. apply (zsh_agree m m' a); [| exact Z].
    pose proof (shad_range a ltac:(lia)) as SR. apply MU. rewrite wa_unsigned by lia. exact (H2 a A0 AL0 A2 Ho).
Qed.

(** the free stack and the owned blocks: user memory apart from the shadow and the image *)
Lemma own_ivs : forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => snd iv <= fst iv \/ (apart_shA iv /\ img_apartA iv)) ((lo, bv_unsigned sp) :: fp_of addr O)
  /\ (forall Σ, ART Σ m -> rt_sp0 Σ - STACK_WIN_X <= lo -> incl (map (oblk addr) O ++ rcX_live c) (rt_live Σ) ->
        Forall (fun iv => snd iv <= fst iv \/ uivX Σ iv) ((lo, bv_unsigned sp) :: fp_of addr O)).
Proof.
  intros c s m O sp tp lo E.
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  split.
  - constructor.
    + right. unfold apart_shA, img_apartA. cbn [fst snd]. split; right; lia.
    + apply Forall_forall. intros iv Hiv. pose proof Hiv as Hiv'. unfold fp_of in Hiv'. apply in_map_iff in Hiv'.
      destruct Hiv' as ([p n] & <- & Hin). right.
      destruct (owned_facts c s m O sp tp lo p n E Hin) as (_ & B2 & _). rewrite Forall_forall in OSH.
      split; [exact (OSH _ Hiv)| unfold img_apartA; cbn [fst snd]; right; exact B2].
  - intros Σ AR WIN INC. constructor.
    + right. right. left. cbn [fst snd]. split; lia.
    + apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as ([p n] & <- & Hin). cbn [fst snd]. right. left. exists (addr p), n.
      split; [apply INC; apply in_or_app; left; apply in_map_iff; exists (p, n); split; [reflexivity| exact Hin]| cbn [fst snd]; lia].
Qed.

(** a client range: empty, or user memory apart from the shadow and the image *)
Lemma client_iv : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= E
  \/ (apart_shA (E, E + n) /\ img_apartA (E, E + n)
      /\ forall Σ, ART Σ m -> rt_sp0 Σ - STACK_WIN_X <= lo -> incl (map (oblk addr) O ++ rcX_live c) (rt_live Σ) ->
           incl (rt_frames Σ) [(rcX_ff c, 5%nat)] -> rt_slot5 Σ (rcX_ff c) -> uivX Σ (E, E + n)).
Proof.
  intros c s m O sp tp lo E n Henv Hc.
  destruct (Z_le_gt_dec (E + n) E) as [Hle|Hgt]; [left; exact Hle| right].
  destruct (env_basic _ _ _ _ _ _ _ Henv) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  destruct Hc as ([[H1 H2]|[(q & k & Hq & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & C0 & C1).
  - split; [unfold apart_shA; cbn [fst snd]; right; lia|]. split; [unfold img_apartA; cbn [fst snd]; right; lia|].
    intros Σ AR WIN INC FRS FF5. right. left. cbn [fst snd]. split; lia.
  - destruct (caller_facts c s m O sp tp lo q k Henv Hq) as (Q1 & Q2 & QS).
    split; [unfold apart_shA in *; cbn [fst snd] in *; lia|]. split; [unfold img_apartA; cbn [fst snd]; right; lia|].
    intros Σ AR WIN INC FRS FF5. left. exists q, k.
    split; [apply INC; apply in_or_app; right; exact Hq| cbn [fst snd]; lia].
  - (* r12 (G7): the slot below the low shadow or above the shadow *)
    destruct (ff_two_cases c FFS) as (FS0 & FS1).
    split; [unfold apart_shA; cbn [fst snd]; unfold rta_ff_size, rta_ff_cls in *; destruct FS1; [left| right]; lia|].
    split; [unfold img_apartA; cbn [fst snd]; right; lia|].
    intros Σ AR WIN INC FRS FF5. right. right. exists (rcX_ff c).
    split; [exact (slot_cases Σ c FRS FF5)| cbn [fst snd]; lia].
  - lia.
Qed.

Lemma client_cbyte : forall c s (sp : word) E n x, client c s sp E n -> E <= x < E + n -> cbyteX c (bv_unsigned sp) x.
Proof.
  intros c s sp E n x ([[H1 H2]|[(p & k & Hin & H1 & H2)|[[H1 H2]|(Hn & _)]]] & _ & _) Hx.
  - left. lia.
  - right. left. exists p, k. split; [exact Hin| lia].
  - right. right. lia.
  - exfalso. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The write laws                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma AXL_own_write : law_own_write psegs addr env frame.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write.
  intros c s m m' O sp tp lo E MU WM MI'.
  destruct (own_ivs c s m O sp tp lo E) as [HSI HU].
  split.
  - exact (env_munch c s m m' O sp tp lo _ E MU WM MI' HSI (fun Σ AR WIN INC _ _ => HU Σ AR WIN INC)).
  - apply (frame_of_munch c s m m' sp [] _ MU WM).
    + intros a _ Hk _. exact (kept_out_own c s m O sp tp lo a E Hk).
    + intros a A0 _ A2 _. exact (shad_out_own c s m O sp tp lo a E ltac:(lia)).
Qed.

Lemma AXL_push : law_push psegs addr env.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_live_disj ART_live_ff_apart ART_user_write.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI'.
  destruct (own_ivs c s m O sp tp lo E) as [HSI HU].
  pose proof (env_munch c s m m' O sp tp lo _ E MU WM MI' HSI (fun Σ AR WIN INC _ _ => HU Σ AR WIN INC)) as
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  destruct (stk_split psegs m' lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
  exists Σ. split; [exact AR|]. split; [exact MI|]. split; [exact ST1|]. split; [lia|]. split; [exact SEG|].
  split; [exact WIN|]. split; [exact CE1|]. split; [exact CE2|]. split; [exact BU|]. split; [exact INC|].
  split; [exact FRS|]. split; [exact SC|]. split; [exact DYN|]. split; [exact TOP|]. split; [exact AL|].
  split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|]. split; [exact FFL|].
  split; [exact FFSH|]. split; [exact FF5|]. split; [lia| exact ND].
Qed.

Lemma AXL_frame_local : law_frame_local psegs env frame.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & E & Hlo).
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  apply (frame_of_munch c s m m' sp X _ MU WM).
  - intros a _ Hk _. cbn [outside]. split; [| exact I].
    intros [H1 H2]. apply (kept_out_free c s m O sp tp lo _ a E Hk). lia.
  - intros a A0 _ A2 _. pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). cbn [outside]. split; [lia| exact I].
Qed.

Lemma AXL_client_sep : law_client_sep addr env client.
Proof.
  intros c s m O sp tp lo E n Henv Hc.
  destruct (env_basic _ _ _ _ _ _ _ Henv) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
  destruct Hiv as ([p n'] & <- & Hin). cbn [fst snd].
  destruct (owned_facts c s m O sp tp lo p n' Henv Hin) as (B1 & B2 & BL & BF).
  destruct Hc as ([[H1 H2]|[(q & k & Hq & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & _ & _).
  - right. lia.
  - destruct (BL q k Hq); lia.
  - unfold rta_ff_size in *. destruct BF; lia.
  - unfold RTA_SEGTOP in *. left. lia.
Qed.

Lemma AXL_client_write : law_client_write psegs env frame client.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_user_write.
  intros c s m m' O sp tp lo E n Henv Hc MU WM MI'.
  assert (FR : frame c s s m m' sp [(E, E + n)])
    by (apply (frame_of_munch c s m m' sp _ _ MU WM); [intros a _ _ Ho; exact Ho| intros a _ _ _ Ho; exact Ho]).
  split; [| exact FR].
  apply (env_munch c s m m' O sp tp lo _ Henv MU WM MI').
  - destruct (client_iv c s m O sp tp lo E n Henv Hc) as [Hle|(HS & HI & _)].
    + constructor; [left; cbn [fst snd]; lia| constructor].
    + constructor; [right; split; [exact HS| exact HI]| constructor].
  - intros Σ AR WIN INC FRS FF5. destruct (client_iv c s m O sp tp lo E n Henv Hc) as [Hle|(_ & _ & HU)].
    + constructor; [left; cbn [fst snd]; lia| constructor].
    + constructor; [right; exact (HU Σ AR WIN INC FRS FF5)| constructor].
Qed.

Lemma AXL_env_laws : env_laws psegs addr env frame client.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write.
  exact (conj AXL_mem_inv (conj AXL_stk (conj AXL_stack_sep (conj AXL_perm (conj AXL_own_write (conj AXL_push
           (conj AXL_pop (conj AXL_frame_local (conj AXL_frame_refl (conj AXL_frame_trans (conj AXL_frame_mono
           (conj AXL_frame_above (conj AXL_client_sep AXL_client_write))))))))))))).
Qed.

(** the M2 walks' combined write (L_cwl) *)
Lemma AXL_cwl : forall c s m m' O sp tp lo (Xc : list (Z * Z)),
  env c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  munch ((lo, bv_unsigned sp) :: Xc ++ fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp Xc.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write.
  intros c s m m' O sp tp lo Xc E XC MU WM MI'.
  destruct (own_ivs c s m O sp tp lo E) as [HSI HU].
  assert (XS : Forall (fun iv => snd iv <= fst iv \/ (apart_shA iv /\ img_apartA iv)) Xc).
  { eapply Forall_impl; [| exact XC]. intros [l h] Hc. cbn [fst snd] in Hc |- *.
    destruct (client_iv c s m O sp tp lo l (h - l) E Hc) as [Hle|(HS & HI & _)]; [left; lia| right].
    replace (l + (h - l)) with h in HS, HI by lia. split; [exact HS| exact HI]. }
  assert (XU : forall Σ, ART Σ m -> rt_sp0 Σ - STACK_WIN_X <= lo -> incl (map (oblk addr) O ++ rcX_live c) (rt_live Σ) ->
                 incl (rt_frames Σ) [(rcX_ff c, 5%nat)] -> rt_slot5 Σ (rcX_ff c) ->
                 Forall (fun iv => snd iv <= fst iv \/ uivX Σ iv) Xc).
  { intros Σ AR WIN INC FRS FF5. eapply Forall_impl; [| exact XC]. intros [l h] Hc. cbn [fst snd] in Hc |- *.
    destruct (client_iv c s m O sp tp lo l (h - l) E Hc) as [Hle|(_ & _ & HU')]; [left; lia| right].
    pose proof (HU' Σ AR WIN INC FRS FF5) as U. replace (l + (h - l)) with h in U by lia. exact U. }
  split.
  - apply (env_munch c s m m' O sp tp lo _ E MU WM MI').
    + constructor; [exact (Forall_inv HSI)| apply Forall_app; split; [exact XS| exact (Forall_inv_tail HSI)]].
    + intros Σ AR WIN INC FRS FF5. pose proof (HU Σ AR WIN INC) as U.
      constructor; [exact (Forall_inv U)| apply Forall_app; split; [exact (XU Σ AR WIN INC FRS FF5)| exact (Forall_inv_tail U)]].
  - apply (frame_of_munch c s m m' sp Xc _ MU WM).
    + intros a _ Hk Ho. pose proof (kept_out_own c s m O sp tp lo a E Hk) as OUT. cbn [outside] in OUT |- *.
      destruct OUT as [O1 O2]. split; [exact O1| exact (outside_appX _ _ a Ho O2)].
    + intros a A0 _ A2 Ho. pose proof (shad_out_own c s m O sp tp lo a E ltac:(lia)) as OUT. cbn [outside] in OUT |- *.
      destruct OUT as [O1 O2]. split; [exact O1| exact (outside_appX _ _ _ Ho O2)].
Qed.

(** the M2 walks' frame drop of free-stack footprints (L_fdrop2) *)
Lemma AXL_fdrop2 : forall c s s' m m' sp X1 X2, frame c s s' m m' sp (X1 ++ X2) ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo
                             /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X2) ->
  frame c s s' m m' sp X1.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_flag_place.
  intros c s s' m m' sp X1 X2 (F1 & F3) (s0 & m0 & O & sp0 & tp & lo & E & HX2).
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  assert (OX : forall a, ~ (lo <= a < bv_unsigned sp) -> outside X2 a).
  { intros a Ha. apply outside_of_forallA0. intros iv Hiv [H1 H2]. rewrite Forall_forall in HX2.
    destruct (HX2 iv Hiv) as [L1 L2]. apply Ha. lia. }
  split.
  - intros a Ha Hk Ho. apply F1; [exact Ha| exact Hk|]. apply outside_appX; [exact Ho|].
    apply OX. exact (kept_out_free c s0 m0 O sp0 tp lo _ a E Hk).
  - intros a A0 ALo A1 A2 A3 Ho Z. apply (F3 a A0 ALo A1 A2 A3); [| exact Z]. apply outside_appX; [exact Ho|].
    apply OX. pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The ASan laws that read writes                                            *)
(* ------------------------------------------------------------------------- *)

(** (LA1b) *)
Lemma AXL_sha_free : law_sha_free env frame.
Proof.
  intros c s s' m m' O sp tp lo X a Henv (_ & F3) Lo Asp A8 Ho Z.
  destruct (env_basic _ _ _ _ _ _ _ Henv) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  unfold RTA_SEGTOP in SEG. exact (F3 a ltac:(lia) ltac:(lia) Asp ltac:(lia) A8 Ho Z).
Qed.

(** (LA2) *)
Lemma AXL_sha_frame : law_sha_frame frame client.
Proof.
  intros c s s' m m' sp X a n x (F1 & _) Hc Hx Ho.
  pose proof Hc as (_ & H0 & H1).
  assert (XU : 0 <= x < UTOP) by lia.
  assert (KX : keptAX c (bv_unsigned sp) (shad x))
    by (right; left; exists x; split; [exact (client_cbyte c s sp a n x Hc Hx)| split; [exact XU| reflexivity]]).
  destruct (F1 (shad x) (shad_range x XU) KX Ho) as [E _]. exact E.
Qed.

(** (LA5) *)
Lemma AXL_sha_apart : law_sha_apart env client.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place.
  intros c s m O sp tp lo a n b k x Henv (_ & Ha0 & Ha1) Hb Hx Hs.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2).
  destruct (env_basic _ _ _ _ _ _ _ Henv) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  destruct Hb as ([[H1 H2]|[(q & j & Hq & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & _ & _).
  - lia.
  - destruct (caller_facts c s m O sp tp lo q j Henv Hq) as (_ & _ & QS). unfold apart_shA in QS.
    cbn [fst snd] in QS. lia.
  - (* r12 (G7): the slot below the low shadow, or above the shadow *)
    destruct (ff_two_cases c FFS) as (_ & [L|L]); unfold rta_ff_size, rta_ff_cls in *; lia.
  - lia.
Qed.

(** (LA7) *)
Lemma AXL_sha_own_apart : law_sha_own_apart addr env client.
Proof.
  intros c s m O sp tp lo a n x Henv (_ & Ha0 & Ha1) Hx.
  pose proof (shad_lt_top x ltac:(lia)) as (S1 & S2).
  destruct (env_basic _ _ _ _ _ _ _ Henv) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  eapply Forall_impl; [| exact OSH]. intros [l h] HS. unfold apart_shA in HS. cbn [fst snd] in HS |- *. lia.
Qed.

(** (LOU, RtM2FileB.law_own_unsha unfolded) no owned byte is its own shadow byte *)
Lemma AXL_own_unsha_u : forall c s m O sp tp lo p k x, env c s m O sp tp lo -> In (p, k) O ->
  addr p <= x < addr p + k -> x <> shad x.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_live_disj ART_live_ff_apart.
  intros c s m O sp tp lo p k x Henv Hin Hx.
  destruct (owned_facts c s m O sp tp lo p k Henv Hin) as (B1 & B2 & _).
  destruct (env_basic _ _ _ _ _ _ _ Henv) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL).
  assert (IN : In (addr p, addr p + k) (fp_of addr O))
    by (unfold fp_of; apply in_map_iff; exists (p, k); split; [reflexivity| exact Hin]).
  rewrite Forall_forall in OSH. pose proof (OSH _ IN) as HS. unfold apart_shA in HS. cbn [fst snd] in HS.
  clear - HS B2 Hx. unfold SHTOP, shad, SHB, UTOP, RTA_SEGTOP in *. Z.div_mod_to_equations. lia.
Qed.

(** (LA6) the code at sp writes the shadow of its own frame: the stack in [lo, sp), or this invocation's slot *)
Lemma AXL_sha_own : law_sha_own env frame ffr.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB rt_allowX ARTMX ART_stack_shadow_write ART_slot_shadow_write.
  intros c s m m' O sp tp lo A n W
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) N0 HA MU SUB WM MI'.
  assert (MU1 : munch [sha_of A n] m m') by (eapply munch_weaken; [exact SUB| exact MU]).
  assert (HN : exists Σ', ART Σ' m' /\ rt_sameX Σ Σ' /\ lo <= rt_ceil Σ' /\ rt_ceil Σ' <= UTOP
                          /\ RTA_SEGTOP <= A /\ A + n <= UTOP).
  (* r12 (G7): the written range lies above the image (the slot may lie below the low shadow) *)
  { destruct HA as [(HA1 & HA2)|((-> & F0 & F1) & ->)].
    - destruct (ART_stack_shadow_write Σ m m' W lo A n AR N0 WIN HA1 ltac:(lia) AL CE1 MU SUB WM MI')
        as (Σ' & AR' & SAME & C1 & C2).
      exists Σ'. split; [exact AR'|]. split; [exact SAME|]. split; [exact C1|]. split; [exact C2|]. split; lia.
    - destruct (ART_slot_shadow_write Σ m m' W (rcX_ff c) AR (slot_cases Σ c FRS FF5) MU SUB WM MI')
        as (Σ' & AR' & SAME & C).
      exists Σ'. split; [exact AR'|]. split; [exact SAME|]. rewrite C. split; [exact CE1|]. split; [exact CE2|].
      split; [exact (proj1 (ff_two_cases c FFS))| exact F1]. }
  destruct HN as (Σ' & AR' & (SL & SF & SS & S5 & SFL & SAB & _ & _) & C1 & C2 & HA1 & HA2).
  assert (HIMG : Forall img_apartA [sha_of A n]).
  { constructor; [| constructor]. unfold img_apartA, sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, UTOP in *. Z.div_mod_to_equations. lia. }
  assert (HTBL : Forall tbl_apartA [sha_of A n]).
  { constructor; [| constructor]. unfold tbl_apartA, sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, rta_strategy_tbl, UTOP in *. Z.div_mod_to_equations. lia. }
  split.
  - exists Σ'. split; [exact AR'|]. split; [exact MI'|]. split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|].
    split; [exact LOSP|]. split; [exact SEG|]. split; [rewrite SS; exact WIN|]. split; [exact C1|]. split; [exact C2|].
    split; [exact BU|]. split; [rewrite SL; exact INC|]. split; [rewrite SF; exact FRS|].
    split; [exact (sha_consts_munch _ m m' SC MU1 HIMG HTBL)|]. split; [exact DYN|]. split; [exact TOP|].
    split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|].
    split; [exact FFL|]. split; [exact FFSH|]. split; [exact (S5 _ FF5)|]. split; [exact SPB|].
    (* r12: conjunct 29 at the new state (rt_sameX keeps the flag bytes' places) *)
    destruct ND as (ND1 & ELO & FFC & STI & TPA & FLG & ALB & LIBm & SPB0).
    split; [exact ND1|]. split; [exact ELO|]. split; [exact FFC|]. split; [exact STI|]. split; [exact TPA|].
    (* r13: conjunct 30 at the new state (rt_sameX keeps the accounting's runtime half) *)
    split; [rewrite SFL; exact FLG|]. split; [exact (SAB ALB)|]. split; [exact (LIB_A_munchX _ m m' LIBm MU1 HIMG)| rewrite SS; exact SPB0].
  - apply (frame_of_munch c s m m' sp W W MU WM); [intros a _ _ Ho; exact Ho| intros a _ _ _ Ho; exact Ho].
Qed.

(* ------------------------------------------------------------------------- *)
(* r9: the fresh slot (LF4, LF5)                                             *)
(* ------------------------------------------------------------------------- *)

Local Notation ffresh := (ffreshAX (St := St) rts ART rt_frames rt_ff5).

(** two runtime states of one memory agree on the fake stack's hand-outs and its next class-5 slot (its flags and
    hint words) *)
Hypothesis ART_fs_det : forall Σ Σ' m, ART Σ m -> ART Σ' m -> rt_frames Σ = rt_frames Σ' /\ rt_ff5 Σ = rt_ff5 Σ'.

Lemma outside_decX : forall X a, outside X a \/ ~ outside X a.
Proof.
  induction X as [|[l h] X IH]; intros a; [left; exact I|]. cbn [outside].
  destruct (Z_le_gt_dec l a) as [L1|L1]; [destruct (Z_lt_ge_dec a h) as [L2|L2]|].
  - right. intros [H _]. apply H. lia.
  - destruct (IH a) as [H|H]; [left; split; [lia| exact H]| right; intros [_ H2]; exact (H H2)].
  - destruct (IH a) as [H|H]; [left; split; [lia| exact H]| right; intros [_ H2]; exact (H H2)].
Qed.

(** (LF4) *)
Lemma AXL_frame_keeps : law_frame_keeps frame.
Proof.
  intros c s s' m m' sp X (F1 & F3) KP. split.
  - intros a Ha Hk _. destruct (outside_decX X a) as [Ho|Hi]; [exact (F1 a Ha Hk Ho)|].
    apply KP. rewrite wa_unsigned by lia. exact Hi.
  - intros a A0 ALo A1 A2 A3 _ Z. destruct (outside_decX X (shad a)) as [Ho|Hi]; [exact (F3 a A0 ALo A1 A2 A3 Ho Z)|].
    apply (zsh_agree m m' a); [| exact Z]. pose proof (shad_range a ltac:(lia)) as SR.
    apply KP. rewrite wa_unsigned by lia. exact Hi.
Qed.

(** (LF5) *)
Lemma AXL_ff_fresh : law_ff_fresh env ffresh.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_ff5 rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_user_write ART_fs_det.
  intros c s m m' O sp tp lo FF0
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) (EF0 & Σ2 & AR2 & FR2 & F52) MU WM MI'.
  destruct (ART_fs_det Σ Σ2 m AR AR2) as [EF E5].
  assert (AR' : ART Σ m').
  { apply (ART_user_write Σ m m' [(lo, bv_unsigned sp)] AR MU WM MI').
    - constructor; [| constructor]. right. left. cbn [fst snd]. split; lia.
    - constructor; [| constructor]. unfold apart_shA. cbn [fst snd]. right. exact TOP. }
  split; [exact EF0|]. exists Σ. split; [exact AR'|]. split; [rewrite EF; exact FR2| rewrite E5; exact F52].
Qed.

(** every RtM3A law at RtEnvBX *)
Theorem AXL_all_laws :
  env_laws psegs addr env frame client /\ client_laws env frame client
  /\ law_sha_env env /\ law_sha_free env frame /\ law_sha_frame frame client
  /\ law_sha_owned addr env /\ law_sha_place env client /\ law_sha_apart env client
  /\ law_sha_own env frame ffr /\ law_sha_own_apart addr env client
  /\ law_ff_place env ffr /\ law_ff_client client ffr /\ law_ff_frame frame ffr
  /\ law_lo_img env rta_img_hi.
Proof.
  exact (conj AXL_env_laws (conj AXL_client_laws (conj AXL_sha_env (conj AXL_sha_free (conj AXL_sha_frame
           (conj AXL_sha_owned (conj AXL_sha_place (conj AXL_sha_apart (conj AXL_sha_own (conj AXL_sha_own_apart
           (conj AXL_ff_place (conj AXL_ff_client (conj AXL_ff_frame AXL_lo_img))))))))))))).
Qed.

(** r9's two new laws at RtEnvBX *)
Theorem AXL_r9_laws : law_frame_keeps frame /\ law_ff_fresh env ffresh.
Proof. exact (conj AXL_frame_keeps AXL_ff_fresh). Qed.

(* ------------------------------------------------------------------------- *)
(* r12: the held slot (LF8, LF9)                                             *)
(* ------------------------------------------------------------------------- *)

Local Notation ffheld := (ffheldAX (St := St) rts ART rt_frames rt_flag5).

(** a handed-out slot's flag byte is set (RT_B: frames_B lists the busy flags) *)
Hypothesis ART_flag_set : forall Σ m f, ART Σ m -> rt_frames Σ = [(f, 5%nat)] ->
  m (wa (rt_flag5 Σ f)) = Some (Z_to_bv 8 1).
(** a slot whose flag byte is set is handed out (when at most that slot is out: envAX conjunct 12) *)
Hypothesis ART_flag_frames : forall Σ m f, ART Σ m -> rt_slot5 Σ f -> incl (rt_frames Σ) [(f, 5%nat)] ->
  m (wa (rt_flag5 Σ f)) = Some (Z_to_bv 8 1) -> rt_frames Σ = [(f, 5%nat)].

(** (LF8) the flag byte is a kept byte: a step whose footprint misses it keeps it set, and the env at the step's end
    reads it as the hand-out *)
Lemma AXL_ffheld_frame : law_ffheld_frame env frame ffcellsAX ffheld.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_flag_place ART_flag_set ART_flag_frames.
  intros c s s' m m' O sp' tp lo sp X FF (F1 & _) E' (-> & Σ & AR & FR & FL) HX.
  pose proof (flag_facts c s' m' O sp' tp lo E') as (G1 & G2 & _).
  destruct E' as
    (Σ' & AR' & MI' & ST' & LOSP' & SEG' & WIN' & CE1' & CE2' & BU' & INC' & FRS' & SC' & DYN' & TOP' & AL' & OSH'
       & CSH' & CBL' & FFS' & FFL' & FFSH' & FF5' & SPB' & ND').
  destruct ND' as (_ & _ & _ & _ & _ & FLG' & _).
  assert (KF : keptAX c (bv_unsigned sp) (rcX_flag c)).
  { right. right. right. exists (rcX_flag c, rcX_flag c + 1).
    split; [unfold ffcellsAX; right; left; reflexivity| cbn [fst snd]; lia]. }
  rewrite Forall_forall in HX.
  assert (OX : outside X (rcX_flag c))
    by (apply (HX (rcX_flag c, rcX_flag c + 1)); [unfold ffcellsAX; right; left; reflexivity| cbn [fst snd]; lia]).
  assert (B : 0 <= rcX_flag c < 2 ^ 64) by (unfold RTA_SEGTOP, UTOP in *; lia).
  destruct (F1 _ B KF OX) as [EQ _].
  pose proof (ART_flag_set Σ m (rcX_ff c) AR FR) as SET. rewrite FL in SET. rewrite <- EQ in SET.
  rewrite FLG' in SET.
  split; [reflexivity|]. exists Σ'. split; [exact AR'|].
  split; [exact (ART_flag_frames Σ' m' (rcX_ff c) AR' FF5' FRS' SET)| symmetry; exact FLG'].
Qed.

(** (LF9) the cells: the flag word in the slot's class-frame tail (G7: two cases), the flag byte with the runtime's
    metadata *)
Lemma AXL_ffcells_apart : law_ffcells_apart env client ffr ffcellsAX.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_flag_place ART_live_ff_apart.
  intros c s m O sp tp lo FF E (-> & F0 & F1).
  destruct (env_basic _ _ _ _ _ _ _ E) as (LOSP & SEG & TOP & SPB & BU & AL & OSH & FFS & FFL & ELO & FFC & STI & _).
  destruct (ff_two_cases c FFS) as (FS0 & FS1).
  pose proof (flag_facts c s m O sp tp lo E) as (G1 & G2 & G3 & G4 & G5).
  assert (SH : shad (rcX_ff c) + rta_ff_sh <= SHTOP)
    by (clear - F0 F1; unfold SHTOP, shad, SHB, rta_ff_sh, rta_ff_size, UTOP in *; Z.div_mod_to_equations; lia).
  assert (S0 : shad 0 <= shad (rcX_ff c))
    by (clear - FS0; unfold RTA_SEGTOP, shad, SHB in *; Z.div_mod_to_equations; lia).
  assert (CL : forall sp' A n, lo <= bv_unsigned sp' -> client c s sp' A n ->
            (rcX_ff c + 2048 <= A \/ A + n <= rcX_ff c + 2040) /\ (rcX_flag c + 1 <= A \/ A + n <= rcX_flag c)).
  { intros sp' A n Hlo ([[H1 H2]|[(q & k & Hq & H1 & H2)|[[H1 H2]|(Hn & H1 & H2)]]] & _ & _).
    - unfold rta_ff_cls in FFC. split; left; lia.
    - assert (IN : In (q, k) (map (oblk addr) O ++ rcX_live c)) by (apply in_or_app; right; exact Hq).
      destruct (caller_ff_apart c s m O sp tp lo q k E Hq) as [HA|HA]; unfold rta_ff_cls in HA;
        destruct (G4 q k IN) as [HB|HB]; split; lia.
    - unfold rta_ff_size in H2. unfold rta_ff_cls in G5. destruct G5 as [HB|HB]; split; lia.
    - unfold RTA_SEGTOP in *. split; right; lia. }
  unfold ffcellsAX. constructor; [| constructor; [| constructor]]; cbn [fst snd].
  - (* the flag-pointer word *)
    unfold rta_ff_size, rta_ff_sh, rta_ff_cls in *.
    split; [right; lia|]. split; [destruct FS1; [left| right]; lia|]. split; [lia|].
    split; [intros sp' A n Hlo Hc; destruct (CL sp' A n Hlo Hc) as [C1 _]; lia|].
    intros x Hx. pose proof (shad_lt_top x Hx) as (X1 & X2). destruct FS1; [left| right]; lia.
  - (* the flag byte *)
    unfold apart_shA in G3. cbn [fst snd] in G3. unfold rta_ff_size, rta_ff_sh, rta_ff_cls in *.
    split; [destruct G5; [left| right]; lia|]. split; [destruct G3; [left| right]; lia|]. split; [lia|].
    split; [intros sp' A n Hlo Hc; destruct (CL sp' A n Hlo Hc) as [_ C2]; lia|].
    intros x Hx. pose proof (shad_lt_top x Hx) as (X1 & X2). destruct G3; [left| right]; lia.
Qed.

(** r12's two new laws at RtEnvBX *)
Theorem AXL_r12_laws : law_ffheld_frame env frame ffcellsAX ffheld /\ law_ffcells_apart env client ffr ffcellsAX.
Proof. exact (conj AXL_ffheld_frame AXL_ffcells_apart). Qed.

End LawsAX.
