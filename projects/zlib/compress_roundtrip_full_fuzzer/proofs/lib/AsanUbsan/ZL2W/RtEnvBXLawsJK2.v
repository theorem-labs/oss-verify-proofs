(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtEnvBXLawsJK2.v from ZL2W/RtEnvAXLawsJK2.v, stage md5                                  *)
(** * ZL2W.RtEnvBXLawsJK2 — the K link at RtEnvBX with the stack CEILING kept at USTACK_TOP (g-residue,           ;
                 A1 adopted through "rt_vsh = []" in my K link, resting on FSFRESH).  NEW.

    [glk2 k R Σ .. := RtEnvBXLawsJK.glk k R Σ .. /\ rt_ceil Σ = USTACK_TOP].  At the instance rt_ceil is
    2^47 - 8 length rt_vsh, so the conjunct is rt_vsh = [], and it gives every callee sp <= rt_ceil (za_env's last
    conjunct;               's SPCEIL), since envAX has sp <= rcX_b c <= UTOP.
    It is kept by every law the fake-arm walks use: user and client writes keep the runtime state; the fake slot's
    shadow write keeps rt_ceil (ART_slot_shadow_write_k); push / pop / perm keep the state.  It is NOT kept by the
    REAL-frame shadow write (LA6's stack case lowers the ceiling), so the companion bundle is RtEnvLawsJ2B.env_lawsJ2,
    whose shadow law is the fake slot's only ([AXL_sha_own_ff], RtEnvBXLaws' AXL_sha_own without its stack case).
    [envk2_iff]: envGJ (glk2 k R) Σg .. IS envAX at [ARTk2 Σg k R (length O) := ARTk .. /\ rt_ceil Σ = USTACK_TOP].
    The budget steps (glk2_mono, glk2_alloc_pre, glk2_step) are RtEnvBXLawsJK's with the ceiling carried. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvBXLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtEnvLawsJB AsanUbsan.ZL2W.RtEnvLawsJ2B AsanUbsan.ZL2W.RtEnvBXLawsJK.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation USTACK_TOP :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.USTACK_TOP.

(** ** LA6 at the fake slot only, at any runtime predicate: AXL_sha_own's slot branch *)
Section GenSlot.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
Variable rt_allowX : rts -> list (Z * Z).
Variable ARTMX : rts -> Model -> Prop.

Local Notation env := (envAX (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5
                        rt_allowB).
Local Notation sameX := (rt_sameX rts rt_live rt_frames rt_sp0 rt_slot5 rt_flag5 rt_allowB rt_allowX ARTMX).

Hypothesis ART_slot_shadow_write : forall Σ m m' W f, ART Σ m -> rt_slot5 Σ f ->
  munch W m m' -> sub_fp W [sha_of f rta_ff_size] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ART Σ' m' /\ sameX Σ Σ' /\ rt_ceil Σ' = rt_ceil Σ.

Lemma AXL_sha_own_ff : forall c s m m' O sp tp lo A n W,
  env c s m O sp tp lo -> 0 < n -> (ffrAX (St := St) c s A /\ n = rta_ff_size) ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frameAX (St := St) c s s m m' sp W.
Proof using St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB rt_allowX ARTMX ART_slot_shadow_write.
  intros c s m m' O sp tp lo A n W
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) N0 ((-> & F0 & F1) & ->) MU SUB WM MI'.
  assert (MU1 : munch [sha_of (rcX_ff c) rta_ff_size] m m') by (eapply munch_weaken; [exact SUB| exact MU]).
  destruct (ART_slot_shadow_write Σ m m' W (rcX_ff c) AR (slot_cases rts rt_frames rt_slot5 Σ c FRS FF5)
              MU SUB WM MI') as (Σ' & AR' & (SL & SF & SS & S5 & SFL & SAB & _ & _) & C).
  pose proof (proj1 (ff_two_cases c FFS)) as HA1.
  assert (HIMG : Forall img_apartA [sha_of (rcX_ff c) rta_ff_size]).
  { constructor; [| constructor]. unfold img_apartA, sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, UTOP in *. Z.div_mod_to_equations. lia. }
  assert (HTBL : Forall tbl_apartA [sha_of (rcX_ff c) rta_ff_size]).
  { constructor; [| constructor]. unfold tbl_apartA, sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, rta_strategy_tbl, UTOP in *. Z.div_mod_to_equations. lia. }
  split.
  - exists Σ'. split; [exact AR'|]. split; [exact MI'|]. split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|].
    split; [exact LOSP|]. split; [exact SEG|]. split; [rewrite SS; exact WIN|]. split; [rewrite C; exact CE1|].
    split; [rewrite C; exact CE2|].
    split; [exact BU|]. split; [rewrite SL; exact INC|]. split; [rewrite SF; exact FRS|].
    split; [exact (sha_consts_munch _ m m' SC MU1 HIMG HTBL)|]. split; [exact DYN|]. split; [exact TOP|].
    split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|].
    split; [exact FFL|]. split; [exact FFSH|]. split; [exact (S5 _ FF5)|]. split; [exact SPB|].
    destruct ND as (ND1 & ELO & FFC & STI & TPA & FLG & ALB & LIBm & SPB0).
    split; [exact ND1|]. split; [exact ELO|]. split; [exact FFC|]. split; [exact STI|]. split; [exact TPA|].
    split; [rewrite SFL; exact FLG|]. split; [exact (SAB ALB)|]. split; [exact (LIB_A_munchX _ m m' LIBm MU1 HIMG)| rewrite SS; exact SPB0].
  - apply (frame_of_munch c s m m' sp W W MU WM); [intros a _ _ Ho; exact Ho| intros a _ _ _ Ho; exact Ho].
Qed.
End GenSlot.

Section LawsAXJK2.
Context {St ptr : Type}.
Variable RT : RT_iface.rt_sig.
Local Notation rts := (RT_iface.rts RT).
Local Notation credit := (RT_iface.rt_credit RT).
Variable addr : ptr -> Z.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
Local Notation rt_allowX := (RT_iface.rt_allow RT).
Local Notation ARTMX := (RT_iface.ARTM RT).

Local Notation env := (envAX (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5
                        rt_allowB).
Local Notation glX := (envAXS (St := St) addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5
                        rt_allowB).
Local Notation sameX := (rt_sameX rts rt_live rt_frames rt_sp0 rt_slot5 rt_flag5 rt_allowB rt_allowX ARTMX).
Local Notation glk := (RtEnvBXLawsJK.glk (St := St) RT addr ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic
                        rt_flag5 rt_allowB).
Local Notation ARTk := (RtEnvBXLawsJK.ARTk RT ART rt_live).

(** RtEnvBXLawsJK's runtime facts, less the real-frame stack write *)
Hypothesis ART_live_place : forall Σ m p n, ART Σ m -> In (p, n) (rt_live Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_live_disj : forall Σ m p n q k, ART Σ m -> In (p, n) (rt_live Σ) -> In (q, k) (rt_live Σ) ->
  (p, n) <> (q, k) -> p + n <= q \/ q + k <= p.
Hypothesis ART_flag_place : forall Σ m f, ART Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART Σ m -> In (p, n) (rt_live Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Hypothesis ART_user_write : forall Σ m m' W, ART Σ m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (uivX rts rt_live rt_sp0 rt_slot5 Σ) W -> Forall apart_shA W -> ART Σ m'.
Hypothesis ART_slot_shadow_write_k : forall Σ m m' W f, ART Σ m -> rt_slot5 Σ f ->
  munch W m m' -> sub_fp W [sha_of f rta_ff_size] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ART Σ' m' /\ sameX Σ Σ' /\ credit Σ' = credit Σ /\ rt_ceil Σ' = rt_ceil Σ.

(** ** the link with the ceiling *)
Definition glk2 (k R : Z) (Σ : rts) (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  glk k R Σ c s m O sp tp lo /\ rt_ceil Σ = USTACK_TOP.

Local Notation envGk2 k R := (GzCallJB.envGJ RT (glk2 k R)).

Lemma glk2_glk : forall k R Σ c s m O sp tp lo, glk2 k R Σ c s m O sp tp lo -> glk k R Σ c s m O sp tp lo.
Proof. intros k R Σ c s m O sp tp lo (G & _). exact G. Qed.

Lemma glk2_ceil : forall k R Σ c s m O sp tp lo, glk2 k R Σ c s m O sp tp lo -> rt_ceil Σ = USTACK_TOP.
Proof. intros k R Σ c s m O sp tp lo (_ & C). exact C. Qed.

(** the call's sp is at or below the ceiling (za_env's last conjunct, SPCEIL) *)
Lemma glk2_sp_ceil : forall k R Σ c s m O sp tp lo, glk2 k R Σ c s m O sp tp lo -> bv_unsigned sp <= rt_ceil Σ.
Proof.
  intros k R Σ c s m O sp tp lo ((HS & _ & _) & C). rewrite C.
  destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & CB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPB & _).
  unfold UTOP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.USTACK_TOP in *. lia.
Qed.

Lemma glk2_mono : forall k k' R R' Σ c s m O sp tp lo, k' <= k -> R <= R' ->
  glk2 k R Σ c s m O sp tp lo -> glk2 k' R' Σ c s m O sp tp lo.
Proof.
  intros k k' R R' Σ c s m O sp tp lo H1 H2 (G & C). split; [| exact C].
  exact (RtEnvBXLawsJK.glk_mono (St := St) RT addr ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5
           rt_allowB k k' R R' Σ c s m O sp tp lo H1 H2 G).
Qed.

Lemma envGk2_mono : forall k k' R R' Σg c s m O sp tp lo, k' <= k -> R <= R' ->
  envGk2 k R Σg c s m O sp tp lo -> envGk2 k' R' Σg c s m O sp tp lo.
Proof.
  intros k k' R R' Σg c s m O sp tp lo H1 H2 (Σ & G & Q). exists Σ.
  split; [exact (glk2_mono k k' R R' Σ c s m O sp tp lo H1 H2 G)| exact Q].
Qed.

(** the runtime predicate: ARTk plus the ceiling *)
Definition ARTk2 (Σg : rts) (k R : Z) (no : nat) (Σ : rts) (m : mem) : Prop :=
  ARTk Σg k R no Σ m /\ rt_ceil Σ = USTACK_TOP.

Local Notation envk2 Σg k R no := (envAX (St := St) addr rts (ARTk2 Σg k R no) rt_live rt_frames rt_sp0 rt_ceil
                                     rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Lemma envk2_iff : forall k R Σg c s m O sp tp lo,
  envGk2 k R Σg c s m O sp tp lo <-> envk2 Σg k R (length O) c s m O sp tp lo.
Proof.
  intros k R Σg c s m O sp tp lo. split.
  - intros (Σ & (((A & Rs) & C & L) & CE) & G). exists Σ. exact (conj (conj (conj A (conj G (conj C L))) CE) Rs).
  - intros (Σ & ((A & G & C & L) & CE) & Rs). exists Σ. exact (conj (conj (conj (conj A Rs) (conj C L)) CE) G).
Qed.

Lemma artk2_art : forall Σg k R no Σ m, ARTk2 Σg k R no Σ m -> ART Σ m.
Proof. intros Σg k R no Σ m ((A & _) & _). exact A. Qed.

(** the facts at ARTk2 *)
Lemma placeK2 : forall Σg k R no Σ m p n, ARTk2 Σg k R no Σ m -> In (p, n) (rt_live Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Proof. intros Σg k R no Σ m p n A. exact (ART_live_place Σ m p n (artk2_art _ _ _ _ _ _ A)). Qed.

Lemma disjK2 : forall Σg k R no Σ m p n q k', ARTk2 Σg k R no Σ m -> In (p, n) (rt_live Σ) -> In (q, k') (rt_live Σ) ->
  (p, n) <> (q, k') -> p + n <= q \/ q + k' <= p.
Proof. intros Σg k R no Σ m p n q k' A. exact (ART_live_disj Σ m p n q k' (artk2_art _ _ _ _ _ _ A)). Qed.

Lemma flagK2 : forall Σg k R no Σ m f, ARTk2 Σg k R no Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Proof. intros Σg k R no Σ m f A. exact (ART_flag_place Σ m f (artk2_art _ _ _ _ _ _ A)). Qed.

Lemma ffapartK2 : forall Σg k R no Σ m p n f, ARTk2 Σg k R no Σ m -> In (p, n) (rt_live Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Proof. intros Σg k R no Σ m p n f A. exact (ART_live_ff_apart Σ m p n f (artk2_art _ _ _ _ _ _ A)). Qed.

Lemma uwriteK2 : forall Σg k R no Σ m m' W, ARTk2 Σg k R no Σ m -> munch W m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Forall (uivX rts rt_live rt_sp0 rt_slot5 Σ) W -> Forall apart_shA W -> ARTk2 Σg k R no Σ m'.
Proof.
  intros Σg k R no Σ m m' W ((A & Q) & CE) H1 H2 H3 H4 H5.
  split; [split; [exact (ART_user_write Σ m m' W A H1 H2 H3 H4 H5)| exact Q]| exact CE].
Qed.

(** the slot write keeps the ceiling, the credit and (rt_sameX) the live list, so ARTk2 *)
Lemma slotK2 : forall Σg k R no Σ m m' W f, ARTk2 Σg k R no Σ m -> rt_slot5 Σ f ->
  munch W m m' -> sub_fp W [sha_of f rta_ff_size] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ARTk2 Σg k R no Σ' m' /\ sameX Σ Σ' /\ rt_ceil Σ' = rt_ceil Σ.
Proof.
  intros Σg k R no Σ m m' W f ((AR & GH & CK & RM) & CE) H0 H1 H2 H3 H4.
  destruct (ART_slot_shadow_write_k Σ m m' W f AR H0 H1 H2 H3 H4) as (Σ' & AR' & SX & EC & C).
  exists Σ'. split; [| exact (conj SX C)].
  pose proof SX as (EL & _ & _ & _ & _ & _ & EA & HM).
  split; [| rewrite C; exact CE].
  split; [exact AR'|]. split; [exact (GzCallJB.GHeq_step RT Σg Σ Σ' GH EA HM)|].
  rewrite EC, EL. split; [exact CK| exact RM].
Qed.

(** ** the companions at [glk2 k R]: RtEnvLawsJ2B.env_lawsJ2 *)
Section AtK2.
Variables k R : Z.

Theorem AXJK2_gl_env : RtEnvLawsJB.lawJ_gl_env RT env (glk2 k R).
Proof. intros Σ c s m O sp tp lo ((H & _) & _). exists Σ. exact H. Qed.

Theorem AXJK2_perm : RtEnvLawsJB.lawJ_perm RT (glk2 k R).
Proof.
  intros Σg c s m O O' sp tp lo HP HG. apply envk2_iff. apply envk2_iff in HG.
  rewrite <- (Permutation_length HP).
  exact (AXL_perm (St := St) addr rts (ARTk2 Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic
           rt_flag5 rt_allowB c s m O O' sp tp lo HP HG).
Qed.

Theorem AXJK2_own_write : RtEnvLawsJB.lawJ_own_write RT addr (glk2 k R).
Proof.
  intros Σg c s m m' O sp tp lo HG H1 H2 H3. apply envk2_iff. apply envk2_iff in HG.
  exact (proj1 (AXL_own_write (St := St) addr rts (ARTk2 Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                  rt_cstatic rt_flag5 rt_allowB (placeK2 Σg k R (length O)) (disjK2 Σg k R (length O))
                  (flagK2 Σg k R (length O)) (ffapartK2 Σg k R (length O)) (uwriteK2 Σg k R (length O))
                  c s m m' O sp tp lo HG H1 H2 H3)).
Qed.

Theorem AXJK2_push : RtEnvLawsJB.lawJ_push RT addr (glk2 k R).
Proof.
  intros Σg c s m m' O sp sp' tp lo HG H0 H1 H2 H3. apply envk2_iff. apply envk2_iff in HG.
  exact (AXL_push (St := St) addr rts (ARTk2 Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic
           rt_flag5 rt_allowB (placeK2 Σg k R (length O)) (disjK2 Σg k R (length O)) (ffapartK2 Σg k R (length O))
           (uwriteK2 Σg k R (length O)) c s m m' O sp sp' tp lo HG H0 H1 H2 H3).
Qed.

(** law_pop: RtEnvBXLawsJK.AXJK_pop's text, the ceiling carried with the witness *)
Theorem AXJK2_pop : RtEnvLawsJB.lawJ_pop RT env (glk2 k R).
Proof.
  intros Σg c s m O sp sp' tp lo s0 m0 O0 (Σ & ((HS & CL) & CE) & G) HE0 Hsp STK.
  exists Σ. split; [split; [split; [| exact CL]| exact CE]| exact G]. unfold envAXS in HS |- *.
  destruct HS as (AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND).
  destruct HE0 as
    (Σ0 & _ & _ & _ & LOSP0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPB0 & _).
  split; [exact AR|]. split; [exact MI|].
  split; [exact (stk_merge psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  split; [lia|]. split; [exact SEG|]. split; [exact WIN|]. split; [exact CE1|]. split; [exact CE2|].
  split; [exact BU|]. split; [exact INC|]. split; [exact FRS|]. split; [exact SC|]. split; [exact DYN|].
  split; [exact TOP|]. split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|].
  split; [exact FFS|]. split; [exact FFL|]. split; [exact FFSH|]. split; [exact FF5|]. split; [exact SPB0| exact ND].
Qed.

Theorem AXJK2_client_write : RtEnvLawsJB.lawJ_client_write RT (clientAX (St := St)) (glk2 k R).
Proof.
  intros Σg c s m m' O sp tp lo E n HG H0 H1 H2 H3. apply envk2_iff. apply envk2_iff in HG.
  exact (proj1 (AXL_client_write (St := St) addr rts (ARTk2 Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil
                  rt_slot5 rt_cstatic rt_flag5 rt_allowB (placeK2 Σg k R (length O)) (uwriteK2 Σg k R (length O))
                  c s m m' O sp tp lo E n HG H0 H1 H2 H3)).
Qed.

Theorem AXJK2_sha_own_ff : RtEnvLawsJ2B.lawJ_sha_own_ff RT (ffrAX (St := St)) (glk2 k R).
Proof.
  intros Σg c s m m' O sp tp lo A n W HG H0 H1 H2 H3 H4 H5. apply envk2_iff. apply envk2_iff in HG.
  exact (proj1 (AXL_sha_own_ff (St := St) addr rts (ARTk2 Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil
                  rt_slot5 rt_cstatic rt_flag5 rt_allowB rt_allowX ARTMX (slotK2 Σg k R (length O))
                  c s m m' O sp tp lo A n W HG H0 H1 H2 H3 H4 H5)).
Qed.

Theorem AXJK2_cwl : RtEnvLawsJB.lawJ_cwl RT addr (clientAX (St := St)) (glk2 k R).
Proof.
  intros Σg c s m m' O sp tp lo Xc HG H0 H1 H2 H3. apply envk2_iff. apply envk2_iff in HG.
  exact (proj1 (AXL_cwl (St := St) addr rts (ARTk2 Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                  rt_cstatic rt_flag5 rt_allowB (placeK2 Σg k R (length O)) (disjK2 Σg k R (length O))
                  (flagK2 Σg k R (length O)) (ffapartK2 Σg k R (length O)) (uwriteK2 Σg k R (length O))
                  c s m m' O sp tp lo Xc HG H0 H1 H2 H3)).
Qed.

Theorem AXJK2_env_laws : RtEnvLawsJ2B.env_lawsJ2 RT addr env (clientAX (St := St)) (ffrAX (St := St)) (glk2 k R).
Proof using St ptr RT addr ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write ART_slot_shadow_write_k k R.
  split; [exact AXJK2_gl_env|]. split; [exact AXJK2_perm|]. split; [exact AXJK2_own_write|].
  split; [exact AXJK2_push|]. split; [exact AXJK2_pop|]. split; [exact AXJK2_client_write|].
  split; [exact AXJK2_sha_own_ff| exact AXJK2_cwl].
Qed.
End AtK2.

(** ** the budget steps *)
Lemma glk2_alloc_pre : forall k R Σ c s m O sp tp lo cst need, glk2 k R Σ c s m O sp tp lo ->
  cst <= k -> R + Z.of_nat (length O) + need <= RT_iface.LIVE_MAX ->
  cst <= credit Σ /\ Z.of_nat (length (rt_live Σ)) + need <= RT_iface.LIVE_MAX.
Proof.
  intros k R Σ c s m O sp tp lo cst need (G & _) H1 H2.
  exact (RtEnvBXLawsJK.glk_alloc_pre (St := St) RT addr ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic
           rt_flag5 rt_allowB k R Σ c s m O sp tp lo cst need G H1 H2).
Qed.

(** a call that spends at most [cst], grows the live list by no more than the owned list, and keeps the ceiling keeps
    the link at [k - cst] *)
Lemma glk2_step : forall k R Σ Σ' c s m O sp tp lo c' s' m' O' sp' tp' lo' cst,
  glk2 k R Σ c s m O sp tp lo -> glX Σ' c' s' m' O' sp' tp' lo' ->
  credit Σ - cst <= credit Σ' ->
  Z.of_nat (length (rt_live Σ')) - Z.of_nat (length O') <= Z.of_nat (length (rt_live Σ)) - Z.of_nat (length O) ->
  rt_ceil Σ' = rt_ceil Σ ->
  glk2 (k - cst) R Σ' c' s' m' O' sp' tp' lo'.
Proof.
  intros k R Σ Σ' c s m O sp tp lo c' s' m' O' sp' tp' lo' cst (G & CE) G' H1 H2 H3.
  split; [| rewrite H3; exact CE].
  exact (RtEnvBXLawsJK.glk_step (St := St) RT addr ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5
           rt_allowB k R Σ Σ' c s m O sp tp lo c' s' m' O' sp' tp' lo' cst G G' H1 H2).
Qed.

End LawsAXJK2.

(** ** the release relation is not trivial (           a PROVED lemma at the instance, not an assumption).  The fsm
    spec's decline branch gives [forall s1 m1, ffrel s1 m1]; at AX that is false as soon as some memory carries no
    runtime state, the one runtime fact named here (at RT_B: a memory without the fake stack's flag bytes) *)
Section FfrelAX.
Context {St : Type}.
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_frames : rts -> list (Z * nat).
Hypothesis ART_none : exists m : mem, forall Σ, ~ ART Σ m.

Lemma ffrelAX_nonvac : forall s : St, exists m, ~ ffrelAX (St := St) rts ART rt_frames s m.
Proof using St rts ART rt_frames ART_none. intros s. destruct ART_none as (m & HN). exists m. intros (Σ & AR & _). exact (HN Σ AR). Qed.
End FfrelAX.
