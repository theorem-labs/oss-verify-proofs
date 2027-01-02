(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtEnvBXLawsJK.v from ZL2W/RtEnvAXLawsJK.v, stage md5                                  *)
(** * ZL2W.RtEnvBXLawsJK — the BUDGET-INDEXED ghost link at RtEnvBX and its env-law companions (g-residue,           ;
                s4    on my        note harness-credit;       's GzCallJB r3 two links).  NEW.

    RT's malloc needs [length (rt_live Σ) < LIVE_MAX] and [mcost n <= rt_credit Σ], and the fake-stack malloc
    [1 <= rt_credit Σ] (W5A/A/RT_iface l.218 / l.382).  envAXS bounds neither, so the J link carries them:
      [glk k R Σ c s m O sp tp lo := envAXS Σ c s m O sp tp lo /\ k <= rt_credit Σ
                                     /\ length (rt_live Σ) <= R + length O].
    - [k], the CREDIT FLOOR: RT's credit is never refunded, so each call lowers it by the call's cost
      (malloc: [(glk k R) (glk (k - mcost n) R)]).
    - [R], the ROOM BASE: the runtime's live blocks OTHER than the walk's own [O] number at most R.  It is
      O-relative, so it is the SAME across every call (malloc adds one block to both sides, free removes one from
      both, an init adds its state's blocks to both, a lazy window joins the state's own blocks); an allocating
      call asks [R + length O + need <= LIVE_MAX] at its pre.
    Companions: RtEnvLawsJB's seven at [glk k R], proved as RtEnvAXLawsJ's are: [envGJ Σg ..] at [glk k R] IS envAX
    at the runtime predicate [ARTk Σg k R (length O) Σ m := ART Σ m /\ GHeq Σg Σ /\ k <= rt_credit Σ
    /\ length (rt_live Σ) <= R + length O] ([envk_iff]); law_perm keeps [length O] (Permutation_length).
    REV C NOT NEEDED: the credit conjunct sits HERE, in this file's two LA6 hypotheses (a shadow write keeps the
    credit), not in RtEnvBXLaws' rt_sameX, so the asan lock (r13 rev b) is untouched.  rt_sameX already keeps
    rt_live, so the room needs nothing new.
    The budget steps a twin needs ([glk_alloc_pre], [glk_step]) are at the end.  FREE's room step needs that
    RT_iface.live_remove drops at least the freed block (a stdpp-filter fact, left to the free twin). *)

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
  AsanUbsan.ZL2W.RtEnvLawsJB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.


Section LawsAXJK.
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

(** RtEnvBXLaws' runtime facts, as RtEnvAXLawsJ takes them; the two LA6 writes ALSO keep the credit *)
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
Hypothesis ART_stack_shadow_write_k : forall Σ m m' W L A n, ART Σ m -> 0 < n ->
  rt_sp0 Σ - STACK_WIN_X <= L -> L <= A -> A + n <= UTOP -> L mod 8 = 0 -> L <= rt_ceil Σ ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ART Σ' m' /\ sameX Σ Σ' /\ credit Σ' = credit Σ /\ L <= rt_ceil Σ' /\ rt_ceil Σ' <= UTOP.
Hypothesis ART_slot_shadow_write_k : forall Σ m m' W f, ART Σ m -> rt_slot5 Σ f ->
  munch W m m' -> sub_fp W [sha_of f rta_ff_size] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ART Σ' m' /\ sameX Σ Σ' /\ credit Σ' = credit Σ /\ rt_ceil Σ' = rt_ceil Σ.

(** ** the budget-indexed link *)
Definition glk (k R : Z) (Σ : rts) (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  glX Σ c s m O sp tp lo /\ k <= credit Σ /\ Z.of_nat (length (rt_live Σ)) <= R + Z.of_nat (length O).

Local Notation envGk k R := (GzCallJB.envGJ RT (glk k R)).

(** a lower floor and a larger room base are weaker *)
Lemma glk_mono : forall k k' R R' Σ c s m O sp tp lo, k' <= k -> R <= R' ->
  glk k R Σ c s m O sp tp lo -> glk k' R' Σ c s m O sp tp lo.
Proof. intros k k' R R' Σ c s m O sp tp lo H1 H2 (G & C & L). split; [exact G|]. split; lia. Qed.

Lemma envGk_mono : forall k k' R R' Σg c s m O sp tp lo, k' <= k -> R <= R' ->
  envGk k R Σg c s m O sp tp lo -> envGk k' R' Σg c s m O sp tp lo.
Proof.
  intros k k' R R' Σg c s m O sp tp lo H1 H2 (Σ & G & Q). exists Σ.
  split; [exact (glk_mono k k' R R' Σ c s m O sp tp lo H1 H2 G)| exact Q].
Qed.

(** the runtime predicate at a ghost, a floor, a room base and an owned count *)
Definition ARTk (Σg : rts) (k R : Z) (no : nat) (Σ : rts) (m : mem) : Prop :=
  ART Σ m /\ GzCallJB.GHeq RT Σg Σ /\ k <= credit Σ /\ Z.of_nat (length (rt_live Σ)) <= R + Z.of_nat no.

Local Notation envk Σg k R no := (envAX (St := St) addr rts (ARTk Σg k R no) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                                    rt_cstatic rt_flag5 rt_allowB).

Lemma envk_iff : forall k R Σg c s m O sp tp lo, envGk k R Σg c s m O sp tp lo <-> envk Σg k R (length O) c s m O sp tp lo.
Proof.
  intros k R Σg c s m O sp tp lo. split.
  - intros (Σ & ((A & Rs) & C & L) & G). exists Σ. exact (conj (conj A (conj G (conj C L))) Rs).
  - intros (Σ & (A & G & C & L) & Rs). exists Σ. exact (conj (conj (conj A Rs) (conj C L)) G).
Qed.

(** the facts at ARTk *)
Lemma placeK : forall Σg k R no Σ m p n, ARTk Σg k R no Σ m -> In (p, n) (rt_live Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Proof. intros Σg k R no Σ m p n (A & _). exact (ART_live_place Σ m p n A). Qed.

Lemma disjK : forall Σg k R no Σ m p n q k', ARTk Σg k R no Σ m -> In (p, n) (rt_live Σ) -> In (q, k') (rt_live Σ) ->
  (p, n) <> (q, k') -> p + n <= q \/ q + k' <= p.
Proof. intros Σg k R no Σ m p n q k' (A & _). exact (ART_live_disj Σ m p n q k' A). Qed.

Lemma flagK : forall Σg k R no Σ m f, ARTk Σg k R no Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 Σ - STACK_WIN_X /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Proof. intros Σg k R no Σ m f (A & _). exact (ART_flag_place Σ m f A). Qed.

Lemma ffapartK : forall Σg k R no Σ m p n f, ARTk Σg k R no Σ m -> In (p, n) (rt_live Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Proof. intros Σg k R no Σ m p n f (A & _). exact (ART_live_ff_apart Σ m p n f A). Qed.

Lemma uwriteK : forall Σg k R no Σ m m' W, ARTk Σg k R no Σ m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (uivX rts rt_live rt_sp0 rt_slot5 Σ) W -> Forall apart_shA W -> ARTk Σg k R no Σ m'.
Proof.
  intros Σg k R no Σ m m' W (A & Q) H1 H2 H3 H4 H5. split; [exact (ART_user_write Σ m m' W A H1 H2 H3 H4 H5)| exact Q].
Qed.

(** a move along rt_sameX that keeps the credit keeps ARTk's last three conjuncts *)
Lemma artk_move : forall Σg k R no Σ Σ' m', ART Σ' m' -> sameX Σ Σ' -> credit Σ' = credit Σ ->
  GzCallJB.GHeq RT Σg Σ /\ k <= credit Σ /\ Z.of_nat (length (rt_live Σ)) <= R + Z.of_nat no -> ARTk Σg k R no Σ' m'.
Proof.
  intros Σg k R no Σ Σ' m' AR (EL & _ & _ & _ & _ & _ & EA & HM) EC (G & C & L).
  split; [exact AR|]. split; [exact (GzCallJB.GHeq_step RT Σg Σ Σ' G EA HM)|].
  rewrite EC, EL. split; [exact C| exact L].
Qed.

Lemma stackK : forall Σg k R no Σ m m' W L A n, ARTk Σg k R no Σ m -> 0 < n ->
  rt_sp0 Σ - STACK_WIN_X <= L -> L <= A -> A + n <= UTOP -> L mod 8 = 0 -> L <= rt_ceil Σ ->
  munch W m m' -> sub_fp W [sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ARTk Σg k R no Σ' m' /\ sameX Σ Σ' /\ L <= rt_ceil Σ' /\ rt_ceil Σ' <= UTOP.
Proof.
  intros Σg k R no Σ m m' W L A n (AR & Q) H0 H1 H2 H3 H4 H5 H6 H7 H8 H9.
  destruct (ART_stack_shadow_write_k Σ m m' W L A n AR H0 H1 H2 H3 H4 H5 H6 H7 H8 H9) as (Σ' & AR' & SX & EC & C1 & C2).
  exists Σ'. split; [exact (artk_move Σg k R no Σ Σ' m' AR' SX EC Q)| exact (conj SX (conj C1 C2))].
Qed.

Lemma slotK : forall Σg k R no Σ m m' W f, ARTk Σg k R no Σ m -> rt_slot5 Σ f ->
  munch W m m' -> sub_fp W [sha_of f rta_ff_size] -> wmono psegs m m' -> mem_inv psegs m' ->
  exists Σ', ARTk Σg k R no Σ' m' /\ sameX Σ Σ' /\ rt_ceil Σ' = rt_ceil Σ.
Proof.
  intros Σg k R no Σ m m' W f (AR & Q) H0 H1 H2 H3 H4.
  destruct (ART_slot_shadow_write_k Σ m m' W f AR H0 H1 H2 H3 H4) as (Σ' & AR' & SX & EC & C).
  exists Σ'. split; [exact (artk_move Σg k R no Σ Σ' m' AR' SX EC Q)| exact (conj SX C)].
Qed.

(** ** the companions at [glk k R] *)
Section AtK.
Variables k R : Z.

Theorem AXJK_gl_env : RtEnvLawsJB.lawJ_gl_env RT env (glk k R).
Proof. intros Σ c s m O sp tp lo (H & _). exists Σ. exact H. Qed.

Theorem AXJK_perm : RtEnvLawsJB.lawJ_perm RT (glk k R).
Proof.
  intros Σg c s m O O' sp tp lo HP HG. apply envk_iff. apply envk_iff in HG.
  rewrite <- (Permutation_length HP).
  exact (AXL_perm (St := St) addr rts (ARTk Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic
           rt_flag5 rt_allowB c s m O O' sp tp lo HP HG).
Qed.

Theorem AXJK_own_write : RtEnvLawsJB.lawJ_own_write RT addr (glk k R).
Proof.
  intros Σg c s m m' O sp tp lo HG H1 H2 H3. apply envk_iff. apply envk_iff in HG.
  exact (proj1 (AXL_own_write (St := St) addr rts (ARTk Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                  rt_cstatic rt_flag5 rt_allowB (placeK Σg k R (length O)) (disjK Σg k R (length O))
                  (flagK Σg k R (length O)) (ffapartK Σg k R (length O)) (uwriteK Σg k R (length O))
                  c s m m' O sp tp lo HG H1 H2 H3)).
Qed.

Theorem AXJK_push : RtEnvLawsJB.lawJ_push RT addr (glk k R).
Proof.
  intros Σg c s m m' O sp sp' tp lo HG H0 H1 H2 H3. apply envk_iff. apply envk_iff in HG.
  exact (AXL_push (St := St) addr rts (ARTk Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic
           rt_flag5 rt_allowB (placeK Σg k R (length O)) (disjK Σg k R (length O)) (ffapartK Σg k R (length O))
           (uwriteK Σg k R (length O)) c s m m' O sp sp' tp lo HG H0 H1 H2 H3).
Qed.

(** law_pop: RtEnvAXLawsJ.AXJ_pop's text with the witness and its budget kept *)
Theorem AXJK_pop : RtEnvLawsJB.lawJ_pop RT env (glk k R).
Proof.
  intros Σg c s m O sp sp' tp lo s0 m0 O0 (Σ & (HS & CL) & G) HE0 Hsp STK.
  exists Σ. split; [split; [| exact CL]| exact G]. unfold envAXS in HS |- *.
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

Theorem AXJK_client_write : RtEnvLawsJB.lawJ_client_write RT (clientAX (St := St)) (glk k R).
Proof.
  intros Σg c s m m' O sp tp lo E n HG H0 H1 H2 H3. apply envk_iff. apply envk_iff in HG.
  exact (proj1 (AXL_client_write (St := St) addr rts (ARTk Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                  rt_cstatic rt_flag5 rt_allowB (placeK Σg k R (length O)) (uwriteK Σg k R (length O))
                  c s m m' O sp tp lo E n HG H0 H1 H2 H3)).
Qed.

Theorem AXJK_sha_own : RtEnvLawsJB.lawJ_sha_own RT (ffrAX (St := St)) (glk k R).
Proof.
  intros Σg c s m m' O sp tp lo A n W HG H0 H1 H2 H3 H4 H5. apply envk_iff. apply envk_iff in HG.
  exact (proj1 (AXL_sha_own (St := St) addr rts (ARTk Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                  rt_cstatic rt_flag5 rt_allowB rt_allowX ARTMX (stackK Σg k R (length O)) (slotK Σg k R (length O))
                  c s m m' O sp tp lo A n W HG H0 H1 H2 H3 H4 H5)).
Qed.

Theorem AXJK_cwl : RtEnvLawsJB.lawJ_cwl RT addr (clientAX (St := St)) (glk k R).
Proof.
  intros Σg c s m m' O sp tp lo Xc HG H0 H1 H2 H3. apply envk_iff. apply envk_iff in HG.
  exact (proj1 (AXL_cwl (St := St) addr rts (ARTk Σg k R (length O)) rt_live rt_frames rt_sp0 rt_ceil rt_slot5
                  rt_cstatic rt_flag5 rt_allowB (placeK Σg k R (length O)) (disjK Σg k R (length O))
                  (flagK Σg k R (length O)) (ffapartK Σg k R (length O)) (uwriteK Σg k R (length O))
                  c s m m' O sp tp lo Xc HG H0 H1 H2 H3)).
Qed.

Theorem AXJK_env_laws : RtEnvLawsJB.env_lawsJ RT addr env (clientAX (St := St)) (ffrAX (St := St)) (glk k R).
Proof.
  split; [exact AXJK_gl_env|]. split; [exact AXJK_perm|]. split; [exact AXJK_own_write|]. split; [exact AXJK_push|].
  split; [exact AXJK_pop|]. split; [exact AXJK_client_write|]. split; [exact AXJK_sha_own| exact AXJK_cwl].
Qed.
End AtK.

(** ** the budget steps a callee twin needs *)

(** an allocating call's RT premises, from the link and the call's budget premises (malloc: cst := mcost n,
    need := 1; the fake-stack malloc: cst := 1, need := 0) *)
Lemma glk_alloc_pre : forall k R Σ c s m O sp tp lo cst need, glk k R Σ c s m O sp tp lo ->
  cst <= k -> R + Z.of_nat (length O) + need <= RT_iface.LIVE_MAX ->
  cst <= credit Σ /\ Z.of_nat (length (rt_live Σ)) + need <= RT_iface.LIVE_MAX.
Proof. intros k R Σ c s m O sp tp lo cst need (_ & C & L) H1 H2. split; lia. Qed.

(** a call that spends at most [cst] and grows the runtime's live list by no more than the owned list keeps the link
    at [k - cst] (malloc: one block on both sides; free: one off both; an init: its state's blocks on both) *)
Lemma glk_step : forall k R Σ Σ' c s m O sp tp lo c' s' m' O' sp' tp' lo' cst,
  glk k R Σ c s m O sp tp lo -> glX Σ' c' s' m' O' sp' tp' lo' ->
  credit Σ - cst <= credit Σ' ->
  Z.of_nat (length (rt_live Σ')) - Z.of_nat (length O') <= Z.of_nat (length (rt_live Σ)) - Z.of_nat (length O) ->
  glk (k - cst) R Σ' c' s' m' O' sp' tp' lo'.
Proof. intros k R Σ Σ' c s m O sp tp lo c' s' m' O' sp' tp' lo' cst (_ & C & L) G' H1 H2. split; [exact G'|]. split; lia. Qed.

End LawsAXJK.
