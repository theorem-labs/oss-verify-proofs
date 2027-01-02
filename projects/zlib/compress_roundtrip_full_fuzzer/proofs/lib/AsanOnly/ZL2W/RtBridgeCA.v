(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtBridgeCA — the J-level bridges RTCA -> RTBA for the zlib calls made with a fake frame live (       ,
                ;           s1 route (ii), the J route ruled           s1;           's        census).  NEW.
    uncompress2 / compress2 / inflate push a class 0 / 2 fake frame (__asan_stack_malloc_k), which no RTBA state can
    hold (RTBA's frames are class 5 only), so their J proofs run at RTCA (      's W5D/RtcArA: RTC with the A5 link),
    where every V-class contract is proved.  This text carries those J statements back to RTBA, by       's boundary
    lemmas (RtcArA (B0)-(B2)):
    - [JM_CA_BA]: JM is the same judgment at RTBA and RTCA (its only runtime part, the ghost GH = ASTA, reads rt_allow
      and ARTM, which are the same at both: (B0), by conversion);
    - [after_CA_BA_gen]: an RTCA after state whose frames equal the caller's RTBA frames holds no A frame (A frames are
      class 0 / 1 / 2, RTBA's class 5), so it is an RTBA state again;
    - [uncompress2_J_CA_BA] / [compress2_J_CA_BA] / [inflate_J_CA_BA]: the pre goes BA -> CA, the post CA -> BA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtU2J0
  AsanOnly.ZL2W.RtC2JS AsanOnly.ZL2W.RtInflJS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbArA AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AB.RT_B AsanOnly.W5AB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zc_iface
  AsanOnly.W5A.A.Zlib_iface.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section BridgeJ.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.RTCA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St : Type}.

(** (B0) JM at RTCA is JM at RTBA: the states are both rtsB, and the ghost ASTA reads only rt_allow / ARTM *)
Lemma JM_CA_BA : forall {A} (act : @M St A) s (Q : A -> St -> rts RTCA -> machine_state -> Prop) (Σ : rts RTCA) ms,
  JM step nexit silent MR RTCA act s Q Σ ms -> JM step nexit silent MR RTBA act s Q Σ ms.
Proof. intros A act s Q Σ ms H. exact H. Qed.
End BridgeJ.

(** ** uncompress2's J statement, RTCA -> RTBA (the caller's pre is an RTBA state; the call runs at RTCA; its post
    keeps rt_frames, so the after state holds no A frame and is an RTBA state again) *)
Section BridgeU2.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbArA.RTBA CE__ AR__
  LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.RTCA CE__ AR__
  LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.

(** RTBA's frames are class-5 slots; with at most one, they sit inside one [(ff, 5)] *)
Lemma frames_BA_held : forall (Σ : rts RTBA), (length (rt_frames RTBA Σ) <= 1)%nat ->
  exists ff, incl (rt_frames RTBA Σ) [(ff, 5%nat)].
Proof.
  intros Σ HL. cbn [rt_frames OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbArA.RTBA] in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RT_B.frames_B Σ) as [|[f k] [|x r]]
    eqn:E.
  - exists 0. intros y Hy. destruct Hy.
  - exists f. assert (Hk : k = 5%nat).
    { assert (Hin : In (f, k) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RT_B.frames_B Σ))
      by (rewrite E; left; reflexivity).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RT_B.frames_B in Hin. apply
        in_map_iff in Hin.
      destruct Hin as (p & Ep & _). inversion Ep. reflexivity. }
    subst k. intros y Hy. exact Hy.
  - cbn in HL. lia.
Qed.

(** the after state of an RTCA call whose frames equal an RTBA state's is an RTBA state, with the same frames *)
Lemma after_CA_BA : forall (Σ Σ' : rts RTBA) (m m' : mem), ART RTBA Σ m -> (length (rt_frames RTBA Σ) <= 1)%nat ->
  ART RTCA Σ' m' -> rt_frames RTCA Σ' = rt_frames RTCA Σ ->
  ART RTBA Σ' m' /\ rt_frames RTBA Σ' = rt_frames RTBA Σ.
Proof.
  intros Σ Σ' m m' HA HL HA' EF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_frames Σ m HA) as E0.
  destruct (frames_BA_held Σ HL) as (ff & Hinc).
  assert (Hinc' : incl (rt_frames RTCA Σ') [(ff, 5%nat)]) by (rewrite EF, E0; exact Hinc).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_CA_held Σ' m' ff HA' Hinc')
    as (HB & E1).
  split; [exact HB|]. rewrite <- E1, EF, E0. reflexivity.
Qed.

(** the same with no bound on the frames: an RTCA after state whose frames equal an RTBA state's (class-5 slots only)
    holds no A frame, since A frames are of class 0 / 1 / 2 (RTC_rec.ART_A_frames_cls) *)
Lemma after_CA_BA_gen : forall (Σ Σ' : rts RTBA) (m m' : mem), ART RTBA Σ m ->
  ART RTCA Σ' m' -> rt_frames RTCA Σ' = rt_frames RTCA Σ ->
  ART RTBA Σ' m' /\ rt_frames RTBA Σ' = rt_frames RTBA Σ.
Proof.
  intros Σ Σ' m m' HA HA' EF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_frames Σ m HA) as E0.
  assert (EA : frames (fst Σ') = []).
  { destruct (frames (fst Σ')) as [|[f k] r] eqn:E; [reflexivity|]. exfalso.
    assert (Hin : In (f, k) (rt_frames RTCA Σ')).
    { change (rt_frames RTCA Σ') with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RTC_rec.frames_C Σ').
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RTC_rec.frames_C. rewrite E. left.
        reflexivity. }
    rewrite EF, E0 in Hin.
    change (rt_frames RTBA Σ) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RT_B.frames_B
      Σ) in Hin.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RT_B.frames_B in Hin. apply in_map_iff
      in Hin.
    destruct Hin as (p & Ep & _). injection Ep as _ Ek. subst k.
    assert (HinA : In (f, 5%nat) (frames (fst Σ'))) by (rewrite E; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RTC_rec.ART_A_frames_cls (fst Σ')
      m' f 5%nat
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AB.RTC_rec.ART_C_A Σ' m' (proj1
                  HA')) HinA) as [Hk|[Hk|Hk]];
      discriminate Hk. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_CA_BA Σ' m' HA' EA) as
    HB'.
  split; [exact HB'|].
  rewrite <- (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_frames Σ' m' HB'), EF,
    E0. reflexivity.
Qed.

Theorem uncompress2_J_CA_BA : forall cu u2win,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J0.uncompress2_JMstmtF step nexit silent MR
    RTCA cu u2win ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J0.uncompress2_JMstmtF step nexit silent MR
    RTBA cu u2win.
Proof.
  intros cu u2win H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J0.uncompress2_JMstmtF in *.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U dlen
    PL C slen PS src uc lo s E0 E1 E2 E3 ET ER BU LU PU LIVU ZPL BC FC LC PC INC SEP ZPS SEPS DL SL ENV ZCH LV CR.
  pose proof ENV as (HA & HMI & HSTK & HL1 & HL2 & HT & HM16 & HSP0 & HLEN & HCEIL).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_frames Σ m HA) as EF.
  assert (ENV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zc_iface.zhc_env RTCA Σ m sp lo
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zc_iface.ZHC_WRAP_STACK).
  { split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_CA Σ m HA)|].
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HL1|]. split; [exact HL2|]. split; [exact HT|].
    split; [exact HM16|]. split; [exact HSP0|]. split; [rewrite EF; exact HLEN| exact HCEIL]. }
  assert (ZC : forall P v, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zc_iface.zlen_cell
    RTBA Σ m P v ->
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zc_iface.zlen_cell RTCA Σ m P
                   v).
  { intros P v (Z1 & Z2 & Z3 & Z4). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
    rewrite EF. exact Z4. }
  pose proof (H Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U
                dlen PL C slen PS src uc lo s E0 E1 E2 E3 ET ER BU LU PU LIVU (ZC _ _ ZPL) BC FC LC PC INC SEP
                (ZC _ _ ZPS) SEPS DL SL ENV' ZCH LV CR) as HJ.
  apply (JM_CA_BA step nexit silent MR) in HJ.
  eapply (JM_mono step nexit silent MR RTBA); [exact HJ|].
  intros [[uret outb] slen'] s' Σ' ms' HP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J0.u2J_postR in HP |- *.
  destruct HP as ((m' & RET & (HA' & MI' & STK') & PRES & HR) & ELV & EFR & ESP & ECR & EPS).
  destruct (after_CA_BA Σ Σ' m m' HA HLEN HA' EFR) as (HB' & EFB).
  split.
  - exists m'. split; [exact RET|]. split; [exact (conj HB' (conj MI' STK'))|].
    split; [rewrite <- EF; exact PRES| exact HR].
  - split; [exact ELV|]. split; [exact EFB|]. split; [exact ESP|]. split; [exact ECR| exact EPS].
Qed.

(** compress2's J statement, RTCA -> RTBA: the same argument (its pre: zlen_cell / zhc_env; its post: c2J_post) *)
Theorem compress2_J_CA_BA : forall cu u2win,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.compress2_JStmt step nexit silent MR
    RTCA cu u2win ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.compress2_JStmt step nexit silent MR
    RTBA cu u2win.
Proof.
  intros cu u2win H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.compress2_JStmt in *.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C cl PL
    NI n lv src oldc lo s E0 E1 E2 E3 E4 ET BC LC PC LIVC SHC ZPL BN FN LN PN INN SEP NB CLB LVB ENV LIB LV CR.
  pose proof ENV as (HA & HMI & HSTK & HL1 & HL2 & HT & HM16 & HSP0 & HLEN & HCEIL).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_frames Σ m HA) as EF.
  assert (ENV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zc_iface.zhc_env RTCA Σ m sp lo
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.ZC2J_STACK).
  { split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_CA Σ m HA)|].
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HL1|]. split; [exact HL2|]. split; [exact HT|].
    split; [exact HM16|]. split; [exact HSP0|]. split; [rewrite EF; exact HLEN| exact HCEIL]. }
  assert (ZPL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zc_iface.zlen_cell RTCA Σ m PL
    cl).
  { destruct ZPL as (Z1 & Z2 & Z3 & Z4). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
    rewrite EF. exact Z4. }
  pose proof (H Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m C
                cl PL NI n lv src oldc lo s E0 E1 E2 E3 E4 ET BC LC PC LIVC SHC ZPL' BN FN LN PN INN SEP NB CLB LVB
                ENV' LIB LV CR) as HJ.
  apply (JM_CA_BA step nexit silent MR) in HJ.
  eapply (JM_mono step nexit silent MR RTBA); [exact HJ|].
  intros r s' Σ' ms' HP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.c2J_post in HP |- *.
  destruct HP as ((m' & RET & (HA' & MI' & STK') & PRES & HR) & ELV & EFR & ESP & EVS & ECR & EPS).
  destruct (after_CA_BA Σ Σ' m m' HA HLEN HA' EFR) as (HB' & EFB).
  split.
  - exists m'. split; [exact RET|]. split; [exact (conj HB' (conj MI' STK'))|].
    split; [rewrite <- EF; exact PRES| exact HR].
  - split; [exact ELV|]. split; [exact EFB|]. split; [exact ESP|]. split; [exact EVS|].
    split; [exact ECR| exact EPS].
Qed.

(** inflate's J statement (RtInflAXJK's INFJ), RTCA -> RTBA: its pre strm_ok / za_env, its post inflJ_post *)
Theorem inflate_J_CA_BA : forall cu u2win isr isown icost ichg,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflate_JMstmtA step nexit silent MR
    RTCA cu u2win isr isown icost ichg ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflate_JMstmtA step nexit silent MR
    RTBA cu u2win isr isown icost ichg.
Proof.
  intros cu u2win isr isown icost ichg H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflate_JMstmtA in *.
  intros fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S P Q
    room base i inp p1 p2 lo s HFL E0 E1 ET FC0 PUB ISR PERM SOK ENV UW BIN FIN PIN WRQ PQ QIN SEP LIN LRM LV CR.
  pose proof ENV as (HA & HMI & HSTK & HL1 & HL2 & HT & HM16 & HSP0 & HLEN & HCEIL).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_frames Σ m HA) as EF.
  assert (ENV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.za_env RTCA Σ m sp
    lo).
  { split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.ART_BA_CA Σ m HA)|].
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HL1|]. split; [exact HL2|]. split; [exact HT|].
    split; [exact HM16|]. split; [exact HSP0|]. split; [rewrite EF; exact HLEN| exact HCEIL]. }
  assert (SOK' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.strm_ok RTCA Σ m S).
  { destruct SOK as (S1 & S2 & S3). split; [exact S1|]. split; [rewrite EF; exact S2| exact S3]. }
  pose proof (H fl Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                S P Q room base i inp p1 p2 lo s HFL E0 E1 ET FC0 PUB ISR PERM SOK' ENV' UW BIN FIN PIN WRQ PQ QIN SEP
                LIN LRM LV CR) as HJ.
  apply (JM_CA_BA step nexit silent MR) in HJ.
  eapply (JM_mono step nexit silent MR RTBA); [exact HJ|].
  intros [[[rc i1] used] outb] s' Σ' ms' HP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtInflJS.inflJ_post in HP |- *.
  destruct HP as ((m' & RET & (HA' & MI' & WM' & STK') & PRES & HR) & FOB & PRL & EFR & ESP & EVS & HREST).
  destruct (after_CA_BA_gen Σ Σ' m m' HA HA' EFR) as (HB' & EFB).
  split.
  - exists m'. split; [exact RET|]. split; [exact (conj HB' (conj MI' (conj WM' STK')))|].
    split; [rewrite <- EF; exact PRES| exact HR].
  - split; [exact FOB|]. split; [exact PRL|]. split; [exact EFB|]. split; [exact ESP|]. split; [exact EVS| exact HREST].
Qed.
End BridgeU2.
