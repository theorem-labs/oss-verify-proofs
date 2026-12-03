(** * ZL2W.RtBridgeCB — the B twin of        's ZL2W.RtBridgeCA (ovl-bra2,       ): uncompress2's J statement carried
      RTCA -> RTBA at the B (RT-both) instance (mmap-port,           ;           s2).  NEW.
    The witness at B (mmap-port       ): B's text 1 / text 3 sit at W5E RtbArA's RTBA, over W5BB.RTB_rec, whose frames
    are the class-5 slots only (W5BB/RT_B frames_B) with the A-world list pinned to [] (ART_B), exactly as at A; so a
    zlib call that pushes a class 0 / 1 / 2 fake frame (uncompress2's __asan_stack_malloc_2) cannot be proved at RTBA,
    and runs at W5E's RTCA (RTC_rec with the A5 link), where the V-class contracts are proved (W5E/RtcSmA).
    A's text with the B names: W5D -> W5E, W5AB -> W5BB, W5A.A -> W5B.A, RtImageA -> RtImageB, and uncompress2's
    statement is             's RtU2JSB (          ), the form B's text 3 (unit-d's RtM2WholeBX) takes as HU2J.
    Carried: JM_CA_BA, frames_BA_held, after_CA_BA, after_CA_BA_gen, uncompress2_J_CA_BA.  Not carried: A's generic
    call_contractJ2c_CA_BA (no B reader yet) and the compress2 / inflate bridges (their B statements are other seats'). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtU2JSB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG. (* [B14]                         DEV d1: the slia pin below names W5BR.A.ZG_dioG, which nothing here loaded (b16 red) *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section BridgeJ.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.RTBA CE__ AR__ LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.RTCA CE__ AR__ LAY).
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
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.RTBA CE__ AR__ LAY).
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.RTCA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.

(** RTBA's frames are class-5 slots; with at most one, they sit inside one [(ff, 5)] *)
Lemma frames_BA_held : forall (Σ : rts RTBA), (length (rt_frames RTBA Σ) <= 1)%nat ->
  exists ff, incl (rt_frames RTBA Σ) [(ff, 5%nat)].
Proof.
  intros Σ HL. cbn [rt_frames OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.RTBA] in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.frames_B Σ) as [|[f k] [|x r]] eqn:E.
  - exists 0. intros y Hy. destruct Hy.
  - exists f. assert (Hk : k = 5%nat).
    { assert (Hin : In (f, k) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.frames_B Σ)) by (rewrite E; left; reflexivity).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.frames_B in Hin. apply in_map_iff in Hin.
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
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_BA_frames Σ m HA) as E0.
  destruct (frames_BA_held Σ HL) as (ff & Hinc).
  assert (Hinc' : incl (rt_frames RTCA Σ') [(ff, 5%nat)]) by (rewrite EF, E0; exact Hinc).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_CA_held Σ' m' ff HA' Hinc') as (HB & E1).
  split; [exact HB|]. rewrite <- E1, EF, E0. reflexivity.
Qed.

(** the same with no bound on the frames: an RTCA after state whose frames equal an RTBA state's (class-5 slots only)
    holds no A frame, since A frames are of class 0 / 1 / 2 (RTC_rec.ART_A_frames_cls) *)
Lemma after_CA_BA_gen : forall (Σ Σ' : rts RTBA) (m m' : mem), ART RTBA Σ m ->
  ART RTCA Σ' m' -> rt_frames RTCA Σ' = rt_frames RTCA Σ ->
  ART RTBA Σ' m' /\ rt_frames RTBA Σ' = rt_frames RTBA Σ.
Proof.
  intros Σ Σ' m m' HA HA' EF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_BA_frames Σ m HA) as E0.
  assert (EA : frames (fst Σ') = []).
  { destruct (frames (fst Σ')) as [|[f k] r] eqn:E; [reflexivity|]. exfalso.
    assert (Hin : In (f, k) (rt_frames RTCA Σ')).
    { change (rt_frames RTCA Σ') with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.frames_C Σ').
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.frames_C. rewrite E. left. reflexivity. }
    rewrite EF, E0 in Hin.
    change (rt_frames RTBA Σ) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.frames_B Σ) in Hin.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.frames_B in Hin. apply in_map_iff in Hin.
    destruct Hin as (p & Ep & _). injection Ep as _ Ek. subst k.
    assert (HinA : In (f, 5%nat) (frames (fst Σ'))) by (rewrite E; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.ART_A_frames_cls (fst Σ') m' f 5%nat
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTC_rec.ART_C_A Σ' m' (proj1 HA')) HinA) as [Hk|[Hk|Hk]];
      discriminate Hk. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_CA_BA Σ' m' HA' EA) as HB'.
  split; [exact HB'|].
  rewrite <- (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_BA_frames Σ' m' HB'), EF, E0. reflexivity.
Qed.

Theorem uncompress2_J_CA_BA : forall cu u2win,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.uncompress2_JMstmtF step nexit silent MR RTCA cu u2win ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.uncompress2_JMstmtF step nexit silent MR RTBA cu u2win.
Proof.
  intros cu u2win H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.uncompress2_JMstmtF in *.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U dlen
    PL C slen PS src uc lo s E0 E1 E2 E3 ET ER BU LU PU LIVU ZPL BC FC LC PC INC SEP ZPS SEPS DL SL ENV ZCH LV CR.
  pose proof ENV as (HA & HMI & HSTK & HL1 & HL2 & HT & HM16 & HSP0 & HLEN & HCEIL).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_BA_frames Σ m HA) as EF.
  assert (ENV' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.zhc_env RTCA Σ m sp lo
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.ZHC_WRAP_STACK).
  { split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.ART_BA_CA Σ m HA)|].
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HL1|]. split; [exact HL2|]. split; [exact HT|].
    split; [exact HM16|]. split; [exact HSP0|]. split; [rewrite EF; exact HLEN| exact HCEIL]. }
  assert (ZC : forall P v, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.zlen_cell RTBA Σ m P v ->
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.zlen_cell RTCA Σ m P v).
  { intros P v (Z1 & Z2 & Z3 & Z4). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
    rewrite EF. exact Z4. }
  pose proof (H Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U
                dlen PL C slen PS src uc lo s E0 E1 E2 E3 ET ER BU LU PU LIVU (ZC _ _ ZPL) BC FC LC PC INC SEP
                (ZC _ _ ZPS) SEPS DL SL ENV' ZCH LV CR) as HJ.
  apply (JM_CA_BA step nexit silent MR) in HJ.
  eapply (JM_mono step nexit silent MR RTBA); [exact HJ|].
  intros [[uret outb] slen'] s' Σ' ms' HP.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.u2J_postR in HP |- *.
  destruct HP as ((m' & RET & (HA' & MI' & STK') & PRES & HR) & ELV & EFR & ESP & ECR & EPS).
  destruct (after_CA_BA Σ Σ' m m' HA HLEN HA' EFR) as (HB' & EFB).
  split.
  - exists m'. split; [exact RET|]. split; [exact (conj HB' (conj MI' STK'))|].
    split; [rewrite <- EF; exact PRES| exact HR].
  - split; [exact ELV|]. split; [exact EFB|]. split; [exact ESP|]. split; [exact ECR| exact EPS].
Qed.
End BridgeU2.
