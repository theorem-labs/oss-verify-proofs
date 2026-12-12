(** * ZL2W.RtO5MemAX — O5 (and O4's need / cneed parts): text 4's (RtM2MemAX,         ) cost-table rows at the values
      of the           of                   s1 (g-residue's values, CT_CALL = 2 ^ 31 by        ), g-residue.  NEW.
    The values (one instance for texts 4 and 5;               's RtO6FileAX states text 5's at the same ones):
    - [nmw] := [nmx] := RtIchgAskAX.M_win (= M = mcost (2 ^ 23) = 1,150,287,872, the max of mcost over the windows
      the live rep allows);
    - [ipot] := RtIchgWinAX.ipot_win M_win (       's ICHG wiring: M while the stream holds no window, else 0);
    - [dpot] := fun ds => RtDeflAXJK.dpotF (snd ds), [cneed_deflate] := RtDeflAXJK.needF (DEFLATEK's, F4 r5: 0);
    - [need_icw] := 1 ([need_icwM]); [icost] := fun _ _ => M_win ([icostM]).
    Text 4's rows, each one [lia] at these values: HNW (nmw <= nmx), HND (cneed_deflate <= nmx), IP0, DP0,
    HNMX (nmx <= CT_CALL: needs        , false at 2 ^ 30), HPOT (dpot + ipot <= CT_CALL), NPOT54 (the run's owned
    blocks, at most 9, plus need_icw = 1, within hneed_tab = 54).  O4's parts that hold for every run: NTIE
    (RtInflAXJK's need_inflate = 1 <= need_icw) and NMW3's first conjunct (cneed_inflate = icost .. = M <= nmw).
    NOT here: NMW3's charge conjuncts (g-residue's        finding: unsatisfiable as stated, awaiting the TL's
    ruling) and O3 ICOST_OK (on M0J/IStepE.spec_post's WRB; a later text).
    The [o5_*] lemmas are the rows at the instance, generalized over text 4's cu / u2win; the receipt's fit       states
    text 4's own rows word for word under its own imports and closes each by exact. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM0DRepA RtIRepAX RtCostTabAX RtDeflAXJK RtIchgWinAX RtIchgAskAX.
Import ListNotations.
Local Open Scope Z_scope.

(** HNW at nmw := nmx := M *)
Lemma o5_HNW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win.
Proof. lia. Qed.

(** HNMX at nmx := M: needs CT_CALL = 2 ^ 31 (       ) *)
Lemma o5_HNMX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.CT_CALL.
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.CT_CALL.
  lia.
Qed.

(** the entry bound: every call needs at most M (O3 / NMW3's icost) *)
Definition icostM (n room : Z) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win.

(** NMW3's first conjunct: cneed_inflate = RtInflAXJK.infl_cneedAX = icost (rlen iin) room <= nmw at icost := icostM *)
Lemma o4_NMW3_cneed : forall n room, icostM n room <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win.
Proof. intros n room. unfold icostM. lia. Qed.

Section O5.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation gptr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr.
Local Notation rownR := (rown_c zA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA gptr)
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA).

(** the instance's need on the IcW walk: one (RtInflAXJK.infl_needAX, the call's one block) *)
Definition need_icwM (Ob : list (gptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun zA) (R PL PE MV : Z) (exp : list Z)
  : Z := 1.

(** HND at cneed_deflate := needF (0) *)
Lemma o5_HND : forall {Bt : Type} (O1 O2 : list (gptr * Z)) (pq : gptr) (kq : Z) (ds : zDS zA) (S0 P Q room fl : Z)
    (din : list Z) (p1 p2 : list Bt),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.needF O1 O2 pq kq ds S0 P Q room fl din p1 p2
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.needF,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win. lia.
Qed.

(** IP0 at ipot := ipot_win M *)
Lemma o5_IP0 : forall is : zIS zA,
  0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win is.
Proof.
  intros is. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win.
  destruct (ii_w is); lia.
Qed.

(** DP0 at dpot := dpotF (0) *)
Lemma o5_DP0 : forall ds : zDS zA, 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.dpotF (snd ds).
Proof. intros ds. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.dpotF. lia. Qed.

(** HPOT: 0 + ipot_win M <= M <= CT_CALL *)
Lemma o5_HPOT : forall r : mrun zA,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.dpotF (snd (m_ds zA r))
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win (m_is zA r)
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.CT_CALL.
Proof.
  intros r.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win_le
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win (m_is zA r)) as H.
  pose proof o5_HNMX as H2.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.dpotF.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win in H, H2 |- *.
  specialize (H ltac:(lia)). lia.
Qed.

(** the run's owned blocks, at most 9 (as               's o6_rown_len, restated so this text reads neither text) *)
Lemma o5_dsownA_len : forall ds : zDS zA,
  (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA gptr ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

Lemma o5_rown_len : forall r, (length (rownR r) <= 9)%nat.
Proof.
  intros r. unfold rown_c. rewrite !length_app. cbn [length].
  pose proof (o5_dsownA_len (m_ds zA r)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA_len (m_is zA r)). lia.
Qed.

(** NPOT54 at need_icw := 1: 9 + 1 <= 54 *)
Lemma o5_NPOT54 : forall Ob pl fuel2 (r2 : mrun zA) R PL PE MV2 exp2,
  Z.of_nat (length (rownR r2)) + need_icwM Ob pl fuel2 r2 R PL PE MV2 exp2
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.hneed_tab.
Proof.
  intros Ob pl fuel2 r2 R PL PE MV2 exp2. pose proof (o5_rown_len r2) as H.
  unfold need_icwM, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.hneed_tab. lia.
Qed.

(** NTIE: need_inflate (RtInflAXJK.infl_needAX = 1) <= need_icw at need_icw := 1 *)
Lemma o4_NTIE : forall Ob pl fuel (r : mrun zA) R PL PE MV exp, 1 <= need_icwM Ob pl fuel r R PL PE MV exp.
Proof. intros. unfold need_icwM. lia. Qed.

End O5.
