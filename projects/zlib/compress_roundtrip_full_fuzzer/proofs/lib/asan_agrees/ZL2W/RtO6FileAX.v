(** * ZL2W.RtO6FileAX — O6: text 5's (RtM2FileAX r2) file-walk rows HNW / IP0 / IPB / NPOT52 at the values of the
                of                   s1 (g-residue's values: icost = ipot = nmw = nmx = M at CT_CALL = 2 ^ 31):
    - [nmw]      := RtIchgAskAX.M_win (= M = mcost (2 ^ 23) = 1,150,287,872);
    - [ipot]     := RtIchgWinAX.ipot_win M_win (the ICHG / ICHGF wiring of          M while the stream holds no window,
                    else 0);
    - [need_icf] := 1 ([need_icfM]).
    Each row is one [lia]: HNW and IPB read CT_CALL = 2 ^ 31 (g-residue's RtCostTabAX r5 REPLACE; at 2 ^ 30 they are
    false, since M > 2 ^ 30); IP0 reads 0 <= M; NPOT52 reads the run's owned-block count, at most 9 (dsownA at most 5,
    isownA at most 2, the two buffers), against hneed_tab = 54.  The [_F] lemmas are the rows word for word at the
    instance, generalized over text 5's cu / u2win.                             *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM0DRepA RtIRepAX RtCostTabAX RtIchgWinAX RtIchgAskAX.
Import ListNotations.
Local Open Scope Z_scope.

(** HNW at nmw := M: needs CT_CALL = 2 ^ 31 *)
Lemma o6_HNWF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.CT_CALL.
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.CT_CALL.
  lia.
Qed.

Section O6.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation rownR := (rown_c zA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA
                                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr)
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA).

(** the instance's need on the file walk: one *)
Definition need_icfM (Obs : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z)) (pl : rt_plan)
  (fuel2 : nat) (r2 : mrun zA) (R PL MV2 : Z) : Z := 1.

(** IP0 at ipot := ipot_win M *)
Lemma o6_IP0F : forall is : zIS zA,
  0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win is.
Proof.
  intros is. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win.
  destruct (ii_w is); lia.
Qed.

(** IPB at ipot := ipot_win M: ipot_win M <= M <= CT_CALL *)
Lemma o6_IPBF : forall is : zIS zA,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win is
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.CT_CALL.
Proof.
  intros is.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win_le
                OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win is) as H.
  pose proof o6_HNWF as H2.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win in H, H2 |- *.
  specialize (H ltac:(lia)). lia.
Qed.

(** the run's owned blocks, at most 9 (text 5's dsownA_len_F / rown_len_F, restated here) *)
Lemma o6_dsownA_len : forall ds : zDS zA,
  (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

Lemma o6_rown_len : forall r, (length (rownR r) <= 9)%nat.
Proof.
  intros r. unfold rown_c. rewrite !length_app. cbn [length].
  pose proof (o6_dsownA_len (m_ds zA r)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA_len (m_is zA r)). lia.
Qed.

(** NPOT52 at need_icf := 1: 2 + 9 + 1 <= 54 *)
Lemma o6_NPOT52F : forall Obs pl fuel2 (r2 : mrun zA) R PL MV2,
  2 + Z.of_nat (length (rownR r2)) + need_icfM Obs pl fuel2 r2 R PL MV2
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.hneed_tab.
Proof.
  intros Obs pl fuel2 r2 R PL MV2. pose proof (o6_rown_len r2) as H.
  unfold need_icfM, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCostTabAX.hneed_tab. lia.
Qed.

End O6.
