(* B twin (      ,           ;           s2 /        s2c):        's                  with       's                     over                  , md5                                  *)
(** * ZL2W.RtDsrKeepB — DSR_K at the AX deflate rep RtM0DRepB.dsrA (            ,           ; for DEFSTEPK / DSTEPFK,
                s3).  NEW.
    The harness walks (RtM2DStepJK, RtM2DStepFJK, RtM2IcWJK, RtM2IcFJK, RtLawsRtba's RunCoreA) take
    [DSR_K : forall ds m m' S, dsr ds m S -> keeps ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' -> dsr ds m' S].
    [dsrA_keep] is that at dsr := dsrA, dsown := dsownA: dsrA reads the stream's PRIVATE half only (DREPqAGs' dzq at
    [S + 48, S + 112), W5AR/A/ZG_drepGs.DREPqAGs_agree) and zlib's five blocks, which ARE dsownA's (dblk_atA), so a
    keep over those carries it. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling MState Mem Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtM0DRepB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Module DRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.

Section DsrKeep.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

Lemma dsrA_keep : forall ds (m m' : mem) S, DRA.dsrA gptr gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of gaddr (DRA.dsownA gptr ds)) m m' -> DRA.dsrA gptr gaddr ds m' S.
Proof.
  intros [ob t] m m' S H K.
  destruct (DRA.dsrA_elim gptr gaddr ob t m S H) as (b & L & sa & z & Eb & Hb & HS & Hr & Hz & Hd). subst ob S.
  pose proof Hr as (_ & DST). pose proof (stg_lay _ _ _ _ _ _ _ _ _ DST) as LY.
  pose proof (lag_s _ _ _ _ _ LY) as (S0 & _ & S1 & _).
  pose proof (lag_w _ _ _ _ _ LY) as (W0 & _ & W1 & _).
  pose proof (lag_p _ _ _ _ _ LY) as (P0 & _ & P1 & _).
  pose proof (lag_h _ _ _ _ _ LY) as (H0 & _ & H1 & _).
  pose proof (lag_b _ _ _ _ _ LY) as (B0 & _ & B1 & _).
  pose proof (lag_S _ _ _ _ _ LY) as (SS0 & _ & SS1 & _).
  destruct b as [[[[b0 b1] b2] b3] b4]. pose proof Hb as (E0 & E1 & E2 & E3 & E4).
  apply (DRA.dsrA_intro gptr gaddr (b0, b1, b2, b3, b4) L sa z t m' Hb); [| exact Hz| exact Hd].
  assert (KA : forall a, 0 <= a < 2 ^ 64 -> ~ outside ((dl_S L + 48, dl_S L + 112) :: fp_of gaddr
                 (DRA.dsownA gptr (Some (b0, b1, b2, b3, b4), t))) a -> m' (wa a) = m (wa a)).
  { intros a Ha Hn. apply (K (wa a)). rewrite wa_unsigned by exact Ha. exact Hn. }
  apply (DREPqAGs_agree _ _ m m' L sa z Hr).
  - intros a Ha. unfold in_dblocksAG in Ha.
    apply KA; [lia|].
    rewrite DRA.dsownA_some. unfold fp_of. cbn [map fst snd outside].
    rewrite E0, E1, E2, E3, E4. intros (_ & N4 & N3 & N2 & N1 & N0 & _). lia.
  - intros a Ha. apply KA; [lia|]. cbn [outside]. intros (N & _). lia.
Qed.
End DsrKeep.
