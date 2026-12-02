(** * ZL2W.RtO3WbitsZ — the RUNTIME-FREE half of O3 / ICOST_OK_BX (g-residue,           ): no W5A / W5B text is
      read, so A's RtO3IcostAX and B's RtO3IcostBX both stand on it (B's rt_sig taint stays clean).
    - [W23z]: a Z-level state's window bits are 0 or 8..23;
    - [o3_pre_W23]: IREL2 i x s_z -> W23z (iz_s x): the spec state ii_x i = trIS s_z is SINV, whose UI's UR carries the
      wbits range (the WRB RtInflJA's ASZ reads), and ZTaintI.IREL's WB field equates x's Z-level wbits with s_z's;
    - [o3_post_W23]: from the rep's x, one Z-level call ends W23z, by unit-d's frame (unit-d's
      M0J/IWb23Z,                 , PASS                      inflate_p_W23z). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate HarnessSmall ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqU OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IWb23Z.
(* kitfix4 alias stage: Module ZEUb := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqU expanded *)
(* kitfix4 alias stage: Module ZEDb := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqD expanded *)
Import ListNotations.
Open Scope Z_scope.

(** the Z-level window-bits range *)
Definition W23z (s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state) : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.is_wbits s = 0
  \/ 8 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.is_wbits s <= 23.

(** the pre state: the rep's spec state is SINV, so W23, and IREL ties x's Z-level state to it *)
Lemma o3_pre_W23 : forall (i : GR.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (x : ZAI.istream)
    (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state),
  IREL2 i x s_z -> W23z (ZAI.iz_s x).
Proof.
  intros i x s_z (HIR & HAT & ETR & EZS & HSI & HG).
  destruct HSI as (U & _ & _).
  rewrite <- ETR in U.
  (* as RtInflJA's ASZ: spec_post's [[[[SR _] _] _] _] makes SR the first conjunct of UI's UR *)
  destruct U as [[UR1 _] _].
  destruct UR1 as (_ & _ & _ & _ & _ & _ & _ & _ & WRB & _).
  cbn [trIS SS.is_wbits] in WRB.
  unfold ZTI.IREL, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqU.ICALL, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG.RefInflateEqD.IEQ in HIR. cbv zeta in HIR.
  destruct HIR as (((_ & _ & _ & _ & _ & _ & _ & _ & WB0 & _) & _) & _). cbn [ZAI.iz_s] in WB0.
  unfold W23z. first [rewrite <- WB0 | rewrite WB0]; exact WRB.
Qed.

(** the post state of one Z-level call from the rep's x is W23z *)
Lemma o3_post_W23 : forall (i : GR.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (x : ZAI.istream)
    (s_z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.inflate_state) ans zc fl,
  IREL2 i x s_z ->
  W23z (fst (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.inflate_p ans (ZAI.iz_s x) zc fl))).
Proof.
  intros i x s_z ans zc fl HR2.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IWb23Z.inflate_p_W23z ans (ZAI.iz_s x) zc fl
           (o3_pre_W23 i x s_z HR2)).
Qed.
