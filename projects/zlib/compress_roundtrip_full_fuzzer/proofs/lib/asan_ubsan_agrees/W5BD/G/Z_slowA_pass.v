(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_pass.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_pass.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_pass.v from live:BOBB/Z_slowA_pass.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.

Section PASS.
Variables (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (inp : list Z) (rest0 : list byte) (lo sp : Z).
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.

Lemma fine_passiveD : forall W (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch W m m' -> disjoint_from W (dl_S L) 112 -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) ->
  rw_cells bosegs m (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) -> dout bosegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells bosegs m' (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) /\ dout bosegs m' L rest0 c.
Proof using SPH LAY BEL IO.
  intros W m m' c zp1 zp2 zp3 zresv MU D1 D2 ZS OUT ROOM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3.
  assert (EZ : Z.of_nat (cells_size (zs_call_cells haI L c zp1 zp2 zp3 zresv)) = 112).
  { unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. }
  split.
  - apply (rw_cells_agree bosegs m m' _ _ ZS). rewrite EZ. eapply agree_iv_munch; [exact MU| lia| lia|]. replace (dl_S L + 112 - dl_S L) with 112 by lia. exact D1.
  - eapply dout_agree; [exact OUT| exact (unbox _ ROOM)|]. eapply agree_iv_munch; [exact MU| lia| lia|].
    replace (dl_NO L + Z.of_nat (length rest0) - dl_NO L) with (Z.of_nat (length rest0)) by lia. exact D2.
Qed.

Lemma fine_passiveA : forall (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch [(lo, sp); (dl_As L, dl_As L + 212)] m m' ->
  rw_cells bosegs m (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) -> dout bosegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells bosegs m' (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) /\ dout bosegs m' L rest0 c.
Proof using SPH LAY BEL IO.
  intros m m' c zp1 zp2 zp3 zresv MU ZS OUT ROOM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as Q1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3. unfold apart in Q1, Q2.
  apply (fine_passiveD [(lo, sp); (dl_As L, dl_As L + 212)] m m'); [exact MU| | | exact ZS| exact OUT| exact ROOM]; cbn [disjoint_from]; lia.
Qed.
End PASS.

Ltac fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2 :=
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    destruct (fine_passiveD L inp rest0 lo sp SPH LAY BEL IO W ma mb _ _ _ _ _ MUf
                ltac:(let Q1 := fresh in let Q2 := fresh in let Q3 := fresh in let Q4 := fresh in let B := fresh in
                      pose proof (lag_Ss _ _ _ _ _ LAY) as Q1; pose proof (lag_Sb _ _ _ _ _ LAY) as Q2; pose proof (lag_Sp _ _ _ _ _ LAY) as Q3; pose proof (lag_Sh _ _ _ _ _ LAY) as Q4;
                      pose proof BEL as B; unfold dlay_belowAG in B; unfold apart in Q1, Q2, Q3, Q4; cbn [disjoint_from]; lia)
                ltac:(let Q1 := fresh in let Q2 := fresh in let Q3 := fresh in let Q4 := fresh in let Q5 := fresh in
                      pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q1; pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as Q2; pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as Q3; pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as Q4;
                      pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q5; unfold apart in Q1, Q2, Q3, Q4; cbn [disjoint_from]; lia)
                (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2] end.
