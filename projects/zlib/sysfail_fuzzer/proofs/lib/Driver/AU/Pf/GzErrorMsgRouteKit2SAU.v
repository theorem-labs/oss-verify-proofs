(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA LayoutA DAUSImg StackA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a CalleeI6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
Import ListNotations.
Open Scope Z_scope.

Lemma gemr2_s6a_segs_asegs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs = asegs.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS,
    asegs.
  reflexivity.
Qed.

 
Lemma gemr_rdn_of_bytesA : forall (m : word -> option byte) (a : Z) (bs slack : list byte),
  bytes_at asegs m a (bs ++ [Z_to_bv 8 0]) ->
  bytes_at asegs m (a + Z.of_nat (length bs) + 1) slack ->
  rdn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (Z_to_bv 64 a) (length bs + S (length slack))
  = Some (bs ++ Z_to_bv 8 0 :: slack).
Proof.
  intros m a bs slack H1 H2.
  assert (BALL : bytes_at asegs m a ((bs ++ [Z_to_bv 8 0]) ++ slack)).
  { apply bytes_at_app. split; [exact H1|].
    replace (a + Z.of_nat (length (bs ++ [Z_to_bv 8 0]))) with (a + Z.of_nat (length bs) + 1); [exact H2|].
    rewrite length_app. cbn [length]. lia. }
  pose proof (bytes_at_rdn asegs m a ((bs ++ [Z_to_bv 8 0]) ++ slack) 0 (length ((bs ++ [Z_to_bv 8 0]) ++ slack)) BALL
                ltac:(lia)) as RD.
  rewrite skipn_O, firstn_all in RD. cbn [Z.of_nat] in RD. rewrite Z.add_0_r in RD.
  assert (EL : length ((bs ++ [Z_to_bv 8 0]) ++ slack) = (length bs + S (length slack))%nat)
    by (rewrite !length_app; cbn [length]; lia).
  assert (EB : (bs ++ [Z_to_bv 8 0]) ++ slack = bs ++ Z_to_bv 8 0 :: slack) by (rewrite <- app_assoc; reflexivity).
  rewrite EL, EB in RD. rewrite gemr2_s6a_segs_asegs. exact RD.
Qed.

Section GzErrorMsgRouteKit2SAU.
  Context {rc : runConstT}.

   
  Lemma gemr_strlen_okA : forall RNG (m : word -> option byte) (q a : Z) (bs slack : list byte),
    bytes_at asegs m a (bs ++ [Z_to_bv 8 0]) ->
    ~ In (Z_to_bv 8 0) bs ->
    bytes_at asegs m (a + Z.of_nat (length bs) + 1) slack ->
    (- (a + Z.of_nat (length bs) + 1)) mod 8 <= Z.of_nat (length slack) ->
    0 <= a -> a + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a
      (Z.of_nat (length bs) + 1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length bs) + 1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m ->
    mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    q <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m q
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    (a + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK
     \/ q <= a) ->
    rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    rng RNG (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    rng RNG a (Z.of_nat (length bs) + 1 + Z.of_nat (length slack)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a (Z.of_nat (length bs) + 1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m q a bs slack.
  Proof.
    intros RNG m q a bs slack B1 NN B2 SL A0 A1 SH AW RTC RRS MI HL S47 SZ0 MAP SEP FIMG FSTK FSTR FWIN.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA.
    split; [exact (gemr_rdn_of_bytesA m a bs slack B1 B2)|].
    repeat (split; [assumption|]).
    exact FWIN.
  Qed.
End GzErrorMsgRouteKit2SAU.
