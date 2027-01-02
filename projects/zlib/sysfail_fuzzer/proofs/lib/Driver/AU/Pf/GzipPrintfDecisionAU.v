(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).


Section Result.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s11 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32) (m : mem) (p D n r : Z).
  Local Definition at_result off w0 w1 w2 w6 :=
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 w0 w1 w2 a3 a4 a5 a6 a7 s2 s3 s4 (Z_to_bv 64 (p+40))
             w6 s7 s8 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (p+40))) s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf+off)) fc None m (seg_rom psegsAUS)).
  Local Notation wz := (Z_to_bv 64).

  Lemma decide shadow :
    0 <= r < 2^31 -> 1 <= n < 2^31 -> 0 <= D -> D+n <= 2^47 -> 0 <= p -> p+248 <= 2^47 ->
    0 <= shadow <= 7 -> (shadow = 0 \/ (D+n-1) mod 8 < shadow) ->
    rw_cells psegsAUS m (p+40) [C4 (wz n)] ->
    ov_read_bytes psegsAUS m (wa (shadow_of (p+40))) 1 = Some [Z_to_bv 8 0] ->
    ov_read_bytes psegsAUS m (wa (shadow_of (D+n-1))) 1 = Some [Z_to_bv 8 shadow] ->
    rw_cells psegsAUS m (D+n-1) [C1 (Z_to_bv 8 0)] ->
    rng RNG p 248 -> rng RNG D n ->
    rng RNG (shadow_of (p+40)) 1 -> rng RNG (shadow_of (D+n-1)) 1 ->
    mem_inv psegsAUS m ->
    ((r=0 \/ n<=r) -> forall w1, at_result 0x434 (wz 0) w1 a2 (wz D)) ->
    (0<r<n -> forall w1 w2, at_result 0x470 (wz r) w1 w2 (wz (D+n-1))) ->
    at_result 0x3ec (wz r) a1 a2 (wz D).
  Proof.
    intros R N D0 DH P0 PH SH G SZ RS RD LAST PX DX PS DS MI zero positive.
    unfold at_result in *. unfold shadow_of in *.
    assert (shP : 0 <= Z.shiftr (p+40) 3 + SHB < 2^47).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
    assert (shD : 0 <= Z.shiftr (D+n-1) 3 + SHB < 2^47).
    { unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
    zstep. destruct (Z.eq_dec r 0) as [->|nonzero].
    - if_true. apply zero. left; reflexivity.
    - brF_f c. clear c. zstep. zstep. if_false. zstep. try rewrite sx32_small by lia.
      zstep. destruct (Z.le_gt_cases n r) as [large|fits].
      + brF_t c. clear c. zstep. apply zero. right; exact large.
      + brF_f c. clear c. do 3 zstep. rewrite (Z.mod_small (n + -1) 4294967296) by lia.
        zstep. rewrite zb_lxor_ones by lia. zstep. brF_f c. clear c. zstep.
        replace (D + (n + -1)) with (D+n-1) by lia.
        do 3 zstep. zstep.
        destruct (Z.eq_dec shadow 0) as [->|partial].
        * if_false. zstep. zstep. if_true. apply positive. lia.
        * rewrite Shadow.sxb_sval, Shadow.sval_lit by lia. brF_t c. clear c. zstep. rewrite Shadow.land7_mod. zstep.
          assert (lt : (D+n-1) mod 8 < shadow) by tauto.
          assert (bound : 0 <= (D+n-1) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
          unfold bv_lts. rewrite !Shadow.signed_lit_small64 by lia. rewrite (proj2 (Z.ltb_lt _ _) lt).
          zstep. zstep. if_true. apply positive. lia.
  Qed.
End Result.
