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



Section GzipState.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a6 a7 s2 s3 s4 s8 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32) (m : mem) (p addr saved av n : Z).
  Local Notation wz := (Z_to_bv 64).
  Local Definition at_offset off w0 w1 w4 (mem' : mem) :=
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 w0 w1 a2 a3 a4 (wz (p+144)) a6 a7
            s2 s3 w4 (wz (p+40)) (wz (p+136)) (wz (p+48)) s8 (wz SHB) (wz (shadow_of (p+40))) (wz (shadow_of (p+136))) t3 t4 t5 t6)
          F (wz (AddrAUS.f_gzvprintf+off)) fc None mem' (seg_rom psegsAUS)).

  Theorem normalize :
    0 <= p -> p+248 <= 2^47 -> 0 <= av < 2^32 -> 0 <= addr < 2^47 ->
    rw_cells psegsAUS m (p+144) [C4 (wz av)] ->
    rw_cells psegsAUS m (p+136) [C8 (wz saved)] ->
    rw_cells psegsAUS m (p+48) [C8 (wz addr)] ->
    rw_cells psegsAUS m (p+40) [C4 (wz n)] ->
    (forall x, x=48 \/ x=136 \/ x=144 -> ov_read_bytes psegsAUS m (wa (shadow_of (p+x))) 1 = Some [Z_to_bv 8 0]) ->
    (forall x, x=48 \/ x=136 \/ x=144 -> rng RNG (shadow_of (p+x)) 1) ->
    rng RNG p 248 -> mem_inv psegsAUS m ->
    (forall m' w1,
      munch [(p+136,p+144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      rw_cells psegsAUS m' (p+136) [C8 (wz (if av =? 0 then addr else saved))] ->
      rw_cells psegsAUS m' (p+40) [C4 (wz n)] ->
      at_offset 0x328 (wz av) w1 (wz (shadow_of (p+144))) m') ->
    at_offset 0x2ec a0 a1 s4 m.
  Proof.
    intros low top inrange addr_ok avail next buf size shadows covers state mi cont.
    pose proof (shadows 48 ltac:(tauto)) as sh48. pose proof (shadows 136 ltac:(tauto)) as sh136.
    pose proof (shadows 144 ltac:(tauto)) as sh144. clear shadows.
    pose proof (covers 48 ltac:(tauto)) as s48. pose proof (covers 136 ltac:(tauto)) as s136.
    pose proof (covers 144 ltac:(tauto)) as s144. clear covers.
    unfold at_offset, shadow_of in *.
    assert (shbounds : forall x, 0 <= x < 2^47 -> 0 <= Z.shiftr x 3 + SHB < 2^47).
    { intros x bounds. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
    pose proof (shbounds (p+48) ltac:(lia)) as b48. pose proof (shbounds (p+136) ltac:(lia)) as b136.
    pose proof (shbounds (p+144) ltac:(lia)) as b144.
    pose proof (munch_refl [(p+136,p+144)] m) as mu. pose proof (wmono_refl psegsAUS m) as wm.
    do 4 zstep. zstep. if_false. zstep. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia.
    zstep. destruct (Z.eq_dec av 0) as [->|nz].
    - if_false. do 3 zstep. zstep. if_false. zstep. zstep. if_false. zstep. zstep.
      eapply cont; eassumption.
    - brF_t c. clear c. rewrite (proj2 (Z.eqb_neq _ _) nz) in cont. eapply cont; eassumption.
  Qed.
End GzipState.
