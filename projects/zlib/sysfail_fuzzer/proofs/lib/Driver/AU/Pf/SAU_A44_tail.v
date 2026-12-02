(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_pc.

Local Notation wz z := (Z_to_bv 64 z).

Local Lemma sa44_seqz : forall r, -2^31 <= r < 2^31 ->
  (r mod (2^64) <? 1) = (r =? 0).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
  apply Z.ltb_ge. pose proof (Z.mod_pos_bound r (2^64) ltac:(lia)) as B.
  destruct (Z.eq_dec (r mod (2^64)) 0) as [E|E]; [|lia].
  apply Z.mod_divide in E; [|lia]. destruct E as [k E]. lia.
Qed.

Local Lemma sa44_or_one : forall r, Z.lor r 1 mod (2^64) <> 0.
Proof.
  intros r E. apply (f_equal (fun z => Z.testbit z 0)) in E.
  change (Z.testbit (Z.lor r 1 mod (2^64)) 0 = false) in E.
  rewrite Z.mod_pow2_bits_low in E by lia. rewrite Z.lor_spec in E.
  destruct (Z.testbit r 0); discriminate.
Qed.

Section Tail.
  Context {rc : runConstT}.

  Lemma sa44_tail : forall (Q : machine_state -> Prop) (RNG : footprint)
      (rcz f n : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
       x18 x19 x20 x21 x23 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= f <= 1 -> 0 <= n <= 2^15 ->
    (forall a0 : word, evtF psegsAUS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                (wz (Z.b2z ((rcz =? 0) && (negb (f =? 0) || negb (n =? 0)))))
                (wz n) x23 (wz f) (wz rcz) x26 x27 x28 x29 x30 x31)
           FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                x21 (wz n) x23 (wz f) (wz rcz) x26 x27 x28 x29 x30 x31)
           FR (wz SA44_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros R F N K. unfold SA44_RET_NOTE, SAU_DEPI in *.
    assert (Kseq : rcz <> 0 \/ f <> 0 -> forall a0 : word, evtF psegsAUS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
               (wz (Z.b2z (rcz mod (2^64) <? 1))) (wz n) x23 (wz f) (wz rcz)
               x26 x27 x28 x29 x30 x31)
          FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))).
    { intros H a0. rewrite (sa44_seqz rcz R).
      assert (E : ((rcz =? 0) && (negb (f =? 0) || negb (n =? 0)))%bool = (rcz =? 0)).
      { destruct H as [NZ|NF].
        - rewrite (proj2 (Z.eqb_neq _ _) NZ). reflexivity.
        - rewrite (proj2 (Z.eqb_neq _ _) NF). apply andb_true_r. }
      rewrite E in K. apply K. }
    zstep. zstep.
    destruct (Z.eq_dec f 0) as [->|F1].
    - destruct (Z.eqb_spec rcz 0) as [->|NZ].
      + lazymatch goal with
        | |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
          first [change pc with (wz (addr! (AddrAUS.f_dsl_step + 0xa94)))
                | lazymatch pc with
                  | if ?c then _ else _ => fail 1 "sa44_tail: closed OR did not fall through; condition:" c
                  | _ => fail 1 "sa44_tail: expected the fallthrough PC at +0xb24"
                  end]
        end.
        zstep. zstep. zstep.
        assert (Nm : n mod (2^64) = n) by (apply Z.mod_small; lia).
        assert (Nb : (0 <? n) = negb (n =? 0)).
        { destruct (Z.eqb_spec n 0) as [->|NN]; [reflexivity|]. apply Z.ltb_lt; lia. }
        rewrite ?Nm, ?Nb. apply K.
      + brF_t_by Br ltac:(clear - Br NZ R; rewrite ?Z.lor_0_l, ?Z.lor_0_r in Br;
            Z.div_mod_to_equations; lia).
        zstep. zstep.
        apply (Kseq (or_introl NZ)).
    - assert (F' : f = 1) by lia. subst f.
      brF_t_by Br ltac:(clear - Br;
        first [match type of Br with context [Z.lor 1 ?r] => rewrite (Z.lor_comm 1 r) in Br end | idtac];
        match type of Br with context [Z.lor ?r 1] => pose proof (sa44_or_one r) end;
        first [congruence | Z.div_mod_to_equations; lia]).
      zstep. zstep.
      apply (Kseq (or_intror F1)).
  Qed.
End Tail.
