(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition table : list byte :=
  Eval vm_compute in
    map (fun i => match seg_rom psegsAS (wa (AddrAS.a_dsl_serialize_4 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
        (seq 0 24).
Lemma table_bytes : forall m, mem_inv psegsAS m -> bytes_at psegsAS m AddrAS.a_dsl_serialize_4 table.
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma table_read : forall m (k : Z), mem_inv psegsAS m -> 0 <= k < 6 ->
  ov_read_bytes psegsAS m (wa (AddrAS.a_dsl_serialize_4 + 4 * k)) 4 = Some (firstn 4 (skipn (Z.to_nat (4 * k)) table)).
Proof.
  intros m k MI Hk.
  pose proof (bytes_at_ov_read psegsAS m AddrAS.a_dsl_serialize_4 table (Z.to_nat (4 * k)) 4 (table_bytes m MI)) as R.
  rewrite Z2Nat.id in R by lia. apply R. cbn [length table]. lia.
Qed.

Definition branch (k : Z) : Z :=
  if k <=? 2 then (addr! (AddrAS.f_dsl_serialize + 0x174)) else
  if k =? 3 then (addr! (AddrAS.f_dsl_serialize + 0x284)) else
  if k =? 4 then (addr! (AddrAS.f_dsl_serialize + 0x234)) else
  if k =? 5 then (addr! (AddrAS.f_dsl_serialize + 0x390)) else (addr! (AddrAS.f_dsl_serialize + 0x2f4)).

Section Dispatch.
Context {rc:runConstT}.
Local Ltac branch_value v :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with v by (vm_compute; reflexivity) end.
Lemma valid : forall (Q : machine_state -> Prop) (RNG : footprint) k (m : mem) (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= k <= 6 -> mem_inv psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall a0 a1 s6 : word, evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a0 a1 (wz 5) x13 x14 x15 x16 x17 x18 x19 x20 x21 s6 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (branch k)) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz 5) x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (k + -1)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A_SER_DISP) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros HK MI RI K. unfold A_SER_DISP.
  assert (E : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6) by lia.
  destruct E as [->|[->|[->|[->|[->| ->]]]]]; zstep; branch_value false.
  all: lazymatch type of K with context [branch ?k] =>
    let j := eval vm_compute in (k-1) in
    pose proof (table_read m j MI ltac:(lia)) as RD; vm_compute in RD end.
  all: do 7 zstep; apply K.
Qed.

Lemma unsupported : forall (Q : machine_state -> Prop) (RNG : footprint) k (m : mem) (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= k < 2^64 -> (k < 1 \/ 6 < k) ->
  (evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 (wz 5) x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (k + -1)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A_SER_REL) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz 5) x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (k + -1)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A_SER_DISP) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros HK BAD K. unfold A_SER_REL, A_SER_DISP in *.
  destruct BAD as [B|B].
  - assert (k=0) by lia. subst k. zstep. branch_value true. do 2 zstep. exact K.
  - zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
     replace c with true by (symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia) end.
    do 2 zstep. exact K.
Qed.
End Dispatch.
