(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
Definition jt_base : Z := 0x260ac.
Definition jt_byte (i : Z) : byte :=
  match seg_rom psegsAUS (wa (jt_base + i)) with Some b => b | None => Z_to_bv 8 0 end.
Definition jt_ro_at (i : nat) : bool :=
  match seg_rom psegsAUS (wa (jt_base + Z.of_nat i)) with
  | Some _ => Mem.ro_addr psegsAUS (wa (jt_base + Z.of_nat i))
  | None => false
  end.
Definition jt_bytes : list byte := map (fun i => jt_byte (Z.of_nat i)) (seq 0 312).

Lemma jt_chk : forallb jt_ro_at (seq 0 312) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jt_ro_gen : forall n k, forallb jt_ro_at (seq k n) = true ->
  Mem.ro_bytes psegsAUS (jt_base + Z.of_nat k) (map (fun i => jt_byte (Z.of_nat i)) (seq k n)).
Proof.
  intros n. induction n as [|n IH]; intros k H; [exact I|].
  cbn [seq map forallb] in H |- *. apply andb_true_iff in H as [H1 H2]. split.
  - unfold Mem.ro_byte, jt_byte, jt_ro_at in *.
    destruct (seg_rom psegsAUS (wa (jt_base + Z.of_nat k))) eqn:E; [split; [reflexivity| exact H1]| discriminate].
  - replace (jt_base + Z.of_nat k + 1) with (jt_base + Z.of_nat (S k)) by lia. apply IH. exact H2.
Qed.

Lemma jt_ro : Mem.ro_bytes psegsAUS jt_base jt_bytes.
Proof. pose proof (jt_ro_gen 312 0 jt_chk) as H. rewrite Z.add_0_r in H. exact H. Qed.

 
Definition jt_tgt (c : Z) : Z :=
  bv_signed (bv_extract 0 32 (le_bytes_to_word (firstn 4 (skipn (Z.to_nat (4 * (c - 43))) jt_bytes)))) + jt_base.


Definition hoff (c : Z) : Z :=
  if c =? 43 then 0x5ac else if c =? 70 then 0x22c else if c =? 71 then 0x2b4 else if c =? 78 then 0x268
  else if c =? 82 then 0x290 else if c =? 84 then 0x270 else if c =? 97 then 0x2c4 else if c =? 101 then 0x25c
  else if c =? 102 then 0x280 else if c =? 104 then 0x248 else if c =? 114 then 0x2a4 else if c =? 119 then 0x2d4
  else if c =? 120 then 0x240 else 0x1e8.

Lemma jt_tgt_ok : forall c, 43 <= c <= 120 -> jt_tgt c = AddrAUS.f_gz_open + hoff c.
Proof.
  intros c Hc.
  assert (H : forallb (fun i => jt_tgt (43 + Z.of_nat i) =? AddrAUS.f_gz_open + hoff (43 + Z.of_nat i)) (seq 0 78) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat (c - 43)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (43 + (c - 43)) with c in H by lia. apply Z.eqb_eq. exact H.
Qed.


Section Dispatch.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27
  x28 x29 x30 x31 : word.
Variables (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
Local Abbreviation regs a1 t5 := (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 a1 x12 x13 x14 x15 x16 x17
  x18 x19 x20 x21 x22 x23 x24 x25 (wz jt_base) x27 x28 x29 x30 t5).
Local Abbreviation ev off r := (evtF psegsAUS R Q (MS r F (wz (AddrAUS.f_gz_open+off)) fc None m (seg_rom psegsAUS))).

Lemma dispatch c a1 :
  43<=c<=120 -> mem_inv psegsAUS m -> rng R jt_base 312 ->
  ev (hoff c) (regs (wz (AddrAUS.f_gz_open+hoff c)) (wz (Z.shiftl (c + -43) 2 + jt_base))) ->
  ev 0x218 (regs a1 (wz (c + -43))).
Proof.
  intros range inv table next.
  pose proof (Mem.ro_bytes_at psegsAUS m jt_base jt_bytes inv ltac:(unfold jt_base;lia)
    ltac:(unfold jt_bytes,jt_base;rewrite length_map,length_seq;lia) jt_ro) as bytes.
  pose proof (Mem.bytes_at_ov_read psegsAUS m _ _ (Z.to_nat (4*(c-43))) 4 bytes
    ltac:(unfold jt_bytes;rewrite length_map,length_seq;lia)) as read.
  rewrite Z2Nat.id in read by lia.
  replace (wa (jt_base + 4*(c-43))) with (wz (Z.shiftl (c + -43) 2+jt_base)) in read
    by (f_equal;rewrite Z.shiftl_mul_pow2 by lia;lia).
  assert (index : rng R (Z.shiftl (c + -43) 2+jt_base) 4).
  { eapply rng_sub; [exact table| |]; rewrite Z.shiftl_mul_pow2 by lia;lia. }
  do 5 zstep. rewrite !sext_small. rewrite !unsigned_Z_to_bv_add.
  change (bv_signed (bv_extract 0 32 (le_bytes_to_word (firstn 4 (skipn (Z.to_nat (4*(c-43))) jt_bytes)))) + jt_base)
    with (jt_tgt c). rewrite jt_tgt_ok by assumption.
  rewrite ret_pc_even; [exact next| |].
  all: unfold hoff; repeat match goal with |- context [if ?b then _ else _] => destruct b end; solve [lia|reflexivity].
Qed.
End Dispatch.
