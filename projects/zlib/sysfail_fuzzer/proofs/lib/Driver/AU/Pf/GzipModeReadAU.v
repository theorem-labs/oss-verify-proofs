(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.Sp.ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Definition readable R (m : mem) ptr c : Prop :=
  0<=ptr<2^47 /\ 0<=c<256 /\ rng R ptr 1 /\ rng R (shadow_of ptr) 1
  /\ ov_read_bytes psegsAUS m (wa ptr) 1 = Some [Z_to_bv 8 c]
  /\ exists k, ov_read_bytes psegsAUS m (wa (shadow_of ptr)) 1 = Some [Z_to_bv 8 k] /\ addr_ok ptr k.

Lemma byte_at R m base bs (i : nat) c :
  bytes_at psegsAUS m base (map (Z_to_bv 8) bs) -> Forall (fun b => 0<=b<256) bs ->
  GzOpenSAU.str_shA R m base (Z.of_nat (length bs)) (Z.of_nat (length bs)) ->
  nth_error bs i=Some c -> readable R m (base+Z.of_nat i) c.
Proof.
  intros bytes chars (clean & legal & data & shadow) item.
  pose proof (nth_error_In _ _ item) as member. rewrite Forall_forall in chars. specialize (chars _ member).
  assert (index : (i<length bs)%nat) by (apply nth_error_Some;congruence).
  pose proof legal as geometry. unfold amem_rng,HIGHMEM_LO,SHB in geometry.
  split; [lia|]. split; [assumption|]. split; [eapply rng_sub;[exact data|lia|lia]|].
  split.
  { eapply rng_sub; [exact shadow| |]. all: unfold nshz,shadow_of; rewrite !Z.shiftr_div_pow2 by lia;
      change (2^3) with 8; Z.div_mod_to_equations;lia. }
  split.
  - eapply (u8ro_read psegsAUS _ base _ (Z.of_nat i) _ _ bytes); [|lia|reflexivity].
    rewrite Nat2Z.id,nth_error_map,item;reflexivity.
  - destruct (shz_read psegsAUS m base (Z.of_nat (length bs)) (base+Z.of_nat i)
      ltac:(lia) ltac:(lia) ltac:(lia) clean ltac:(lia)) as (k & read & valid).
    exists k; split; [rewrite ov_rdn,rdn_unfold,read;reflexivity|exact valid].
Qed.

Section Scan.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop) (m : mem).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
  x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word.
Variables (F : bvmap 5 word) (fc : bv 32).
Local Abbreviation regs t0 a1 a4 s5 t5 := (mkR x1 x2 x3 x4 t0 x6 x7 x8 x9 x10 a1 x12 x13 a4 x15 x16 x17
  x18 x19 x20 s5 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 t5).
Local Abbreviation ev off r := (evtF psegsAUS R Q (MS r F (wz (AddrAUS.f_gz_open+off)) fc None m (seg_rom psegsAUS))).

Lemma first ptr c :
  readable R m ptr c ->
  (forall tmp k, ev 0x160 (regs tmp x11 (wz k) (wz ptr) (wz c))) ->
  ev 0x14c (regs x5 x11 x14 (wz ptr) x31).
Proof.
  intros (valid & value & data & shadow & char & k & check & ok) next. unfold shadow_of in shadow,check.
  do 3 zstep. destruct ok as [->|(count & permitted)].
  - zstep. if_false. zstep. cbv beta. rewrite unsigned_lit8 by lia. apply next.
  - rewrite (ASegKitA.sxb_small k) by lia. zstep. brF_t taken. zstep. zstep.
    rewrite (ASegKitA.lts_land7 ptr k) by lia. zstep. cbv beta. rewrite unsigned_lit8 by lia. apply next.
Qed.

Lemma following ptr c :
  readable R m ptr c ->
  (forall tmp, ev 0x204 (regs x5 tmp (wz ptr) (wz ptr) (wz c))) ->
  ev 0x1ec (regs x5 x11 (wz ptr) (wz (ptr-1)) x31).
Proof.
  intros (valid & value & data & shadow & char & k & check & ok) next. unfold shadow_of in shadow,check.
  do 3 zstep. destruct ok as [->|(count & permitted)].
  - zstep. if_false. zstep. replace (ptr-1+1) with ptr by ring. zstep. cbv beta. rewrite unsigned_lit8 by lia. apply next.
  - rewrite (ASegKitA.sxb_small k) by lia. zstep. brF_t taken. zstep. zstep.
    rewrite (ASegKitA.lts_land7 ptr k) by lia. zstep. replace (ptr-1+1) with ptr by ring. zstep. cbv beta. rewrite unsigned_lit8 by lia. apply next.
Qed.
End Scan.
