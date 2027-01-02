(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac AddrEval Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SeekTailWalkAU.
Definition pc_hget := (addr! (AddrAUS.f_dsl_step+0x380)).
Definition pc_whence := (addr! (AddrAUS.f_dsl_step+0x38c)).
Definition pc_offset := (addr! (AddrAUS.f_dsl_step+0x398)).
Definition pc_magnitude := (addr! (AddrAUS.f_dsl_step+0x3a4)).
Definition pc_index := (addr! (AddrAUS.f_dsl_step+0x3a8)).
Definition pc_flag := (addr! (AddrAUS.f_dsl_step+0x3dc)).
Definition pc_pick := (addr! (AddrAUS.f_dsl_step+0x400)).
Definition pc_table := (addr! (AddrAUS.f_dsl_step+0x408)).
Definition JT50A : list byte :=
  Eval vm_compute in
    map (fun i => match seg_rom psegsAUS (wa (AddrAUS.a_dsl_step_6 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
        (seq 0 20).
Lemma jt50A_bytes : forall m, mem_inv psegsAUS m -> bytes_at psegsAUS m AddrAUS.a_dsl_step_6 JT50A.
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma jt50A_read : forall m (k : Z), mem_inv psegsAUS m -> 0 <= k < 5 ->
  ov_read_bytes psegsAUS m (wa (AddrAUS.a_dsl_step_6 + 4 * k)) 4 = Some (firstn 4 (skipn (Z.to_nat (4 * k)) JT50A)).
Proof.
  intros m k MI Hk.
  pose proof (bytes_at_ov_read psegsAUS m AddrAUS.a_dsl_step_6 JT50A (Z.to_nat (4 * k)) 4 (jt50A_bytes m MI)) as R.
  rewrite Z2Nat.id in R by lia. apply R. cbn [length JT50A]. lia.
Qed.


Lemma divisor : forall m, mem_inv psegsAUS m ->
 ov_read_bytes psegsAUS m (wa AddrAUS.a_dsl_step_5) 8 = Some (le8 (wz 3074457345618258603)).
Proof.
 intros m MI. assert (B:bytes_at psegsAUS m AddrAUS.a_dsl_step_5 (le8 (wz 3074457345618258603))).
 { apply ro_bytes_at;[exact MI|lia|cbn;lia|apply ro_bytes_b_sound;vm_compute;reflexivity]. }
 exact (bytes_at_ov_read _ _ _ _ 0 8 B ltac:(reflexivity)).
Qed.

Lemma first_byte : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz pc_whence) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_hget) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold pc_hget. zrun_toA K. Qed.

Lemma second_byte : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz pc_offset) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_whence) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold pc_whence. zrun_toA K. Qed.

Lemma read_short : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz pc_magnitude) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_offset) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold pc_offset. zrun_toA K. Qed.

Lemma missing : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_magnitude) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold pc_magnitude,SAU_DEPI in *. zstep. try (brF_t B). do 2 zstep. exact K. Qed.

Lemma found : forall (Q : machine_state -> Prop) (RNG : footprint) (pv:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<pv<2^64 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_index) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_magnitude) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros HR K. unfold pc_magnitude,pc_index in *. zstep. brF_f B. exact K. Qed.

Lemma reduce_offset : forall (Q : machine_state -> Prop) (RNG : footprint) (sp fb n x:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=x<256 -> 0<=n<2^64 -> 0<=sp<2^47 -> 0<=fb<2^47 ->
 mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+112) [C8 (wz n)] -> rng RNG (sp+112) 8 ->
 rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall z11 z13:word, evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz (x mod 6)) z11 (wz (if n =? 2 then 1 else 0)) z13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x10 (wz (fb+96)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_flag) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x22 (wz x) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_index) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros XR NR SR FR0 MI CW RS RI K. pose proof (divisor m MI) as DIV.
 unfold pc_index,pc_flag in *. do 13 zstep.
 match goal with |- context [wz (Z.land x 255 + ?u)] =>
   replace (Z.land x 255 + u) with (x mod 6) by (clear -XR;byte_eq20 x XR) end.
 match goal with |- context [Z.b2z (?e <? 1)] =>
   replace (Z.b2z (e <? 1)) with (if n =? 2 then 1 else 0)
     by (destruct (Z.eqb_spec n 2) as [->|NE];[vm_compute;reflexivity|];rewrite (proj2 (Z.ltb_ge _ _));[reflexivity|Z.div_mod_to_equations;lia]) end.
 eapply K. Qed.

Lemma fold_index : forall (Q : machine_state -> Prop) (RNG : footprint) (k fl wh:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=k<6 -> (fl=0 \/ fl=1) -> 0<=wh<256 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (SA_A50_walk.sa50_os k fl)) (wz 4) (wz fl) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (wh mod 4)) x25 x26 x27 x28 x29 x30 x31) FR (wz pc_pick) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz k) x11 (wz fl) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz wh) x25 x26 x27 x28 x29 x30 x31) FR (wz pc_flag) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K6 FL WH K. unfold pc_flag,pc_pick in *. do 9 zstep.
 match goal with |- context [Z.land wh 3] => replace (Z.land wh 3) with (wh mod 4) by (clear - WH;byte_eq20 wh WH) end.
 assert (CASES:k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5) by lia.
 destruct FL as [H|H];subst fl;destruct CASES as [H|[H|[H|[H|[H|H]]]]];subst k; try exact K.
 all: lazymatch type of K with context [SA_A50_walk.sa50_os ?b ?f] =>
   match goal with |- context [wz (Z.land b 255 + ?v)] =>
     rewrite (Z_to_bv_eqm (Z.land b 255+v) (SA_A50_walk.sa50_os b f)) by (vm_compute;reflexivity) end end;exact K. Qed.
Definition case_pc (k:Z) := if k =? 0 then SA50_CALL else if k =? 1 then SA50_NEG else if k =? 2 then SA50_MIN
  else if k =? 3 then SA50_TELLC else if k =? 4 then SA50_X16 else SA50_NX16.

Lemma pick : forall (Q : machine_state -> Prop) (RNG : footprint) (k:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=k<6 -> mem_inv psegsAUS m -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall z10 z11:word, evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 z11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (case_pc k)) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz k) (wz 4) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_pick) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros KR MI RI K.
 unfold pc_pick in *. assert (CASES:k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4 \/ k=5) by lia.
 destruct CASES as [E|[E|[E|[E|[E|E]]]]];subst k.
 all: lazymatch type of K with context [case_pc ?i] =>
     try (let RD := fresh "table_word" in pose proof (jt50A_read m i MI ltac:(lia)) as RD;vm_compute in RD) end.
 all: zstep;first [(brF_t HB;try clear HB);do 7 zstep;eapply K|(brF_f HB;try clear HB);zstep;eapply K]. Qed.
