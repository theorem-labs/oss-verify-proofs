(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Lemma result {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (sp f r sz:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4
  x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31:word)  :
0<=sp<2^47 -> sp mod 8=0 -> 0<=f<=1 -> 0<=r<2^64 -> 0<=sz<17 -> mem_inv psegsAUS m -> wr_at psegsAUS m (sp+80) 8 -> rng RNG
  (sp+80) 8 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz (if sz=?0 then 1 else 0)) x11 x12 x13 x14 x15 x16
  x17 x18 x19 x20 x21 x22 x23 (wz f) (wz sz) (wz r) (wz (Z.lor f r)) x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3300)))
  fc None (write_to_mem m (wa (sp+80)) (le8 (wz (if sz=?0 then 1 else 0)))) (seg_rom psegsAUS)) -> evtF psegsAUS RNG Q (MS (mkR x1
  x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz f) (wz sz) x26 x27 x28 x29 x30 x31)
  FR (wz (addr! (AddrAUS.f_dsl_step+0x32f0))) fc None m (seg_rom psegsAUS)). Proof.
intros S A F R B MI W IN K. pose proof (wr_at_store_ok psegsAUS m (sp+80) 8 0 8 W ltac:(lia) ltac:(lia)) as CAN. rewrite Z.add_0_r in CAN.
do 3 zstep. destruct (Z.eq_dec sz 0) as [->|NE].
- zstep;exact K.
- rewrite (proj2 (Z.eqb_neq _ _) NE) in K. rewrite (proj2 (Z.ltb_ge sz 1)) by lia. zstep;exact K.
Qed.
Lemma open_shadow {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (sh:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4 x5
  x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
0<=sh -> sh+32<=2^64 -> mem_inv psegsAUS m -> (exists old, rw_cells psegsAUS m (sh+22) [C1 old]) -> rng RNG (sh+22) 1 -> (forall
  mx, munch [(sh+22,sh+23)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (sh+22) [C1 (Z_to_bv 8 4)]
  -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24
  x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3308))) fc None mx (seg_rom psegsAUS))) -> evtF psegsAUS RNG Q
  (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  FR (wz (addr! (AddrAUS.f_dsl_step+0x3300))) fc None m (seg_rom psegsAUS)). Proof.
intros S B MI [old C] IN K. pose proof (munch_refl [(sh+22,sh+23)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
do 2 zstep. eapply K;eassumption.
Qed.
Section Error.
Context {rc:runConstT}.
  Lemma sa45_s5b : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 176) [C4 w] ->
    rng RNG (FB + 176) 4 ->
    (forall m', munch [(FB + 176, FB + 180)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 176) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3318))) x2 x3 x4 x5 x6 x7 x8 x9 x23 (wz (FB + 176)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz (addr! (AddrAUS.f_dsl_step+0x3308))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. 
    pose proof (munch_refl [(FB + 176, FB + 180)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 4 zstep.
    eapply K;eassumption.
  Qed.

End Error.
Lemma close_shadow {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (sh FB e:Z) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3
  x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
0<=sh -> sh+32<=2^64 -> 0<=FB -> FB+256<=2^64 -> FB mod 8=0 -> -2^31<=e<2^31 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB+176)
  [C4 (wz e)] -> (exists old, rw_cells psegsAUS m (sh+22) [C1 old]) -> rng RNG (sh+22) 1 -> rng RNG (FB+176) 4 -> (forall mx,
  munch [(sh+22,sh+23)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (sh+22) [C1 (Z_to_bv 8 (-8))]
  -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-8)) x11 x12 x13 x14 x15 (wz e) x17 x18 (wz sh) x20 (wz
  (FB+176)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3324))) fc None mx (seg_rom psegsAUS)))
  -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 (wz (FB+176)) x22 x23
  x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3318))) fc None m (seg_rom psegsAUS)). Proof.
intros S B F FT AL E MI CE [old C] IN RF K. pose proof (munch_refl [(sh+22,sh+23)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
do 2 zstep. replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
zstep. rewrite (sx32_small e) by lia. repeat rewrite Z.add_0_r.
assert (BYTE: Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
assert (LOW: Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
replace (wz 18446744073709551608) with (wz (-8)) by (apply bv_eq;reflexivity).
eapply K;first [eassumption|rewrite <- BYTE;eassumption|rewrite <- LOW;eassumption].
Qed.
Lemma note {rc:runConstT} (Q:machine_state->Prop)(RNG:footprint) (sp:Z)(vm:word) (m:mem)(FR:bvmap 5 word)(fc:bv 32) (x1 x2 x3 x4
  x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)  :
0<=sp<2^47 -> sp mod 8=0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+88) [C8 vm] -> rng RNG (sp+88) 8 -> evtF psegsAUS RNG Q
  (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3344))) x2 x3 x4 x5 x6 x7 x8 (wz sp) vm (wz AddrAUS.d___str__101) x25 x22 x24 x26 x16
  x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
  x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3324))) fc None m (seg_rom psegsAUS)).
Proof. intros S AL MI CELL RF K. do 8 zstep. exact K. Qed.
