(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition saved (sp:Z) (ra x8 x9 x18:word) (m:mem) := rw_cells psegsAUS m (sp-32) [C8 x18;C8 x9;C8 x8;C8 ra].
Section Call.
Context {rc:runConstT}.
Lemma enter (Q:machine_state->Prop) (RNG:footprint) sp vA kind lo (m:mem) (FR:bvmap 5 word) (fc:bv 32)
 (ra x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word):
 stk psegsAUS m lo sp -> mem_inv psegsAUS m -> shbase_ok psegsAUS m -> rng RNG lo (sp-lo) ->
 rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> ATOP <= lo -> lo+32<=sp -> sp<2^47 ->
 (forall m' y11, saved sp ra x8 x9 x18 m' -> stk psegsAUS m' lo (sp-32) -> mem_inv psegsAUS m' ->
    munch [(sp-32,sp)] m m' -> wmono psegsAUS m m' -> evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_hdrop + 0x2c))) (wz (sp-32)) x3 x4 x5 x6 x7 (wz kind) (wz vA) (wz vA) y11 x12 x13 x14 x15 x16 x17 (wz SHB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m' (seg_rom psegsAUS))) ->
 evtF psegsAUS RNG Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz kind) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hdrop) fc None m (seg_rom psegsAUS)).
Proof.
 intros ST MI (GOT & SHV) FS FI HLO DEP SP K. pose proof (@ATOP_lo rc) as AL.
 unfold A_SHGOT,A_SHVAR in GOT,SHV.
 pose proof (munch_refl [(sp-32,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
 zstep. carve_frame 32%nat ST. do 4 zstep.
 do 6 zstep. eapply K; [unfold saved; assumption|exact ST|exact MI|exact MU|exact WM].
Qed.
Lemma after_byte Q RNG sp kind vA val (m:mem) (FR:bvmap 5 word) (fc:bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=vA -> vA+648<=2^47 -> vA mod 8=0 -> evtF psegsAUS RNG Q (MS (mkR y1 (wz (sp-32)) x3 x4 x5 x6 x7 (wz kind) (wz vA) (wz val) (wz 0) x12 (wz (vA+192)) (wz (18446744073709551615-(vA+192))) (wz 16) x16 x17 (wz SHB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_hdrop + 0x40))) fc None m (seg_rom psegsAUS)) -> evtF psegsAUS RNG Q (MS (mkR y1 (wz (sp-32)) x3 x4 x5 x6 x7 (wz kind) (wz vA) (wz val) x11 x12 x13 x14 x15 x16 x17 (wz SHB) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc (wz (addr! (AddrAUS.f_dsl_hdrop + 0x2c)))) fc None m (seg_rom psegsAUS)).
Proof.
 intros L H A K. rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_hdrop + 0x2c))) by (first [split; [apply Z.leb_le|apply Z.ltb_lt];vm_compute;reflexivity|vm_compute;reflexivity]). zstep. zstep. rewrite (land7_mod8 vA) by lia. brF_f G. clear G.
 zstep. zstep. rewrite (lxor_ones64 (vA+192)) by lia. zstep. try rewrite A. exact K.
Qed.
Lemma finish (found:bool) Q RNG sp lo m FR fc ra s0 s1 s2 x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 saved sp ra s0 s1 s2 m -> rng RNG lo (sp-lo) -> lo+32<=sp -> 0<=lo -> sp<2^47 ->
 evtF psegsAUS RNG Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 s0 s1 (wz (Z.b2z found)) x11 x12 x13 x14 x15 x16 x17 s2 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 (wz (sp-32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (if found then (wz (addr! (AddrAUS.f_dsl_hdrop+0x9c))) else (wz (addr! (AddrAUS.f_dsl_hdrop+0xa4)))) fc None m (seg_rom psegsAUS)).
Proof.
 intros saved_regs rs room lo_pos top end_. unfold saved in saved_regs.
 destruct found;cbn [Z.b2z] in end_ |- *.
 - do 8 zstep. replace (sp-32+32) with sp by lia. exact end_.
 - do 7 zstep. replace (sp-32+32) with sp by lia. exact end_.
Qed.

Lemma clear Q RNG vA slot m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_hdrop+0x9c))) x2 x3 x4 x5 x6 x7 x8 (wz vA) (wz vA) (wz slot) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hclear) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz vA) x10 (wz slot) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_hdrop+0x94))) fc None m (seg_rom psegsAUS)).
Proof. intro next. do 2 zstep. exact next. Qed.
End Call.
