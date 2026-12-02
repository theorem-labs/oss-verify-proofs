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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition saved (sp:Z) (ra x8 x9 x18:word) (m:mem) := exists junk, rw_cells psegsAS m (sp-16) [CB 8 junk;C8 ra].
Section Call.
Context {rc:runConstT}.
Lemma enter (Q:machine_state->Prop) (RNG:footprint) sp vA kind lo (m:mem) (FR:bvmap 5 word) (fc:bv 32)
 (ra x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word):
 stk psegsAS m lo sp -> mem_inv psegsAS m -> shbase_ok psegsAS m -> rng RNG lo (sp-lo) ->
 rng RNG AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> ATOP <= lo -> lo+16<=sp -> sp<2^47 ->
 (forall m' y12, saved sp ra x8 x9 x18 m' -> stk psegsAS m' lo (sp-16) -> mem_inv psegsAS m' ->
    munch [(sp-16,sp)] m m' -> wmono psegsAS m m' -> evtF psegsAS RNG Q (MS (mkR ra (wz (sp-16)) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz kind) y12 x13 (wz SHB) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_hdrop + 0x14))) fc None m' (seg_rom psegsAS))) ->
 evtF psegsAS RNG Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz kind) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAS.f_dsl_hdrop) fc None m (seg_rom psegsAS)).
Proof.
 intros ST MI (GOT & SHV) FS FI HLO DEP SP K. pose proof (@ATOP_lo rc) as AL.
 unfold A_SHGOT,A_SHVAR in GOT,SHV.
 pose proof (munch_refl [(sp-16,sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
 zstep. carve_frame 16%nat ST. do 1 zstep.
 do 3 zstep. eapply K; [unfold saved; eexists; eassumption|exact ST|exact MI|exact MU|exact WM].
Qed.
Lemma finish (found:bool) Q RNG sp lo m FR fc ra x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 saved sp ra x8 x9 x18 m -> rng RNG lo (sp-lo) -> lo+16<=sp -> 0<=lo -> sp<2^47 ->
 evtF psegsAS RNG Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (Z.b2z found)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 (wz (sp-16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (if found then (wz (addr! (AddrAS.f_dsl_hdrop+0xec))) else (wz (addr! (AddrAS.f_dsl_hdrop+0xf4)))) fc None m (seg_rom psegsAS)).
Proof.
 intros (junk & saved_regs) rs room lo_pos top end_. unfold saved in saved_regs.
 destruct found;cbn [Z.b2z] in end_ |- *.
 - do 5 zstep. replace (sp-16+16) with sp by lia. exact end_.
 - do 4 zstep. replace (sp-16+16) with sp by lia. exact end_.
Qed.

Lemma clear Q RNG vA slot m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :
 evtF psegsAS RNG Q (MS (mkR (wz (addr! (AddrAS.f_dsl_hdrop+0xec))) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz slot) (wz slot) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAS.f_dsl_hclear) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 (wz slot) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_hdrop+0xe4))) fc None m (seg_rom psegsAS)).
Proof. intro next. do 2 zstep. exact next. Qed.
End Call.
