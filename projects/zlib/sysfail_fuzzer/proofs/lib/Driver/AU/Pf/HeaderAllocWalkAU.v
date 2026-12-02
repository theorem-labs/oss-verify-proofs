(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderReadWalkAU.
Definition extra_alloc : Z := addr! (AddrAUS.f_dsl_step+0x1dd4).
Definition name_select : Z := addr! (AddrAUS.f_dsl_step+0x377c).
Definition name_alloc : Z := addr! (AddrAUS.f_dsl_step+0x378c).
Definition comment_select : Z := addr! (AddrAUS.f_dsl_step+0x3794).
Definition comment_alloc : Z := addr! (AddrAUS.f_dsl_step+0x37a8).
Definition fields : Z := addr! (AddrAUS.f_dsl_step+0x37b4).
Section Walk.
Context {rc:runConstT}.
Variables (Q:machine_state->Prop)(R:footprint)(m:mem)(fr:bvmap 5 word)(fc:bv 32).
Lemma extra_buffer (s1 size:Z)(prior:word) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=s1 -> s1+120<=2^64 -> s1 mod 8=0 -> mem_inv psegsAUS m -> 0<=size<2^64 -> rw_cells psegsAUS m (s1+88) [C8 prior] -> rng R (s1+88) 8 -> 
 (size=0 -> forall mx, munch [(s1+88,s1+96)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (s1+88) [C8 x25] -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x10 x22 x23 (wz size)
        (wz 0) x26 x27 x28 x29 x30 x31) fr (wz name_select) fc None mx (seg_rom psegsAUS))) ->
 (size<>0 -> forall mx, munch [(s1+88,s1+96)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (s1+88) [C8 x25] -> evtF psegsAUS R Q (MS (mkR (wz extra_alloc) x2 x3 x4 x5 x6 x7 x8 (wz s1)
        x25 (wz size) x12 x13 x14 x15 x16 x17
        x18 x19 x20 x10 x22 x23 (wz size)
        x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_zalloc) fc None mx (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 (wz size)
        x25 x26 x27 x28 x29 x30 x31) fr (wz HeaderReadWalkAU.comment_ret) fc None m (seg_rom psegsAUS)).
Proof.
 intros floor top align valid range cell region empty present.
 unfold HeaderReadWalkAU.comment_ret,name_select,extra_alloc in *.
 pose proof (munch_refl [(s1+88,s1+96)] m) as mu;pose proof (wmono_refl psegsAUS m) as mono.
 do 3 zstep.
 destruct (Z.eq_dec size 0) as [->|nz].
 - brF_f B0; do 2 zstep. eapply (empty eq_refl);eassumption.
 - brF_t B0; do 3 zstep. eapply (present nz);eassumption.
Qed.
Lemma name_buffer (s1 size:Z)(vm:word) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 0<=s1 -> s1+120<=2^64 -> s1 mod 8=0 -> mem_inv psegsAUS m -> 0<=size<2^64 -> rw_cells psegsAUS m (s1+88) [C8 vm] -> rng R (s1+88) 8 -> 
 (size=0 -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
        (wz 0) x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 (wz size) x28 x29 x30 x31) fr (wz comment_select) fc None m (seg_rom psegsAUS))) ->
 (size<>0 -> evtF psegsAUS R Q (MS (mkR (wz name_alloc) x2 x3 x4 x5 x6 x7 x8 (wz s1)
        vm (wz size) x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 (wz size) x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 (wz size) x28 x29 x30 x31) fr (wz name_select) fc None m (seg_rom psegsAUS)).
Proof. intros floor top align valid range slot region empty present;unfold name_select,name_alloc,comment_select in *;zstep.
 destruct (Z.eq_dec size 0) as [->|nz].
 - brF_t B0;zstep;exact (empty eq_refl).
 - brF_f B0;do 3 zstep;exact (present nz).
Qed.
Lemma comment_buffer (s1 size:Z)(prior vm:word) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=s1 -> s1+120<=2^64 -> s1 mod 8=0 -> mem_inv psegsAUS m -> 0<=size<2^64 -> rw_cells psegsAUS m (s1+80) [C8 prior] -> rng R (s1+80) 8 -> rw_cells psegsAUS m (s1+88) [C8 vm] -> rng R (s1+88) 8 -> 
 (size=0 -> forall mx, munch [(s1+80,s1+88)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (s1+80) [C8 x10] -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
        x10 x11 x12 x13 (wz 0) x15 x16 x17
        x18 x19 x20 (wz size) x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz fields) fc None mx (seg_rom psegsAUS))) ->
 (size<>0 -> forall mx, munch [(s1+80,s1+88)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (s1+80) [C8 x10] -> evtF psegsAUS R Q (MS (mkR (wz comment_alloc) x2 x3 x4 x5 x6 x7 x8 (wz s1)
        vm (wz size) x12 x13 x14 x15 x16 x17
        x18 x19 x20 (wz size) x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_zalloc) fc None mx (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1)
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 (wz size) x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz comment_select) fc None m (seg_rom psegsAUS)).
Proof.
 intros floor top align valid range cell region reader read_range empty present.
 unfold comment_select,fields,comment_alloc in *.
 pose proof (munch_refl [(s1+80,s1+88)] m) as mu;pose proof (wmono_refl psegsAUS m) as mono.
 assert (read:forall mx,munch [(s1+80,s1+88)] m mx -> wmono psegsAUS m mx -> rw_cells psegsAUS mx (s1+88) [C8 vm]).
 { intros mx mu2 wm;eapply rw_cells_transport;[exact reader|exact mu2|exact wm|];cbn [disjoint_from cells_size csize];split;[right;lia|exact I]. }
 do 2 zstep.
 lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (vmcell:rw_cells psegsAUS mx (s1+88) [C8 vm]) by (apply read;assumption) end.
 destruct (Z.eq_dec size 0) as [->|nz].
 - brF_t B0; do 1 zstep. eapply (empty eq_refl);eassumption.
 - brF_f B0; do 3 zstep. eapply (present nz);eassumption.
Qed.
Lemma extra_return (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x10 x26 x27 x28 x29 x30 x31) fr (wz name_select) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz extra_alloc) fc None m (seg_rom psegsAUS)).
Proof. intro next;unfold extra_alloc,name_select in *. do 2 zstep;exact next. Qed.
Lemma name_return (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz comment_select) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz name_alloc) fc None m (seg_rom psegsAUS)).
Proof. intro next;unfold name_alloc,comment_select in *. do 1 zstep;exact next. Qed.
Lemma comment_return (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x10 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz fields) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
        x10 x11 x12 x13 x14 x15 x16 x17
        x18 x19 x20 x21 x22 x23 x24
        x25 x26 x27 x28 x29 x30 x31) fr (wz comment_alloc) fc None m (seg_rom psegsAUS)).
Proof. intro next;unfold comment_alloc,fields in *. do 2 zstep;exact next. Qed.
End Walk.
