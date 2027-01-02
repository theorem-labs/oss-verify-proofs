(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
Section Scan.
Context {rc:runConstT}.
Lemma scan : forall (c:nat) (Q:machine_state->Prop) (RNG:footprint) (t kind vA:Z) (v:vmc) (m:mem) (FR:bvmap 5 word) (fc:bv 32)
    (x1 sp x3 x4 x5 x6 x7 x8 x9 x12 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word),
 VAT psegsAS m vA v -> vmc_wf v -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
 vA mod 8 = 0 -> shz0 psegsAS m vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
 (1 <= c <= 16)%nat -> 0 <= t -> t + Z.of_nat c < 2^31 -> 0 <= kind < 2^31 ->
 (hdrop_scanA (mv_h v) t c kind = None -> forall y5 y12 y13 y15 y17, evtF psegsAS RNG Q (MS (mkR x1 sp x3 x4 y5 x6 x7 x8 x9 (wz vA) (wz kind) y12 y13 (wz SHB) y15 (wz (vA + 192)) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_hdrop + 0xf4))) fc None m (seg_rom psegsAS))) ->
 (forall slot y5 y13 y15 y17, hdrop_scanA (mv_h v) t c kind = Some slot -> evtF psegsAS RNG Q (MS (mkR x1 sp x3 x4 y5 x6 x7 x8 x9 (wz vA) (wz kind) (wz slot) y13 (wz SHB) y15 (wz (vA + 192)) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_hdrop + 0xe4))) fc None m (seg_rom psegsAS))) ->
 evtF psegsAS RNG Q (MS (mkR x1 sp x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz kind) x12 x13 (wz SHB) (wz t) (wz (vA + 192)) (wz (Z.of_nat c)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAS.f_dsl_hdrop + 0x94))) fc None m (seg_rom psegsAS)).
Proof.
 induction c as [|c IH]; intros until x31; intros V WF VR FV AL SZ FSH CR T0 TB KR KN KH; [lia|].
 pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
 set (slot := t mod 16). pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as SR. fold slot in SR.
 destruct (nth_error (mv_h v) (Z.to_nat slot)) as [[[k z] n]|] eqn:NTH.
 2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
 pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
 unfold VSIZE in *. assert (VB : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in VR; lia).
 pose proof (A_hgetA.nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8*81) with 648 in N81. change (Z.to_nat 81) with 81%nat in N81.
 pose proof SZ as bytes. unfold shz0 in bytes. rewrite N81 in bytes.
 pose proof V as V0. apply (proj1 (VAT_hsplit psegsAS m vA v HL)) in V0. destruct V0 as (_ & VH & _).
 destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
 apply (proj1 (hcells_split3 psegsAS m (vA+192) pre (k,z,n) post)) in VH. destruct VH as (_ & VE & _).
 rewrite LPRE,Z2Nat.id in VE by lia. unfold hcell in VE. remember (vA+192+24*slot) as hA eqn:EhA.
 assert (FHA:rng RNG hA 24) by (eapply rng_sub';[exact FV|lia]).
 pose proof FSH as FS. rewrite N81 in FS. change (Z.of_nat 81) with 81 in FS.
 set (SV:=shadow_of vA) in *. assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3*slot)).
 { rewrite EhA. unfold SV,shadow_of. replace (vA+192+24*slot) with (vA+8*(24+3*slot)) by lia. rewrite shr3_add by lia. ring. }
 assert (B81:Z.of_nat (length (repeat (Z_to_bv 8 0) 81))=81) by (rewrite repeat_length;reflexivity).
 zstep. rewrite (land15_mod16A t) by lia. fold slot.
 zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
 replace (slot*2^5-slot*2^3) with (24*slot) by lia.

 
 zstep. replace (vA+192+24*slot) with hA by exact EhA.
 zstep. zstep. rewrite ESH. shz_rd bytes (24+3*slot). zstep. zstep. if_false.
 zstep. rewrite (sx32_small k) by lia. zstep.
 cbn [hdrop_scanA] in KN,KH. fold slot in KN,KH. rewrite NTH in KN,KH.
 destruct (Z.eqb_spec k kind) as [EQ|NE].
 - subst k. brF_t G. apply (KH slot). reflexivity.
 - brF_f G. clear G. zstep. zstep. rewrite (swrap32_id (Z.of_nat (S c) + -1)) by lia || idtac.
   replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia. zstep.
   destruct c as [|k'].
   + brF_f G. clear G. zstep. apply KN. reflexivity.
   + brF_t G. clear G. eapply (IH Q RNG (t+1) kind vA v m); [exact V|exact WF|exact VR|exact FV|exact AL|exact SZ|exact FSH|lia|lia|lia|lia| |].
     * intros miss. apply KN. exact miss.
     * intros slot' y5 y13 y15 y17 found. apply KH. exact found.
Qed.
End Scan.
