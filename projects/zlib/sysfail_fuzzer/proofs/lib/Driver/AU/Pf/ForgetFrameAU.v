(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ForgetScanAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Arr.
Open Scope Z_scope.
Section Frame.
 Context {rc:runConstT}.
 Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32) (V kind pv SP:Z).
 Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word).
 Definition scratch pc (mm:word->option byte) (sp:word) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 :=
   evtF psegsAUS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR pc fc None mm (seg_rom psegsAUS)).
 Lemma enter (old:word) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4:word) :
   0<=V -> V+648<=2^47 -> V mod 8=0 -> AddrAUS.img_hi<=SP-16 -> SP<2^64 -> SP mod 8=0 ->
   mem_inv psegsAUS m -> rw_cells psegsAUS m (SP-8) [C8 old] -> shbase_ok psegsAUS m ->
   rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (SP-8) 8 ->
   (forall m1, munch [(SP-8,SP)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
    rw_cells psegsAUS m1 (SP-8) [C8 ra] ->
    row_state R Q m1 FR fc V kind pv ra (wz (SP-16)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6
      loop_pc 0 t2 (wz (V+192)) a4 a6 t3 t4) ->
   scratch (wz AddrAUS.f_slot_forget) m (wz SP) t0 t1 t2 (wz V) (wz kind) (wz pv) a3 a4 a5 a6 a7 t3 t4.
 Proof.
   intros VL VT AL SI SU S8 MI OLD (GOT & VAR) RI RSP K. unfold scratch,row_state in *.
   pose proof (munch_refl [(SP-8,SP)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   assert (VLIT:AddrAUS.img_lo<=A_SHGOT /\ A_SHGOT+8<=AddrAUS.img_hi /\ AddrAUS.img_lo<=A_SHVAR /\ A_SHVAR+8<=AddrAUS.img_hi) by (repeat split;vm_compute;congruence).
   assert (RG:rng R A_SHGOT 8) by (eapply rng_sub';[exact RI|lia]).
   assert (RV:rng R A_SHVAR 8) by (eapply rng_sub';[exact RI|lia]).
   unfold A_SHGOT,A_SHVAR in *. assert (SP0:0<=SP-16) by (clear -SI;lia).
   pose proof (conj GOT VAR) as GVS.
   zstep. replace (SP+ -16) with (SP-16) by ring.
   replace (SP-8) with (SP-16+8) in * by ring.
   zstep.
   destruct GVS as (G0 & V0).
   lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (G':rw_cells psegsAUS mx A_SHGOT [C8 (wz A_SHVAR)]) by
        (eapply rw_cells_transport;[exact G0|exact MU|exact WM|unfold A_SHGOT,A_SHVAR;cbn [disjoint_from cells_size csize Nat.add];split;[left;lia|exact I]]);
      assert (V':rw_cells psegsAUS mx A_SHVAR [C8 (wz SHB)]) by
        (eapply rw_cells_transport;[exact V0|exact MU|exact WM|unfold A_SHGOT,A_SHVAR;cbn [disjoint_from cells_size csize Nat.add];split;[left;lia|exact I]]) end.
   unfold A_SHGOT,A_SHVAR in *. zstep. rewrite (land7_mod8 V) by lia. zstep. if_false.
   do 7 zstep. rewrite (lxor_ones64 (V+192)) by lia.
   eapply K;eassumption.
 Qed.
 Lemma leave t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 :
    0<=SP-16 -> SP<2^64 -> SP mod 8=0 -> rw_cells psegsAUS m (SP-8) [C8 ra] -> rng R (SP-8) 8 ->
    scratch (ret_pc ra) m (wz SP) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 ->
    scratch (wz exit_pc) m (wz (SP-16)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4.
 Proof.
    intros LO HI AL C R8 K. unfold scratch,exit_pc in *. replace (SP-8) with (SP-16+8) in * by ring.
    do 3 zstep. replace (SP-16+16) with SP by ring. exact K.
 Qed.
End Frame.
