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
Section Clear.
 Context {rc:runConstT}.
 Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32) (V kind pv:Z).
 Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word).
 Lemma clear_row i n :
   0<=i<16 -> V mod 8=0 -> amem_rng V VSIZE -> rw_cells psegsAUS m (V+24*i+192) (hcell(kind,pv,n)) ->
   mem_inv psegsAUS m -> shz0 psegsAUS m V VSIZE -> rng R V VSIZE -> rng R (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
   (forall m', munch [(V+24*i+192,V+24*i+192+24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (V+24*i+192) (hcell hzero) ->
     forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4,
       evtF psegsAUS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz exit_pc) fc None m' (seg_rom psegsAUS))) ->
   row_state R Q m FR fc V kind pv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 hit_pc i
    (wz (shadow_of V+(24+3*i))) (wz (V+24*i+192)) (wz (V+24*i+200)) (wz (V+24*i)) (wz (shadow_of V+(25+3*i))) (wz pv).
 Proof.
   intros IR AL VR VE MI SZ FV FS K. unfold row_state,hit_pc. unfold hcell in VE.
   assert (VL:0<=V /\ V+648<=2^47) by (unfold amem_rng,VSIZE,HIGHMEM_LO,SHB in VR;lia).
   assert (SR:0<=shadow_of V /\ shadow_of V+81<=2^64) by
     (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
   assert (WA:ASpKitSAU.win_amem [(V+24*i+192,V+24*i+192+24)]).
   { constructor;[unfold ASpKitSAU.win_amem,amem_rng in *;cbn [fst snd];unfold VSIZE in VR;lia|constructor]. }
   assert (fresh_shadow:forall mx,munch [(V+24*i+192,V+24*i+192+24)] m mx ->
      u8ro psegsAUS mx (shadow_of V) (repeat (Z_to_bv 8 0) 81)).
   { intros mx MU. rewrite <- (shadow_len V AL). eapply (ASpKitSAU.shz0_munch_band _ m mx V VSIZE);[exact SZ|exact MU|exact WA|lia|unfold VSIZE;lia|unfold VSIZE;lia]. }
   unfold shz0 in SZ. rewrite (shadow_len V AL) in FS,SZ. change (Z.of_nat 81) with 81 in FS. unfold VSIZE in FV.
   assert (ESN:Z.shiftr (V+24*i+208) 3+SHB=shadow_of V+(26+3*i)) by exact (shadow_at V i 26 AL ltac:(lia) ltac:(lia) ltac:(lia)).
   pose proof (munch_refl [(V+24*i+192,V+24*i+192+24)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   shz_rd SZ (24+3*i). zstep. zstep. if_false. zstep.
   lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => pose proof (fresh_shadow mx ltac:(eassumption)) as SP end.
   shz_rd SP (25+3*i). zstep. zstep. if_false. zstep. do 3 zstep. rewrite ESN.
   lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => pose proof (fresh_shadow mx ltac:(eassumption)) as SN end.
   shz_rd SN (26+3*i). zstep. zstep. if_false. zstep. eapply K;eassumption.
 Qed.
End Clear.
