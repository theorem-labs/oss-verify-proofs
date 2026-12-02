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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ForgetClearAU ForgetFrameAU ForgetRowsAU.
Open Scope Z_scope.
Definition result (v:vmc) V kind pv (m1 mx:word->option byte) :=
  (mx=m1 /\ prior v kind pv 16) \/
  (exists i n, 0<=i<16 /\ prior v kind pv i /\ nth_error (mv_h v) (Z.to_nat i)=Some(kind,pv,n) /\
     VAT psegsAUS mx V (set_h v (hclear_list (mv_h v) (Z.to_nat i))) /\ munch [(V+24*i+192,V+24*i+192+24)] m1 mx /\
     wmono psegsAUS m1 mx /\ mem_inv psegsAUS mx).
Section Forget.
 Context {rc:runConstT}.
 Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32) (V kind pv SP:Z) (v:vmc).
 Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word).
 Local Notation regs := (scratch R Q FR fc ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6).
 Lemma call (old t0 t1 t2 a3 a4 a5 a6 a7 t3 t4:word) :
   amem_rng V VSIZE -> V mod 8=0 -> V+VSIZE<=SP-16 -> HIGHMEM_LO<=SP-16 -> SP<=2^47 -> SP mod 8=0 ->
   0<=kind<2^31 -> 0<=pv<2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SP-8) [C8 old] ->
   shbase_ok psegsAUS m -> shz0 psegsAUS m V VSIZE -> VAT psegsAUS m V v -> vmc_wf v ->
   rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (SP-8) 8 ->
   rng R V VSIZE -> rng R (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
   (forall m1 mx, munch [(SP-8,SP)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 -> result v V kind pv m1 mx ->
     forall z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4,regs (ret_pc ra) mx (wz SP) z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4) ->
   regs (wz AddrAUS.f_slot_forget) m (wz SP) t0 t1 t2 (wz V) (wz kind) (wz pv) a3 a4 a5 a6 a7 t3 t4.
 Proof.
   intros VR VA VEND LO HI S8 KR PR MI OLD SB SZ V0 WF RI RS RV RSH K.
   assert (VB:0<=V /\ V+648<=2^47) by (unfold amem_rng,VSIZE,HIGHMEM_LO,SHB in VR;lia).
   assert (IST:AddrAUS.img_hi<=SP-16) by (unfold HIGHMEM_LO in LO;lia).
   eapply (enter R Q m FR fc V kind pv SP ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 old);
     [lia|lia|exact VA|exact IST|lia|exact S8|exact MI|exact OLD|exact SB|exact RI|exact RS|].
   intros m1 MU WM MI1 SAVE.
   assert (V1:VAT psegsAUS m1 V v).
   { eapply rw_cells_transport;[exact V0|exact MU|exact WM|]. rewrite vcells_size;cbn [disjoint_from];lia. }
   assert (SZ1:shz0 psegsAUS m1 V VSIZE).
   { eapply (ASpKitSAU.shz0_munch_band [(SP-8,SP)] m m1 V VSIZE);[exact SZ|exact MU| |lia|unfold VSIZE;lia|unfold VSIZE;lia].
     constructor;[unfold amem_rng;cbn [fst snd];right;lia|constructor]. }
   eapply (scan R Q m1 FR fc V kind pv v ra (wz (SP-16)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 16%nat 0);
     [reflexivity|lia|lia|intros j n J;lia|exact V1|exact WF|exact VR|exact VA|exact KR|exact PR|exact SZ1|exact RV|exact RSH| |].
   - intros PRIOR z2 b3 b4 b6 z3 z4. unfold row_state.
     eapply (leave R Q m1 FR fc SP ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6);
       [unfold HIGHMEM_LO in LO;lia|lia|exact S8|exact SAVE|exact RS|].
     apply (K m1 m1 MU WM MI1 (or_introl (conj eq_refl PRIOR))).
   - intros i n IR PRE NTH.
     eapply (clear_row R Q m1 FR fc V kind pv ra (wz (SP-16)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 i n);
       [exact IR|exact VA|exact VR|eapply selected;eassumption|exact MI1|exact SZ1|exact RV|exact RSH|].
     intros mx WX WMX MIX C z0 z1 z2 b0 b1 b2 b3 b4 b5 b6 b7 z3 z4.
     assert (CX:rw_cells psegsAUS mx (SP-8) [C8 ra]).
     { eapply rw_cells_transport;[exact SAVE|exact WX|exact WMX|];cbn [disjoint_from cells_size csize];unfold VSIZE in VEND;lia. }
     eapply (leave R Q mx FR fc SP ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6);
       [unfold HIGHMEM_LO in LO;lia|lia|exact S8|exact CX|exact RS|].
     apply (K m1 mx MU WM MI1). right;exists i,n. split;[exact IR|]. split;[exact PRE|]. split;[exact NTH|].
     split;[eapply clear_result;eassumption|]. exact (conj WX (conj WMX MIX)).
 Qed.
End Forget.
