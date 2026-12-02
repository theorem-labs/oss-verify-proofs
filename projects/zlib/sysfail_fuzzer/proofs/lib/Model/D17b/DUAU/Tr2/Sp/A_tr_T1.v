(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA StackA RTlsA ASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require PSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_tr_T0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma cut24 : forall m A x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 24 x] -> exists x0 x1 x2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 8 x0; CB 8 x1; CB 8 x2].
Proof.
  intros m A x H. apply (rw_cells_split_CB psegs m A [] 24 x [] [8; 8; 8]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 3 eexists. exact H.
Qed.
 
Lemma cells_bytes_mapC1 : forall x, cells_bytes (map C1 x) = x.
Proof. induction x as [|b x IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma cells_size_mapC1 : forall x, cells_size (map C1 x) = length x.
Proof. induction x as [|b x IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma cells_wf_mapC1 : forall x, cells_wf (map C1 x).
Proof. induction x as [|b x IH]; cbn; [exact I| split; [exact I| exact IH]]. Qed.
Lemma cut60C1 : forall m A x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 60 x] -> exists y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [C1 y0; C1 y1; C1 y2; C1 y3; C1 y4; C1 y5; C1 y6; C1 y7; C1 y8; C1 y9; C1 y10; C1 y11; C1 y12; C1 y13; C1 y14; C1 y15; C1 y16; C1 y17; C1 y18; C1 y19; C1 y20; C1 y21; C1 y22; C1 y23; C1 y24; C1 y25; C1 y26; C1 y27; C1 y28; C1 y29; C1 y30; C1 y31; C1 y32; C1 y33; C1 y34; C1 y35; C1 y36; C1 y37; C1 y38; C1 y39; C1 y40; C1 y41; C1 y42; C1 y43; C1 y44; C1 y45; C1 y46; C1 y47; C1 y48; C1 y49; C1 y50; C1 y51; C1 y52; C1 y53; C1 y54; C1 y55; C1 y56; C1 y57; C1 y58; C1 y59].
Proof.
  intros m A x H.
  assert (L : length x = 60%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast psegs m A [CB 60 x] (map C1 x)) in H;
    [| apply cells_wf_mapC1| rewrite cells_bytes_mapC1; cbn; rewrite app_nil_r; reflexivity| rewrite cells_size_mapC1, L; reflexivity].
  do 60 (destruct x as [|? x]; [discriminate L| injection L as L]). destruct x; [| discriminate L].
  cbn [map] in H. do 60 eexists. exact H.
Qed.
 
Lemma byte_m8 : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))) = Z_to_bv 8 0xf8.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma byte_m14 : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))) = Z_to_bv 8 0xf2.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma byte_m15 : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))) = Z_to_bv 8 0xf1.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
 
Lemma rw_cells_app_join : forall m A B cs1 cs2,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A cs1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (cs1 ++ cs2).
Proof.
  intros m A B cs1 cs2 [[W1 B1] H1] [[W2 B2] H2] EB. subst B.
  destruct H1 as (H10 & H11 & H12). destruct H2 as (H20 & H21 & H22).
  split; split.
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app. rewrite (cells_bytes_length cs1 W1). split; assumption.
  - lia.
  - rewrite cells_size_app, Nat2Z.inj_add. split; [lia|].
    intros i Hi. destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply H12; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply H22. lia.
Qed.

Section TrT1.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Definition A_TR_SM5RET : Z := (AddrAU.f_target_run + 0x80).
Definition A_TR_SHF8RA : Z := (AddrAU.f_target_run + 0x1f0).



Lemma A_tr_T1sh : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 : byte),
  0 <= SF -> SF + 60 <= 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m SF [C1 y0; C1 y1; C1 y2; C1 y3; C1 y4; C1 y5; C1 y6; C1 y7; C1 y8; C1 y9; C1 y10; C1 y11; C1 y12; C1 y13; C1 y14; C1 y15; C1 y16; C1 y17; C1 y18; C1 y19; C1 y20; C1 y21; C1 y22; C1 y23; C1 y24; C1 y25; C1 y26; C1 y27; C1 y28; C1 y29; C1 y30; C1 y31; C1 y32; C1 y33; C1 y34; C1 y35; C1 y36; C1 y37; C1 y38; C1 y39; C1 y40; C1 y41; C1 y42; C1 y43; C1 y44; C1 y45; C1 y46; C1 y47; C1 y48; C1 y49; C1 y50; C1 y51; C1 y52; C1 y53; C1 y54; C1 y55; C1 y56; C1 y57; C1 y58; C1 y59] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG SF 60 ->
  (forall (m' : word -> option byte),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' SF [C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf8); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2); C1 (Z_to_bv 8 0xf2)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SF, SF + 60)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_TR_SHF8RA) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (SF + 60)) (Z_to_bv 64 81)
                a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) s4 s5 (Z_to_bv 64 (SF + 60)) (Z_to_bv 64 SF) s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 AddrAU.f___asan_set_shadow_f8) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-15)) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) s4 s5 s6 (Z_to_bv 64 SF) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f_target_run + 0xf0)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegs)).
Proof.
  intros until y59. intros SF0 SFB SH60 MI RSH K.
  unfold A_TR_SHF8RA in K.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [(SF, SF + 60)] m) as MU2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegs m) as WM2.
   
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 4%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 4%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 4%nat) with 4 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 5%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 5%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 5%nat) with 5 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 6%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 6%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 6%nat) with 6 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 7%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 7%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 7%nat) with 7 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 0%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 0%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-15))) in SHn.
  change (Z.of_nat 0%nat) with 0 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 1%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 1%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-15))) in SHn.
  change (Z.of_nat 1%nat) with 1 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 2%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 2%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-15))) in SHn.
  change (Z.of_nat 2%nat) with 2 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 3%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 3%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-15)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-15))) in SHn.
  change (Z.of_nat 3%nat) with 3 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 12%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 12%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 12%nat) with 12 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 13%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 13%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 13%nat) with 13 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 14%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 14%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 14%nat) with 14 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 15%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 15%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 15%nat) with 15 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 8%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 8%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 8%nat) with 8 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 9%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 9%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 9%nat) with 9 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 10%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 10%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 10%nat) with 10 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 11%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 11%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 11%nat) with 11 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 20%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 20%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 20%nat) with 20 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 21%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 21%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 21%nat) with 21 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 22%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 22%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 22%nat) with 22 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 23%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 23%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 23%nat) with 23 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 16%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 16%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 16%nat) with 16 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 17%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 17%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 17%nat) with 17 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 18%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 18%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 18%nat) with 18 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 19%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 19%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 19%nat) with 19 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 28%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 28%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 28%nat) with 28 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 29%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 29%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 29%nat) with 29 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 30%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 30%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 30%nat) with 30 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 31%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 31%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 31%nat) with 31 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 24%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 24%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 24%nat) with 24 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 25%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 25%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 25%nat) with 25 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 26%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 26%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 26%nat) with 26 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 27%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 27%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 27%nat) with 27 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 36%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 36%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 36%nat) with 36 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 37%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 37%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 37%nat) with 37 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 38%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 38%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 38%nat) with 38 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 39%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 39%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 39%nat) with 39 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 32%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 32%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 32%nat) with 32 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 33%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 33%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 33%nat) with 33 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 34%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 34%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 34%nat) with 34 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 35%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 35%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 35%nat) with 35 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 44%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 44%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 44%nat) with 44 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 45%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 45%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 45%nat) with 45 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 46%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 46%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 46%nat) with 46 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 47%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 47%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 47%nat) with 47 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 40%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 40%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 40%nat) with 40 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 41%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 41%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 41%nat) with 41 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 42%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 42%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 42%nat) with 42 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 43%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 43%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 43%nat) with 43 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 52%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 52%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 52%nat) with 52 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 53%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 53%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 53%nat) with 53 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 54%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 54%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 54%nat) with 54 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 55%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 55%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 55%nat) with 55 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 48%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 48%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 48%nat) with 48 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 49%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 49%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 49%nat) with 49 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 50%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 50%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 50%nat) with 50 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 51%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 51%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-8)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-8))) in SHn.
  change (Z.of_nat 51%nat) with 51 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 56%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 56%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 56%nat) with 56 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 57%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 57%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 57%nat) with 57 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 58%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 58%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 58%nat) with 58 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
  zstep.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegs _ _ _ 59%nat _ (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14))))) SH60 eq_refl eq_refl I) as SHn.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegs _ _ _ 59%nat _ 1%nat SH60 eq_refl eq_refl) as HSt.
  change (cbytes (C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (-14)))))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le1 (Z_to_bv 64 (-14))) in SHn.
  change (Z.of_nat 59%nat) with 59 in *.
  clear SH60. store_done. try clear HSt. cbn [cell_upd csize Nat.eqb Nat.sub] in SHn. rename SHn into SH60.
   
  zstep. zstep. zstep. zstep.
  rewrite ?byte_m8, ?byte_m14, ?byte_m15 in SH60.
  eapply K; [exact SH60| exact MU2| exact WM2| exact MI].
Qed.

Lemma A_tr_T1 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (SPE lo cfgA Lc payA PL Fk : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (sv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpInv.svregs)
    (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b30 b31 b33 b34 b35 b36 b37 b38 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 c1 c2 c3 u c4 jx hs xs : list byte) (X : Z),
  AddrAU.img_hi <= lo -> lo + 656 <= SPE -> SPE <= 2^47 -> SPE mod 16 = 0 ->
  0 < Fk -> Fk mod 64 = 0 -> Fk + 2048 <= 2^47 ->
  (Fk + 24 <= SPE + -656 \/ SPE <= Fk) ->
  (ShadowA.shadow_of Fk + 60 <= SPE + -656 \/ SPE <= ShadowA.shadow_of Fk) ->
  (ShadowA.shadow_of Fk + 60 <= Fk \/ Fk + 24 <= ShadowA.shadow_of Fk) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (tr_s1 SPE) (frA (CB 8 b0) (CB 8 b1) (CB 8 b2) (CB 8 b3) (CB 8 b4) (CB 8 b5) (CB 8 b6) (CB 8 b7) (CB 8 b8) (CB 8 b9) (CB 8 b10) (CB 8 b11) (CB 8 b12) (CB 8 b13) (CB 8 b14) (CB 8 b15) (CB 8 b16) (CB 8 b17) (CB 8 b18) (CB 8 b19) (CB 8 b20) (CB 8 b21) (CB 8 b22) (CB 8 b23) (CB 8 b24) (CB 8 b25) (CB 8 b26) (CB 8 b27) (C8 (Z_to_bv 64 payA)) (C8 (Z_to_bv 64 PL)) (CB 8 b30) (CB 8 b31) (C8 (Z_to_bv 64 Lc)) (CB 8 b33) (CB 8 b34) (CB 8 b35) (CB 8 b36) (CB 8 b37) (CB 8 b38) (C8 (Z_to_bv 64 ShadowA.SHB)) (CB 8 b40) (CB 8 b41) (CB 8 b42) (CB 8 b43) (CB 8 b44) (CB 8 b45) (CB 8 b46) (CB 8 b47) (CB 8 b48) (CB 8 b49) (CB 8 b50) c1 c2 c3 u c4) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m X [CB 16 jx] ->
  ((X = SPE + -656 /\ tr_s1 SPE = SPE + -640) \/ (X = tr_s1 SPE + 536 /\ tr_s1 SPE = SPE + -656)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (SPE + -104) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpInv.sv_cells sv) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m Fk [CB 24 hs] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (ShadowA.shadow_of Fk) [CB 60 xs] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegs m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (SPE + -656) 656 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG Fk 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ShadowA.shadow_of Fk) 60 ->
  (forall (m' : word -> option byte) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b30 b31 b33 b34 b35 b36 b37 b38 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 c1 c2 c3 u c4 : list byte),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' (tr_s1 SPE) (frA (CB 8 b0) (CB 8 b1) (CB 8 b2) (CB 8 b3) (CB 8 b4) (CB 8 b5) (CB 8 b6) (CB 8 b7) (CB 8 b8) (CB 8 b9) (CB 8 b10) (CB 8 b11) (CB 8 b12) (CB 8 b13) (CB 8 b14) (CB 8 b15) (CB 8 b16) (CB 8 b17) (CB 8 b18) (CB 8 b19) (CB 8 b20) (CB 8 b21) (CB 8 b22) (CB 8 b23) (CB 8 b24) (CB 8 b25) (CB 8 b26) (CB 8 b27) (C8 (Z_to_bv 64 payA)) (C8 (Z_to_bv 64 PL)) (CB 8 b30) (CB 8 b31) (C8 (Z_to_bv 64 Lc)) (CB 8 b33) (CB 8 b34) (CB 8 b35) (CB 8 b36) (CB 8 b37) (CB 8 b38) (C8 (Z_to_bv 64 ShadowA.SHB)) (CB 8 b40) (CB 8 b41) (CB 8 b42) (CB 8 b43) (CB 8 b44) (CB 8 b45) (CB 8 b46) (CB 8 b47) (CB 8 b48) (CB 8 b49) (C8 (Z_to_bv 64 Fk)) c1 c2 c3 u c4) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' X [CB 16 jx] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' (SPE + -104) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpInv.sv_cells sv) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' Fk ASpFrame.fkhdr_cells ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' (ShadowA.shadow_of Fk) (map (fun v => C1 (Z_to_bv 8 v)) (repeat 0xf1 4)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' (ShadowA.shadow_of Fk + 4) ASpFrame.fkband_cells ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SPE + -656, SPE); (Fk, Fk + 24); (ShadowA.shadow_of Fk, ShadowA.shadow_of Fk + 60)] m m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_TR_SHF8RA) (Z_to_bv 64 (tr_s1 SPE)) gp (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 SPE)
                (Z_to_bv 64 (tr_s1 SPE)) (Z_to_bv 64 (ShadowA.shadow_of Fk + 60)) (Z_to_bv 64 81) (Z_to_bv 64 ASpFrame.A_TARGET_RUN) a3 a4 a5 a6 a7
                (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14)) (Z_to_bv 64 Fk) (Z_to_bv 64 Fk) (Z_to_bv 64 (ShadowA.shadow_of Fk + 60))
                (Z_to_bv 64 (ShadowA.shadow_of Fk)) (Z_to_bv 64 cfgA) s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrAU.f___asan_set_shadow_f8) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_TR_SM5RET) (Z_to_bv 64 (tr_s1 SPE)) gp (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 SPE)
             (Z_to_bv 64 (tr_s1 SPE)) (Z_to_bv 64 Fk) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (Z_to_bv 64 cfgA) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 A_TR_SM5RET) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegs)).
Proof.
  intros until X. intros LO SPEh SPE47 SPE16 F0 F64 F47 DH DS DHS FRM LFT XC SV HD SH MI RS RH RSH K.
  pose proof (tr_s1_cases SPE ltac:(lia) SPE16) as [TS TM].
  

  assert (TB : SPE + -656 <= tr_s1 SPE /\ tr_s1 SPE + 536 <= SPE + -104) by (destruct TS as [E|E]; rewrite E; lia).
  assert (RS1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (tr_s1 SPE) 536)
    by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub' RNG (SPE + -656) 656 (tr_s1 SPE) 536 RS); lia).
   
  lazymatch type of TS with ?T => change (id T) in TS end. lazymatch type of TM with ?T => change (id T) in TM end.
  lazymatch type of SPE16 with ?T => change (id T) in SPE16 end. lazymatch type of F64 with ?T => change (id T) in F64 end.
  lazymatch type of XC with ?T => change (id T) in XC end.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [(SPE + -656, SPE); (Fk, Fk + 24); (ShadowA.shadow_of Fk, ShadowA.shadow_of Fk + 60)] m) as MU.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegs m) as WM.
  destruct (cut24 _ _ _ HD) as (h0 & h1 & h2 & HD3). clear HD.
  unfold frA in FRM. unfold A_TR_SM5RET, A_TR_SHF8RA.
  unfold ShadowA.shadow_of in DS, DHS, SH, RSH, MU.
   
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpInv.sv_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.saves_cells in SV.
   
  zstep. zstep. zstep. zstep. brF_t K0. clear K0.
   
  destruct (rw_cells_app_inv _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 c2; CB 8 b21; CB 8 b22; CB 8 b23; CB 8 b24; CB 8 b25; CB 8 b26; CB 8 b27; C8 (Z_to_bv 64 payA); C8 (Z_to_bv 64 PL); CB 8 b30; CB 8 b31; C8 (Z_to_bv 64 Lc); CB 8 b33; CB 8 b34; CB 8 b35; CB 8 c3; CB 8 b36; CB 8 b37; CB 8 b38; C8 (Z_to_bv 64 ShadowA.SHB); CB 8 b40; CB 8 b41; CB 8 b42; CB 8 b43; CB 8 b44; CB 8 b45; CB 8 b46; CB 8 b47; CB 8 b48; CB 8 b49; CB 16 u] _ FRM) as [FRMa FRMb]. clear FRM.
  cbn [cells_size csize Nat.add] in FRMb. change (Z.of_nat 496) with 496 in FRMb.
   
  destruct (rw_cells_app_inv _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 c2; CB 8 b21; CB 8 b22; CB 8 b23; CB 8 b24; CB 8 b25; CB 8 b26; CB 8 b27; C8 (Z_to_bv 64 payA); C8 (Z_to_bv 64 PL); CB 8 b30; CB 8 b31; C8 (Z_to_bv 64 Lc); CB 8 b33; CB 8 b34; CB 8 b35; CB 8 c3; CB 8 b36; CB 8 b37; CB 8 b38] _ FRMa) as [FA1 FA23]. clear FRMa.
  cbn [cells_size csize Nat.add] in FA23. change (Z.of_nat 392) with 392 in FA23.
  destruct (rw_cells_app_inv _ (tr_s1 SPE + 392) [C8 (Z_to_bv 64 ShadowA.SHB)] _ FA23) as [FA2 FA3]. clear FA23.
  cbn [cells_size csize Nat.add] in FA3. change (Z.of_nat 8) with 8 in FA3.
   
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ _ _ _ ?mm _) =>
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [(tr_s1 SPE + 496, tr_s1 SPE + 536); (Fk, Fk + 24);
                                         (Z.shiftr Fk 3 + ShadowA.SHB, Z.shiftr Fk 3 + ShadowA.SHB + 60)] mm) as MU3;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegs mm) as WM3 end.
  lazymatch type of FA1 with ?T => change (id T) in FA1 end. lazymatch type of FA3 with ?T => change (id T) in FA3 end.
  lazymatch type of SV with ?T => change (id T) in SV end. lazymatch type of LFT with ?T => change (id T) in LFT end.
   
  zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
   
  zstep. zstep. zstep.
   
  set (SF := Z.shiftr Fk 3 + ShadowA.SHB) in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_bound psegs _ _ _ SH) as SFB. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SFB.
  assert (ESF : id (SF = Z.shiftr Fk 3 + ShadowA.SHB)) by reflexivity. clearbody SF.
   
  destruct (cut60C1 _ _ _ SH) as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & y32 & y33 & y34 & y35 & y36 & y37 & y38 & y39 & y40 & y41 & y42 & y43 & y44 & y45 & y46 & y47 & y48 & y49 & y50 & y51 & y52 & y53 & y54 & y55 & y56 & y57 & y58 & y59 & SH60). clear SH.
   
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) =>
    change pc with (AddrAU.f_target_run + 0xf0) end.
  eapply (A_tr_T1sh RNG Q SF); [lia| lia| exact SH60| exact MI| exact RSH| ].
  clear SH60 MI. intros m2 SH60 MU2 WM2 MI.
   
  assert (SUB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.sub_fp [(SF, SF + 60)] [(SPE + -656, SPE); (Fk, Fk + 24); (SF, SF + 60)])
    by (intros ?x (_ & _ & Hx & _); split; [exact Hx| exact I]).
  assert (SUB3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.sub_fp [(SF, SF + 60)] [(tr_s1 SPE + 496, tr_s1 SPE + 536); (Fk, Fk + 24); (SF, SF + 60)])
    by (intros ?x (_ & _ & Hx & _); split; [exact Hx| exact I]).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans _ _ _ _ MU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken _ _ _ _ SUB MU2)) as MUn.
  clear MU SUB. rename MUn into MU.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans _ _ _ _ MU3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken _ _ _ _ SUB3 MU2)) as MUn.
  clear MU3 SUB3. rename MUn into MU3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans psegs _ _ _ WM WM2) as WMn. clear WM. rename WMn into WM.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans psegs _ _ _ WM3 WM2) as WMn. clear WM3. rename WMn into WM3.
   
  unfold id in FA1, FA3, SV, LFT, XC.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ FA2 MU2 WM2 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA2'. clear FA2. rename FA2' into FA2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ FRMb MU2 WM2 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FRMb'. clear FRMb. rename FRMb' into FRMb.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ HD3 MU2 WM2 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as HD3'. clear HD3. rename HD3' into HD3.
  clear MU2 WM2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ FA1 MU3 WM3 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA1'. clear FA1. rename FA1' into FA1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ FA3 MU3 WM3 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA3'. clear FA3. rename FA3' into FA3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ SV MU3 WM3 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as SV'. clear SV. rename SV' into SV.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegs _ _ _ _ _ LFT MU3 WM3 ltac:(cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as LFT'. clear LFT. rename LFT' into LFT.
  clear MU3 WM3.
  pose proof (rw_cells_app_join _ _ _ _ _ FA2 FA3 ltac:(f_equal; reflexivity)) as FA23. clear FA2 FA3.
  pose proof (rw_cells_app_join _ _ _ _ _ FA1 FA23 ltac:(f_equal; reflexivity)) as FRMa. clear FA1 FA23.
  pose proof (rw_cells_app_join _ _ _ _ _ FRMa FRMb ltac:(f_equal; reflexivity)) as FRM. clear FRMa FRMb.
   
  unfold id in ESF. subst SF.
  rewrite ?byte_m8, ?byte_m14, ?byte_m15 in SH60.
  destruct (rw_cells_app_inv _ _ [C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf1); C1 (Z_to_bv 8 0xf1)] _ SH60) as [SHa SHb]. clear SH60.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SHb.
  eapply K; [exact FRM| exact LFT| exact SV| exact HD3| exact SHa| exact SHb| exact MU| exact WM| exact MI].
Qed.
End TrT1.
