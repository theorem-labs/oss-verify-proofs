(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA StackA RTlsA ASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require PSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma land_m32_s1 : forall SPE, 640 <= SPE <= 2^47 -> Z.land (SPE + -640) 18446744073709551584 = tr_s1 SPE.
Proof.
  intros SPE H. unfold tr_s1, A_TR_REAL.
  change 18446744073709551584 with (Z.land (Z.ones 64) (-32)).
  rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  replace (SPE + -640) with (SPE - 640) by lia. reflexivity.
Qed.



Lemma carve656 : forall m lo SPE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegs m lo SPE -> lo + 656 <= SPE ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegs m lo (SPE + -656)
  /\ exists j0 w j1 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (SPE + -656) [CB 16 j0; CB 8 w; CB 528 j1; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7;
                                      CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13].
Proof.
  intros m lo SPE ST H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegs m lo SPE 656 ST ltac:(lia)) as [ST' [junk FR]].
  change (Z.of_nat 656) with 656 in ST', FR. replace (SPE - 656) with (SPE + -656) in ST', FR by lia.
  split; [exact ST'|].
  apply (rw_cells_split_CB psegs m (SPE + -656) [] 656 junk [] [16; 8; 528; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat)
    in FR; [| reflexivity].
  cbn [app mk_CB_cells] in FR. do 16 eexists. exact FR.
Qed.

 
Lemma rw_cells_app_inv : forall m A cs1 cs2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (cs1 ++ cs2) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A cs1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (H0 & H1 & H2).
  split; split.
  - split; assumption.
  - split; [lia| split; [lia|]]. intros i Hi. apply H2. lia.
  - split; assumption.
  - split; [lia| split; [lia|]]. intros i Hi.
    replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply H2. lia.
Qed.

 
Lemma cut552a : forall m A x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 552 x] -> exists a b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 16 a; CB 536 b].
Proof.
  intros m A x H. apply (rw_cells_split_CB psegs m A [] 552 x [] [16; 536]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 2 eexists. exact H.
Qed.
Lemma cut552b : forall m A x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 552 x] -> exists a b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 536 a; CB 16 b].
Proof.
  intros m A x H. apply (rw_cells_split_CB psegs m A [] 552 x [] [536; 16]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 2 eexists. exact H.
Qed.
Lemma cut536 : forall m A x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 536 x] ->
  exists r1 c1 r2 c2 r3 c3 r4 u f2 c4,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A [CB 112 r1; CB 64 c1; CB 56 r2; CB 8 c2; CB 120 r3; CB 8 c3; CB 112 r4; CB 16 u; CB 8 f2; CB 32 c4].
Proof.
  intros m A x H. apply (rw_cells_split_CB psegs m A [] 536 x [] [112; 64; 56; 8; 120; 8; 112; 16; 8; 32]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 10 eexists. exact H.
Qed.
Lemma words14 : forall m A pre post r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (pre ++ CB 112 r :: post) ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (pre ++ CB 8 b0 :: CB 8 b1 :: CB 8 b2 :: CB 8 b3 :: CB 8 b4 :: CB 8 b5 :: CB 8 b6 :: CB 8 b7 :: CB 8 b8 :: CB 8 b9 :: CB 8 b10 :: CB 8 b11 :: CB 8 b12 :: CB 8 b13 :: post).
Proof.
  intros m A pre post r H. apply (rw_cells_split_CB psegs m A pre 112 r post [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 14 eexists. exact H.
Qed.
Lemma words7 : forall m A pre post r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (pre ++ CB 56 r :: post) ->
  exists b0 b1 b2 b3 b4 b5 b6, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (pre ++ CB 8 b0 :: CB 8 b1 :: CB 8 b2 :: CB 8 b3 :: CB 8 b4 :: CB 8 b5 :: CB 8 b6 :: post).
Proof.
  intros m A pre post r H. apply (rw_cells_split_CB psegs m A pre 56 r post [8; 8; 8; 8; 8; 8; 8]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 7 eexists. exact H.
Qed.
Lemma words15 : forall m A pre post r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (pre ++ CB 120 r :: post) ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m A (pre ++ CB 8 b0 :: CB 8 b1 :: CB 8 b2 :: CB 8 b3 :: CB 8 b4 :: CB 8 b5 :: CB 8 b6 :: CB 8 b7 :: CB 8 b8 :: CB 8 b9 :: CB 8 b10 :: CB 8 b11 :: CB 8 b12 :: CB 8 b13 :: CB 8 b14 :: post).
Proof.
  intros m A pre post r H. apply (rw_cells_split_CB psegs m A pre 120 r post [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H. do 15 eexists. exact H.
Qed.



Definition frA (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 : cell) (c1 c2 c3 u c4 : list byte) : list cell :=
  [p0; p1; p2; p3; p4; p5; p6; p7; p8; p9; p10; p11; p12; p13; CB 64 c1; p14; p15; p16; p17; p18; p19; p20; CB 8 c2; p21; p22; p23; p24; p25; p26; p27; p28; p29; p30; p31; p32; p33; p34; p35; CB 8 c3; p36; p37; p38; p39; p40; p41; p42; p43; p44; p45; p46; p47; p48; p49; CB 16 u; p50; CB 32 c4].



Lemma frame_s1AU : forall m SPE j0 w j1, 1024 <= SPE <= 2^47 -> SPE mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (SPE + -656) [CB 16 j0; C8 w; CB 528 j1] ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 c1 c2 c3 u c4 jx X,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m (tr_s1 SPE) (frA (CB 8 b0) (CB 8 b1) (CB 8 b2) (CB 8 b3) (CB 8 b4) (CB 8 b5) (CB 8 b6) (CB 8 b7) (CB 8 b8) (CB 8 b9) (CB 8 b10) (CB 8 b11) (CB 8 b12) (CB 8 b13) (CB 8 b14) (CB 8 b15) (CB 8 b16) (CB 8 b17) (CB 8 b18) (CB 8 b19) (CB 8 b20) (CB 8 b21) (CB 8 b22) (CB 8 b23) (CB 8 b24) (CB 8 b25) (CB 8 b26) (CB 8 b27) (CB 8 b28) (CB 8 b29) (CB 8 b30) (CB 8 b31) (CB 8 b32) (CB 8 b33) (CB 8 b34) (CB 8 b35) (CB 8 b36) (CB 8 b37) (CB 8 b38) (CB 8 b39) (CB 8 b40) (CB 8 b41) (CB 8 b42) (CB 8 b43) (CB 8 b44) (CB 8 b45) (CB 8 b46) (CB 8 b47) (CB 8 b48) (CB 8 b49) (CB 8 b50) c1 c2 c3 u c4)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m X [CB 16 jx]
    /\ ((X = SPE + -656 /\ tr_s1 SPE = SPE + -640) \/ (X = tr_s1 SPE + 536 /\ tr_s1 SPE = SPE + -656)).
Proof.
  intros m SPE j0 w j1 HS H16 H.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Tac.rw_cells_merge psegs m (SPE + -656) [] [CB 16 j0; C8 w; CB 528 j1] [] ltac:(rewrite app_nil_r; exact H)) as H1.
  cbn [app cells_size csize Nat.add] in H1. clear H.
  pose proof (tr_s1_cases SPE ltac:(lia) H16) as [TS _].
  destruct TS as [TS|TS].
  -  
    destruct (cut552a _ _ _ H1) as (jx & y & H2). clear H1.
    destruct (rw_cells_app_inv _ (SPE + -656) [CB 16 jx] [CB 536 y] H2) as [L R]. clear H2.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R.
    replace (SPE + -656 + 16) with (tr_s1 SPE) in R by lia.
    destruct (cut536 _ (tr_s1 SPE) _ R) as (r1 & c1 & r2 & c2 & r3 & c3 & r4 & u & b50 & c4 & R0). clear R.
    destruct (words14 _ (tr_s1 SPE) [] _ r1 R0) as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & R1). clear R0.
    destruct (words7 _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1] _ r2 R1) as (b14 & b15 & b16 & b17 & b18 & b19 & b20 & R2). clear R1.
    destruct (words15 _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 c2] _ r3 R2) as (b21 & b22 & b23 & b24 & b25 & b26 & b27 & b28 & b29 & b30 & b31 & b32 & b33 & b34 & b35 & R3). clear R2.
    destruct (words14 _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 c2; CB 8 b21; CB 8 b22; CB 8 b23; CB 8 b24; CB 8 b25; CB 8 b26; CB 8 b27; CB 8 b28; CB 8 b29; CB 8 b30; CB 8 b31; CB 8 b32; CB 8 b33; CB 8 b34; CB 8 b35; CB 8 c3] _ r4 R3) as (b36 & b37 & b38 & b39 & b40 & b41 & b42 & b43 & b44 & b45 & b46 & b47 & b48 & b49 & R4). clear R3.
    exists b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, c1, c2, c3, u, c4, jx, (SPE + -656). split; [unfold frA; exact R4|]. split; [exact L|]. left. split; [reflexivity| lia].
  -  
    destruct (cut552b _ _ _ H1) as (y & jx & H2). clear H1.
    destruct (rw_cells_app_inv _ (SPE + -656) [CB 536 y] [CB 16 jx] H2) as [L R]. clear H2.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R.
    replace (SPE + -656) with (tr_s1 SPE) in L by lia.
    destruct (cut536 _ (tr_s1 SPE) _ L) as (r1 & c1 & r2 & c2 & r3 & c3 & r4 & u & b50 & c4 & L0). clear L.
    destruct (words14 _ (tr_s1 SPE) [] _ r1 L0) as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & L1). clear L0.
    destruct (words7 _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1] _ r2 L1) as (b14 & b15 & b16 & b17 & b18 & b19 & b20 & L2). clear L1.
    destruct (words15 _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 c2] _ r3 L2) as (b21 & b22 & b23 & b24 & b25 & b26 & b27 & b28 & b29 & b30 & b31 & b32 & b33 & b34 & b35 & L3). clear L2.
    destruct (words14 _ (tr_s1 SPE) [CB 8 b0; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7; CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13; CB 64 c1; CB 8 b14; CB 8 b15; CB 8 b16; CB 8 b17; CB 8 b18; CB 8 b19; CB 8 b20; CB 8 c2; CB 8 b21; CB 8 b22; CB 8 b23; CB 8 b24; CB 8 b25; CB 8 b26; CB 8 b27; CB 8 b28; CB 8 b29; CB 8 b30; CB 8 b31; CB 8 b32; CB 8 b33; CB 8 b34; CB 8 b35; CB 8 c3] _ r4 L3) as (b36 & b37 & b38 & b39 & b40 & b41 & b42 & b43 & b44 & b45 & b46 & b47 & b48 & b49 & L4). clear L3.
    exists b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, c1, c2, c3, u, c4, jx, (tr_s1 SPE + 536). split; [unfold frA; exact L4|].
    split; [replace (tr_s1 SPE + 536) with (SPE + -656 + 536) by lia; exact R|]. right. split; lia.
Qed.

Section TrT0.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Definition A_TR_SM5RA : Z := (AddrAU.f_target_run + 0x80).

 
Lemma A_tr_T0 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (SPE lo cfgA Lc payA PL : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrAU.img_hi <= lo -> lo + 656 <= SPE -> SPE <= 2^47 -> SPE mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegs m lo SPE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegs m ->
  ShadowA.shbase_ok psegs m -> StackA.uar_on psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT [C8 (Z_to_bv 64 StackA.A_UAR)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (SPE + -656) 656 ->
  (forall (m' : word -> option byte) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b30 b31 b33 b34 b35 b36 b37 b38 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 c1 c2 c3 u c4 jx : list byte) (X : Z),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' (tr_s1 SPE) (frA (CB 8 b0) (CB 8 b1) (CB 8 b2) (CB 8 b3) (CB 8 b4) (CB 8 b5) (CB 8 b6) (CB 8 b7) (CB 8 b8) (CB 8 b9) (CB 8 b10) (CB 8 b11) (CB 8 b12) (CB 8 b13) (CB 8 b14) (CB 8 b15) (CB 8 b16) (CB 8 b17) (CB 8 b18) (CB 8 b19) (CB 8 b20) (CB 8 b21) (CB 8 b22) (CB 8 b23) (CB 8 b24) (CB 8 b25) (CB 8 b26) (CB 8 b27) (C8 (Z_to_bv 64 payA)) (C8 (Z_to_bv 64 PL)) (CB 8 b30) (CB 8 b31) (C8 (Z_to_bv 64 Lc)) (CB 8 b33) (CB 8 b34) (CB 8 b35) (CB 8 b36) (CB 8 b37) (CB 8 b38) (C8 (Z_to_bv 64 ShadowA.SHB)) (CB 8 b40) (CB 8 b41) (CB 8 b42) (CB 8 b43) (CB 8 b44) (CB 8 b45) (CB 8 b46) (CB 8 b47) (CB 8 b48) (CB 8 b49) (CB 8 b50) c1 c2 c3 u c4) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' X [CB 16 jx] ->
     ((X = SPE + -656 /\ tr_s1 SPE = SPE + -640) \/ (X = tr_s1 SPE + 536 /\ tr_s1 SPE = SPE + -656)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegs m' (SPE + -104) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpInv.sv_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpInv.SVR s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegs m' lo (SPE + -656) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SPE + -656, SPE)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegs m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_TR_SM5RA) (Z_to_bv 64 (tr_s1 SPE)) gp (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 SPE)
                (Z_to_bv 64 (tr_s1 SPE)) (Z_to_bv 64 1568) (Z_to_bv 64 ShadowA.SHB) (Z_to_bv 64 1) (Z_to_bv 64 PL) a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 (Z_to_bv 64 cfgA) s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrAU.f___asan_stack_malloc_5) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 SPE) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 Lc)
             (Z_to_bv 64 payA) (Z_to_bv 64 PL) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ptarget_run_entry) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegs)).
Proof.
  intros until t6. intros LO SPEh SPE47 SPE16 ST MI (SG1 & SG2) UAR UG RI RS K.
  unfold ptarget_run_entry. unfold StackA.uar_on in UAR.
   
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT, ShadowA.A_SHGOT, ShadowA.A_SHVAR, StackA.A_UAR in *.
  pose proof (tr_s1_cases SPE ltac:(lia) SPE16) as [TS TM].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [(SPE + -656, SPE)] m) as MU. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegs m) as WM.
   
  destruct (carve656 m lo SPE ST SPEh) as [ST' (j0 & w & j1 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & FR)].
  clear ST. rename ST' into ST.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  clear w v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13.
   
  zstep. zstep.
  rewrite (land_m32_s1 SPE) by lia.
   
  zstep.
   
  destruct (rw_cells_app_inv _ (SPE + -656) [CB 16 j0; C8 (Z_to_bv 64 0); CB 528 j1] _ FR) as [FR1 SV]. clear FR.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SV.
  replace (SPE + -656 + 552) with (SPE + -104) in SV by lia.
  destruct (frame_s1AU _ SPE j0 (Z_to_bv 64 0) j1 ltac:(lia) SPE16 FR1) as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b18 & b19 & b20 & b21 & b22 & b23 & b24 & b25 & b26 & b27 & b28 & b29 & b30 & b31 & b32 & b33 & b34 & b35 & b36 & b37 & b38 & b39 & b40 & b41 & b42 & b43 & b44 & b45 & b46 & b47 & b48 & b49 & b50 & c1 & c2 & c3 & u & c4 & jx & X & FRM & LFT & XC).
  clear FR1. unfold frA in FRM.
   
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
   
  zstep. zstep.
   
  zstep. zstep. zstep.
   
  lazymatch goal with |- context [if bv_eqb ?a ?b then ?x else ?y] =>
    replace (if bv_eqb a b then x else y) with y by reflexivity end.
   
  zstep. zstep.
  unfold A_TR_SM5RA.
  eapply K; [exact FRM| exact LFT| exact XC| exact SV| exact ST| exact MU| exact WM| exact MI].
Qed.
End TrT0.
