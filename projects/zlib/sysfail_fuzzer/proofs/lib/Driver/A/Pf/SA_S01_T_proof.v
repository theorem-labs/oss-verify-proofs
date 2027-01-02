(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SA_S01_T_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_printf_core_common.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RDriver_ifaceSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_tr_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S01_T.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import Odr4KeepSA ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S01_TK.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Local Ltac trS H MU WM :=
  let H' := fresh in
  pose proof (rw_cells_transport psegsAS _ _ _ _ _ H MU WM
                ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      repeat split; try exact I; lia)) as H';
  clear H; rename H' into H.

 
Definition t01_wrSA (SPE : Z) : list (Z * Z) :=
  [(SPE - SA_TR_FRAME, SPE - SA_TR_FRAME + 8); (SPE - SA_TR_SAVES, SPE);
   (sa_tr_s1 SPE + 208, sa_tr_s1 SPE + 224)].

Section TrT01.
Context {rc : runConstT}.

 
Lemma SA_tr_T01 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SPE : Z)
    (w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1 j208 j216 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SA_TR_FRAME <= SPE -> SPE mod 16 = 0 -> AddrAS.img_hi <= sa_tr_s1 SPE -> SPE <= 2^47 ->
  ExecF.rng RNG (SPE - SA_TR_FRAME) SA_TR_FRAME -> ExecF.rng RNG (sa_tr_s1 SPE) 224 ->
  rw_cells psegsAS m (SPE - SA_TR_FRAME) [C8 w0] ->
  rw_cells psegsAS m (SPE - SA_TR_SAVES) (sa_saves_cells j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1) ->
  rw_cells psegsAS m (sa_tr_s1 SPE + 208) [C8 j208; C8 j216] ->
  rw_cells psegsAS m SA_TR_UAR_GOT [C8 (Z_to_bv 64 A_UAR)] -> rw_cells psegsAS m A_UAR [C4 (Z_to_bv 64 1)] ->
  rw_cells psegsAS m SA_TR_SHB_GOT [C8 (Z_to_bv 64 A_SHVAR)] -> rw_cells psegsAS m A_SHVAR [C8 (Z_to_bv 64 SHB)] ->
  mem_inv psegsAS m ->
  ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAS m' (SPE - SA_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAS m' (SPE - SA_TR_SAVES) (sa_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     rw_cells psegsAS m' (sa_tr_s1 SPE + 208) [C8 x12; C8 x13] ->
     munch (t01_wrSA SPE) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     ExecF.evtF psegsAS RNG Q
       (MS (mkR (Z_to_bv 64 SA_T_SM_RA) (Z_to_bv 64 (sa_tr_s1 SPE)) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE)
                (Z_to_bv 64 (sa_tr_s1 SPE)) (Z_to_bv 64 SA_TR_FKN) (Z_to_bv 64 A_SHVAR) (Z_to_bv 64 1)
                x13 x14 x15 x16 x17 (Z_to_bv 64 SHB) x19 x20 x11 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SA_SM5) fc None m' (seg_rom psegsAS))) ->
  ExecF.evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_T_ENTRY) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros S00 M16 S0 S1B RFR RS C0 SAV SL1 G1 FL G2 SB MI RIMG K.
  assert (B : SPE - 528 <= sa_tr_s1 SPE <= SPE - 512).
  { destruct (sa_tr_s1_cases SPE ltac:(unfold SA_TR_FRAME in S00; lia) M16) as ([E|E] & _); lia. }
  eapply (SA_tr_T0f RNG Q SPE w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1);
    [exact S00| unfold SA_TR_FRAME; lia| exact S1B| exact RFR| exact C0| exact SAV| exact MI| ].
  clear C0 SAV MI. intros m1 C0 SAV MU1 WM1 MI.
  unfold t0f_wrSA, t01_wrSA, SA_TR_FRAME, SA_TR_SAVES, sa_saves_cells, SA_TR_UAR_GOT, SA_TR_SHB_GOT, A_UAR,
    A_SHVAR in *.
   
  trS SL1 MU1 WM1. trS G1 MU1 WM1. trS FL MU1 WM1. trS G2 MU1 WM1. trS SB MU1 WM1.
  eapply (SA_tr_T1 RNG Q (sa_tr_s1 SPE) j208 j216);
    [exact S0| lia| exact RS| exact SL1| exact G1| exact FL| exact G2| exact SB| exact MI| exact RIMG| ].
  clear SL1 MI. intros m2 SL1 MU2 WM2 MI.
  unfold t1_wrSA in MU2.
   
  trS C0 MU2 WM2. trS SAV MU2 WM2.
  assert (SUB1 : sub_fp [(SPE - 512, SPE - 512 + 8); (SPE - 104, SPE)]
                   [(SPE - 512, SPE - 512 + 8); (SPE - 104, SPE); (sa_tr_s1 SPE + 208, sa_tr_s1 SPE + 224)])
    by (intros ?x (H1 & H2 & _); split; [exact H1| split; [exact H2| exact I]]).
  assert (SUB2 : sub_fp [(sa_tr_s1 SPE + 208, sa_tr_s1 SPE + 224)]
                   [(SPE - 512, SPE - 512 + 8); (SPE - 104, SPE); (sa_tr_s1 SPE + 208, sa_tr_s1 SPE + 224)])
    by (intros ?x (_ & _ & H3 & _); split; [exact H3| exact I]).
  pose proof (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUB1 MU1) (munch_weaken _ _ _ _ SUB2 MU2)) as MU.
  pose proof (wmono_trans psegsAS _ _ _ WM1 WM2) as WM.
  eapply K; [exact C0| exact SAV| exact SL1| exact MU| exact WM| exact MI].
Qed.
End TrT01.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.

 
Lemma le8_of_bytesSA : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_nonneg bs) as N.
  assert (R : bytes_le_to_Z bs < 2^64).
  { rewrite bytes_le_to_Z_le_val. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, HL in R. cbn in R. lia. }
  rewrite unsigned_lit by lia. rewrite <- HL. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.Z_to_le_bytes_to_Z.
Qed.

 
Lemma cb8_c8_inSA : forall m A pre post bs, rw_cells psegsAS m A (pre ++ CB 8 bs :: post) ->
  rw_cells psegsAS m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytesSA by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Fixpoint w8sSA (k : nat) (bs : list byte) : list cell :=
  match k with O => [] | S k' => C8 (le_bytes_to_word (firstn 8 bs)) :: w8sSA k' (skipn 8 bs) end.

Lemma w8sSA_size : forall k bs, cells_size (w8sSA k bs) = (8 * k)%nat.
Proof. induction k as [|k IH]; intros bs; cbn [w8sSA cells_size csize]; [reflexivity| rewrite IH; lia]. Qed.

Lemma rw_cells_cb_w8sSA : forall k m A bs, rw_cells psegsAS m A [CB (8 * k) bs] -> rw_cells psegsAS m A (w8sSA k bs).
Proof.
  induction k as [|k IH]; intros m A bs H.
  - assert (L : length bs = 0%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
    destruct bs; [|cbn in L; lia].
    eapply rw_cells_recast; [exact H| exact I| reflexivity| reflexivity].
  - assert (L : length bs = (8 * S k)%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
    assert (R : rw_cells psegsAS m A ([] ++ CB 8 (firstn 8 bs) :: [CB (8 * k) (skipn 8 bs)])).
    { eapply rw_cells_recast; [exact H| | |].
      - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. rewrite (firstn_skipn 8 bs). reflexivity.
      - cbn [app cells_size csize]. lia. }
    apply cb8_c8_inSA in R. cbn [app] in R.
    apply (proj1 (ABytes.rw_cells_app psegsAS m A [C8 _] [CB (8 * k) (skipn 8 bs)])) in R. destruct R as [R1 R2].
    cbn [cells_size csize] in R2.
    apply IH in R2.
    cbn [w8sSA].
    change (C8 (le_bytes_to_word (firstn 8 bs)) :: w8sSA k (skipn 8 bs))
      with ([C8 (le_bytes_to_word (firstn 8 bs))] ++ w8sSA k (skipn 8 bs)).
    apply (proj2 (ABytes.rw_cells_app psegsAS m A _ _)). split; [exact R1| exact R2].
Qed.

 
Lemma sa_frame_w8sSA : forall m lo SPE, stk psegsAS m lo SPE -> lo <= sa_tr_s1 SPE -> 512 <= SPE -> SPE mod 16 = 0 ->
  stk psegsAS m lo (sa_tr_s1 SPE)
  /\ exists bs, rw_cells psegsAS m (sa_tr_s1 SPE) (w8sSA (Z.to_nat ((SPE - sa_tr_s1 SPE) / 8)) bs).
Proof.
  intros m lo SPE ST LO S5 M16.
  destruct (sa_tr_s1_cases SPE S5 M16) as (C & _).
  assert (N : Z.of_nat (8 * Z.to_nat ((SPE - sa_tr_s1 SPE) / 8)) = SPE - sa_tr_s1 SPE)
    by (destruct C as [E|E]; rewrite E;
        [replace (SPE - (SPE - 512)) with 512 by lia| replace (SPE - (SPE - 528)) with 528 by lia]; reflexivity).
  destruct (stk_carve psegsAS m lo SPE (8 * Z.to_nat ((SPE - sa_tr_s1 SPE) / 8)) ST ltac:(rewrite N; lia)) as (ST' & junk & CB).
  rewrite N in ST', CB. replace (SPE - (SPE - sa_tr_s1 SPE)) with (sa_tr_s1 SPE) in ST', CB by lia.
  split; [exact ST'|]. exists junk. apply rw_cells_cb_w8sSA. exact CB.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.

 
Lemma stk_w8sSA : forall m lo k, stk psegsAS m lo (lo + 8 * Z.of_nat k) ->
  exists bs, rw_cells psegsAS m lo (w8sSA k bs).
Proof.
  intros m lo k ST.
  destruct (stk_carve psegsAS m lo (lo + 8 * Z.of_nat k) (8 * k) ST ltac:(lia)) as (_ & junk & CB).
  replace (lo + 8 * Z.of_nat k - Z.of_nat (8 * k)) with lo in CB by lia.
  exists junk. apply rw_cells_cb_w8sSA. exact CB.
Qed.

 
Fixpoint ivs_ofSA (W : list (Z * Z)) : list ivl :=
  match W with [] => [] | (a, n) :: W' => (a, a + n) :: ivs_ofSA W' end.

Lemma outside_ivs_ofSA : forall W x, outside (ivs_ofSA W) x -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges W x.
Proof.
  induction W as [|[a n] W IH]; cbn; intros x H.
  - tauto.
  - destruct H as [H1 H2]. intros [H3|H3]; [lia| exact (IH x H2 H3)].
Qed.

Lemma agree_out_munchSA : forall W m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out W m m' -> munch (ivs_ofSA W) m m'.
Proof. intros W m m' H x Hx. apply H. apply outside_ivs_ofSA. exact Hx. Qed.

 
Lemma rw_cells_agreeSA : forall (W : list (Z * Z)) (m m' : word -> option byte) (A : Z) (cs : list cell),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out W m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges W A (Z.of_nat (cells_size cs)) ->
  rw_cells psegsAS m A cs -> rw_cells psegsAS m' A cs.
Proof.
  intros W m m' A cs HA D ((Hwf & B0 & B1 & B) & W0 & W1 & Wv).
  assert (Lb : length (cells_bytes cs) = cells_size cs) by (apply cells_bytes_length; exact Hwf).
  split; [split; [exact Hwf|] |].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd, Mem.wa.
    change (Z_to_bv 64 (A + Z.of_nat i)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (A + Z.of_nat i)).
    rewrite (HA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (A + Z.of_nat i))); [reflexivity|].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by lia. apply D. lia.
  - split; [exact W0|]. split; [exact W1|]. intros i Hi. specialize (Wv i Hi).
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))).
    { unfold Mem.wa. change (Z_to_bv 64 (A + i)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (A + i)).
      apply HA. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by lia. apply D. lia. }
    unfold wview in *. rewrite E. exact Wv.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Gap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtMemsetArtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_aefF A_aefXF SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA GlobShzA.

 
Lemma wmono_growSA : forall (m m' : word -> option byte), (forall x, m x <> None -> m' x <> None) -> wmono psegsAS m m'.
Proof.
  intros m m' G x H. unfold wview in *. destruct (m' x) eqn:E2; [congruence|].
  destruct (m x) eqn:E1; [exfalso; apply (G x); [congruence| exact E2]| exact H].
Qed.

 
Lemma shz0_shw_cellsSA : forall m P len, shz0 psegsAS m P len -> shw psegsAS m P len ->
  rw_cells psegsAS m (shadow_of P) [CB (nshz P len) (repeat (Z_to_bv 8 0) (nshz P len))].
Proof.
  intros m P len Z W. unfold shz0, u8ro in Z. unfold shw in W.
  split; [split|].
  - cbn. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Z.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

 
Local Ltac dj_smA :=
  intros ?x ?Hx;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out, stk_out, shadow_of, nshz, SHB,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *;
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges app]; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
  intros ?HF; repeat (destruct HF as [HF|HF]); try contradiction; rewrite ?Z2Nat.id in HF by (Z.div_mod_to_equations; lia);
  Z.div_mod_to_equations; lia.

 
Lemma filled_mappedSA : forall m lo hi bb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m lo hi bb ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m lo (hi - lo).
Proof. intros m lo hi bb F x Hx. rewrite (F x ltac:(lia)). discriminate. Qed.

Lemma mapped_munchSA : forall W m m' a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m a n -> munch W m m' ->
  disjoint_from W a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' a n.
Proof.
  intros W m m' a n H MU D x Hx. rewrite (MU x); [apply H; exact Hx|].
  eapply disjoint_outside; [exact D| exact Hx].
Qed.

 
Lemma bytes_at_eqonSA : forall (m m' : word -> option byte) A bs,
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  bytes_at psegsAS m A bs -> bytes_at psegsAS m' A bs.
Proof.
  intros m m' A bs E (B0 & B1 & B). split; [exact B0|]. split; [exact B1|].
  intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd. rewrite (E (A + Z.of_nat i)) by lia. reflexivity.
Qed.

 
Lemma ro_cells_two_ofSA : forall m A bs k, bytes_at psegsAS m A bs -> (k + 1 < length bs)%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m (A + Z.of_nat k)
    [C1 (nth k bs (Z_to_bv 8 0)); C1 (nth (S k) bs (Z_to_bv 8 0))].
Proof.
  intros m A bs k (B0 & B1 & B) Hk. split; [cbn; repeat split; exact I|].
  cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|i]]; [| |lia].
  - replace (A + Z.of_nat k + Z.of_nat 0) with (A + Z.of_nat k) by lia.
    rewrite (B k) by lia. transitivity (Some (nth k bs (Z_to_bv 8 0))); [apply nth_error_nth'; lia| reflexivity].
  - replace (A + Z.of_nat k + Z.of_nat 1) with (A + Z.of_nat (S k)) by lia.
    rewrite (B (S k)) by lia. transitivity (Some (nth (S k) bs (Z_to_bv 8 0))); [apply nth_error_nth'; lia| reflexivity].
Qed.

 
Lemma bytes_at_munchSA : forall W (m m' : word -> option byte) A bs, munch W m m' ->
  disjoint_from W A (Z.of_nat (length bs)) -> bytes_at psegsAS m A bs -> bytes_at psegsAS m' A bs.
Proof.
  intros W m m' A bs MU D BA. pose proof BA as (B0 & B1 & _).
  eapply bytes_at_eqonSA; [| exact BA]. intros a Ha. unfold Mem.wa.
  change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
  apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by lia.
  eapply disjoint_outside; [exact D| lia].
Qed.

 
Lemma bytes_at_fkkeepSA : forall LB (m m' : word -> option byte) b A bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fk_keep LB m m' -> In b LB ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= A ->
  A + Z.of_nat (length bs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b ->
  bytes_at psegsAS m A bs -> bytes_at psegsAS m' A bs.
Proof.
  intros LB m m' b A bs FK Hb L1 L2 BA. pose proof BA as (B0 & B1 & _).
  eapply bytes_at_eqonSA; [| exact BA]. intros a Ha. unfold Mem.wa.
  apply FK; [lia|]. left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_block.
  exists b. split; [exact Hb| lia].
Qed.

 
Lemma ro_cells_oneSA : forall (m : word -> option byte) a b, 0 <= a -> a + 1 <= 2 ^ 64 -> m (Mem.wa a) = Some b ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m a [C1 b].
Proof.
  intros m a b H0 H1 E. split; [cbn; repeat split; exact I|].
  cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi. destruct i as [|i]; [|lia].
  replace (a + Z.of_nat 0) with a by lia. unfold Mem.mrd. rewrite E. reflexivity.
Qed.

 
Lemma shadow_of_blkSA : forall A k, 0 <= A -> A mod 8 = 0 -> 0 <= k < 8 ->
  shadow_of (A + k) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A.
Proof.
  intros A k H0 H8 Hk. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Lemma dj_sm_aboveSA : forall L SP a n,
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= SP ->
  2 ^ 46 <= SP -> SP <= a -> 0 <= n -> a + n <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) a n.
Proof. intros L SP a n F0 F1 S1 S2 N0 N1. dj_smA. Qed.

 
Lemma shadow_belowSA : forall x X, 0 <= x <= 2 ^ 47 -> 2 ^ 44 + 2147450880 + 256 <= X -> shadow_of x + 256 <= X.
Proof.
  intros x X H1 H2. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

 
Definition hidSA (P : Prop) : Prop := P.
Ltac hideSA H := let T := type of H in change (hidSA T) in H.

 
Lemma rw_cells_eqonSA : forall (m m' : word -> option byte) (A : Z) (cs : list cell),
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegsAS m A cs -> rw_cells psegsAS m' A cs.
Proof.
  intros m m' A cs E ((Hwf & B0 & B1 & B) & W0 & W1 & Wv).
  assert (Lb : length (cells_bytes cs) = cells_size cs) by (apply cells_bytes_length; exact Hwf).
  split; [split; [exact Hwf|] |].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd.
    rewrite (E (A + Z.of_nat i)) by lia. reflexivity.
  - split; [exact W0|]. split; [exact W1|]. intros i Hi. specialize (Wv i Hi).
    unfold wview in *. rewrite (E (A + i)) by lia. exact Wv.
Qed.

 
Lemma dj_sm_belowSA : forall L SP a n,
  0 <= a -> 0 <= n -> a + n <= 2147450880 -> a + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= SP ->
  2 ^ 46 <= SP -> SP <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) a n.
Proof. intros L SP a n A0 N0 H1 H2 F0 F1 S1 S2. dj_smA. Qed.

 
Lemma dj_sm_shbelowSA : forall L SP a n,
  SP mod 16 = 0 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= SP - 4112 ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
     <= 2147446784
   \/ 0x10007fff8000 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) ->
  2 ^ 46 <= SP -> SP <= 2 ^ 47 -> 0 <= n ->
  shadow_of (SP - 4112) <= a -> a + n <= shadow_of (SP - 4112) + 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) a n.
Proof.
  intros L SP a n S16 F0 F1 F2 S1 S2 N0 H1 H2 x Hx.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out,
    shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges app].
  rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  intros HF. repeat (destruct HF as [HF|HF]); try contradiction;
    rewrite ?Z2Nat.id in HF by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

 
Lemma rw_cells_joinSA : forall (m : word -> option byte) A B c1 c2, B = A + Z.of_nat (cells_size c1) ->
  rw_cells psegsAS m A c1 -> rw_cells psegsAS m B c2 -> rw_cells psegsAS m A (c1 ++ c2).
Proof.
  intros m A B c1 c2 E H1 H2. subst B.
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m A c1 c2)). split; assumption.
Qed.

 
Ltac slot1SA E H := eapply rw_cells_eqonSA; [| exact H]; intros ?a ?Ha;
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha;
  apply E; [lia| unfold t5_wrSA; cbn [outside]; repeat split; try exact I; lia].

 
Ltac slot5SA E H := eapply rw_cells_eqonSA; [| exact H]; intros ?a ?Ha;
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; apply E; lia.

 
Ltac joinSA H1 H2 := eapply rw_cells_joinSA; [| exact H1| exact H2];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

 
Lemma bytes_at_subSA : forall (m : word -> option byte) A bs k n, bytes_at psegsAS m A bs -> (k + n <= length bs)%nat ->
  bytes_at psegsAS m (A + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros m A bs k n (B0 & B1 & B) L.
  assert (LN : length (firstn n (skipn k bs)) = n) by (rewrite length_firstn, length_skipn; lia).
  split; [lia|]. split; [rewrite LN; lia|].
  intros i Hi. rewrite LN in Hi.
  replace (A + Z.of_nat k + Z.of_nat i) with (A + Z.of_nat (k + i)) by lia.
  rewrite (B (k + i)%nat) by lia.
  rewrite <- (firstn_skipn k bs) at 1. rewrite nth_error_app2 by (rewrite length_firstn; lia).
  rewrite length_firstn. replace (k + i - Nat.min k (length bs))%nat with i by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) at 1. rewrite nth_error_app1 by (rewrite LN; lia). reflexivity.
Qed.

 
Lemma nshz_alignedSA : forall P len, P mod 8 = 0 -> len mod 8 = 0 -> 0 <= len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len H1 H2 H3. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. f_equal.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma shz_of_blockSA : forall (m : word -> option byte) A n P len, A mod 8 = 0 -> n mod 8 = 0 -> 0 <= A -> A <= P -> 1 <= len ->
  P + len <= A + n -> A + n <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_shadow m A n -> shz psegsAS m P len.
Proof.
  intros m A n P len A8 N8 A0 AP L1 PL AN S. exists 0. split; [left; reflexivity|]. unfold shz_bytes, u8ro.
  assert (NP : (1 <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - L1 A0 AP. Z.div_mod_to_equations. lia. }
  replace (repeat (Z_to_bv 8 0) (Nat.pred (nshz P len)) ++ [Z_to_bv 8 0]) with (repeat (Z_to_bv 8 0) (nshz P len)).
  2:{ change [Z_to_bv 8 0] with (repeat (Z_to_bv 8 0) 1). rewrite <- repeat_app. f_equal. lia. }
  assert (NB : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z2Nat.id; [reflexivity|].
    clear - L1 A0 AP. Z.div_mod_to_equations. lia. }
  assert (SO : shadow_of P = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + (P / 8 - A / 8)).
  { unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia. }
  split; [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - A0 AP; Z.div_mod_to_equations; lia|].
  split; [rewrite repeat_length, NB; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - A0 AP PL AN L1; Z.div_mod_to_equations; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  assert (G0 : 0 <= P / 8 - A / 8 + Z.of_nat i) by (clear - A0 AP; Z.div_mod_to_equations; lia).
  assert (G1 : 8 * (P / 8 - A / 8 + Z.of_nat i) + 8 <= n).
  { assert (Hi' : Z.of_nat i < Z.of_nat (nshz P len)) by lia. rewrite NB in Hi'.
    clear - A8 N8 A0 AP PL L1 Hi'. Z.div_mod_to_equations. lia. }
  specialize (S (P / 8 - A / 8 + Z.of_nat i) G0 ltac:(lia)).
  rewrite SO. rewrite <- Z.add_assoc. unfold Mem.mrd. rewrite S.
  replace (8 * (P / 8 - A / 8 + Z.of_nat i) + 8 <=? n) with true by (symmetry; apply Z.leb_le; exact G1). reflexivity.
Qed.

 
Lemma shz_of_shz0SA : forall (m : word -> option byte) P len len', P mod 8 = 0 -> 0 <= P -> 1 <= len' <= len ->
  shz0 psegsAS m P len -> shz psegsAS m P len'.
Proof.
  intros m P len len' P8 P0 L Z0. exists 0. split; [left; reflexivity|]. unfold shz_bytes, u8ro. unfold shz0, u8ro in Z0.
  assert (NP : (1 <= nshz P len')%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - L P0. Z.div_mod_to_equations. lia. }
  assert (NL : (nshz P len' <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z2Nat.inj_le;
      clear - L P0; Z.div_mod_to_equations; lia. }
  replace (repeat (Z_to_bv 8 0) (Nat.pred (nshz P len')) ++ [Z_to_bv 8 0]) with (repeat (Z_to_bv 8 0) (nshz P len')).
  2:{ change [Z_to_bv 8 0] with (repeat (Z_to_bv 8 0) 1). rewrite <- repeat_app. f_equal. lia. }
  destruct Z0 as (B0 & B1 & B). rewrite repeat_length in B1.
  split; [exact B0|]. split; [rewrite repeat_length; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  rewrite (B i) by (rewrite repeat_length; lia). apply nth_error_repeat. lia.
Qed.

 
Lemma asan_win_prefixSA : forall (m : word -> option byte) P len len', 0 <= len' <= len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P len'.
Proof.
  intros m P len len' L (AR & L40 & RLO & RHI & R1 & R2 & R3 & R4 & W). split; [|split; [lia|]].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng in *. lia.
  - exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [lia| exact W].
Qed.

 
Lemma byte_allSA : forall (P : Z -> bool), forallb P (map Z.of_nat (seq 0 256)) = true -> forall c, 0 <= c < 256 -> P c = true.
Proof.
  intros P H c Hc. rewrite forallb_forall in H. apply H. apply in_map_iff. exists (Z.to_nat c). split; [lia|].
  apply in_seq. lia.
Qed.

 
Lemma cfg_rep_byteSA : forall c, 0 <= c < 256 -> Z.land c 3 + 1 = 1 + c mod 4.
Proof.
  intros c Hc. apply Z.eqb_eq. apply (byte_allSA (fun c => Z.land c 3 + 1 =? 1 + c mod 4)); [vm_compute; reflexivity| exact Hc].
Qed.

Lemma cfg_terse_byteSA : forall c, 0 <= c < 256 -> Z.land (Z.shiftr c 2) 1 = zb (Z.testbit c 2).
Proof.
  intros c Hc. apply Z.eqb_eq.
  apply (byte_allSA (fun c => Z.land (Z.shiftr c 2) 1 =? zb (Z.testbit c 2))); [vm_compute; reflexivity| exact Hc].
Qed.

Lemma cfg_step_byteSA : forall c, 0 <= c < 256 ->
  Z.shiftl 1024 (Z.land (Z.shiftr c 2) 6) = Z.shiftl 1024 (2 * ((c / 8) mod 4)).
Proof.
  intros c Hc. apply Z.eqb_eq.
  apply (byte_allSA (fun c => Z.shiftl 1024 (Z.land (Z.shiftr c 2) 6) =? Z.shiftl 1024 (2 * ((c / 8) mod 4))));
    [vm_compute; reflexivity| exact Hc].
Qed.

Lemma cfg_step_mod_byteSA : forall c, 0 <= c < 256 -> Z.land (Z.shiftr c 2) 6 mod 64 = Z.land (Z.shiftr c 2) 6.
Proof.
  intros c Hc. apply Z.eqb_eq.
  apply (byte_allSA (fun c => Z.land (Z.shiftr c 2) 6 mod 64 =? Z.land (Z.shiftr c 2) 6)); [vm_compute; reflexivity| exact Hc].
Qed.

Lemma cfg_step_set_byteSA : forall c, 0 <= c < 256 ->
  Z.shiftl 1024 (2 * ((c / 8) mod 4)) = 1024 \/ Z.shiftl 1024 (2 * ((c / 8) mod 4)) = 4096
  \/ Z.shiftl 1024 (2 * ((c / 8) mod 4)) = 16384 \/ Z.shiftl 1024 (2 * ((c / 8) mod 4)) = 65536.
Proof.
  intros c Hc.
  pose proof (byte_allSA (fun c => (Z.shiftl 1024 (2 * ((c / 8) mod 4)) =? 1024) || (Z.shiftl 1024 (2 * ((c / 8) mod 4)) =? 4096)
                                   || (Z.shiftl 1024 (2 * ((c / 8) mod 4)) =? 16384) || (Z.shiftl 1024 (2 * ((c / 8) mod 4)) =? 65536))
                ltac:(vm_compute; reflexivity) c Hc) as H.
  cbv beta in H. rewrite !orb_true_iff, !Z.eqb_eq in H. tauto.
Qed.

 
Lemma hdr_cfg_lenSA : forall Lc (content : list Z), 0 <= Lc -> 6 + Lc <= Z.of_nat (length content) ->
  zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) = Lc.
Proof.
  intros Lc content L0 L6. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config, zlength.
  rewrite length_firstn, length_skipn. lia.
Qed.

Lemma hdr_pay_lenSA : forall Lc (content : list Z), 0 <= Lc -> 6 + Lc <= Z.of_nat (length content) ->
  zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content) = Z.of_nat (length content) - 6 - Lc.
Proof.
  intros Lc content L0 L6. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload, zlength.
  rewrite length_skipn. lia.
Qed.

Lemma hdr_c0SA : forall Lc (content : list Z), 0 <= Lc -> 6 + Lc <= Z.of_nat (length content) ->
  nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0 = if Lc =? 0 then 0 else nth 2 content 0.
Proof.
  intros Lc content L0 L6. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config.
  destruct content as [|x0 [|x1 [|x2 rest]]]; cbn [length] in L6; try lia.
  destruct (Z.eqb_spec Lc 0) as [E|E]; [subst; reflexivity|].
  destruct (Z.to_nat Lc) eqn:EN; [lia|]. reflexivity.
Qed.

Lemma hdr_c1SA : forall Lc (content : list Z), 0 <= Lc -> 6 + Lc <= Z.of_nat (length content) ->
  nth 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0 = if Lc <? 2 then 0 else nth 3 content 0.
Proof.
  intros Lc content L0 L6. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config.
  destruct content as [|x0 [|x1 [|x2 [|x3 rest]]]]; cbn [length] in L6; try lia.
  destruct (Z.ltb_spec Lc 2) as [E|E].
  - destruct (Z.to_nat Lc) as [|[|n]] eqn:EN; [reflexivity| reflexivity| lia].
  - destruct (Z.to_nat Lc) as [|[|n]] eqn:EN; [lia| lia| reflexivity].
Qed.

 
Lemma bvu_nthSA : forall (content : list Z) k, Forall (fun c => 0 <= c < 256) content -> (k < length content)%nat ->
  bv_unsigned (nth k (map (Z_to_bv 8) content) (Z_to_bv 8 0)) = nth k content 0.
Proof.
  intros content k FB K. rewrite map_nth.
  assert (R : 0 <= nth k content 0 < 256) by (rewrite Forall_forall in FB; apply FB; apply nth_In; exact K).
  rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|]. unfold bv_modulus. cbn. lia.
Qed.

 
Lemma fk_sh_rngSA : forall (RNG : ExecF.footprint) L lo a n,
  ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L))
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L <= lo ->
  lo + 2048 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ ->
  shadow_of lo <= a -> a + n <= shadow_of (lo + 2048) -> 0 <= n -> ExecF.rng RNG a n.
Proof.
  intros RNG L lo a n R F0 F1 F2 H1 H2 N0. eapply ExecF.rng_sub; [exact R| |];
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ,
      shadow_of, SHB in *;
    rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia.
Qed.

 
Lemma v_shadowSA : forall FB, 0 <= FB -> FB mod 64 = 0 ->
  shadow_of (FB + 32) = shadow_of FB + 4 /\ nshz (FB + 32) 648 = 81%nat /\ shadow_of (FB + 2048) = shadow_of FB + 256.
Proof.
  intros FB F0 F64. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  split; [|split]; [Z.div_mod_to_equations; lia| |Z.div_mod_to_equations; lia].
  replace ((FB + 32 + 648 - 1) / 8 - (FB + 32) / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

 
Lemma sm_free_subSA : forall L LB LB' c, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L LB c ->
  (forall b, In b LB' -> In b LB \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_kind b
                                       <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L LB' c.
Proof.
  intros L LB LB' c (pos & P & N) H. exists pos. split; [exact P|]. intro I.
  destruct (H _ I) as [I2|K]; [exact (N I2)| apply K; reflexivity].
Qed.

Lemma sm_free2_subSA : forall L LB LB' c, sm_free2A L LB c ->
  (forall b, In b LB' -> In b LB \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_kind b
                                       <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) ->
  sm_free2A L LB' c.
Proof.
  intros L LB LB' c (p1 & p2 & P1 & P2 & NE & N1 & N2) H. exists p1, p2.
  split; [exact P1|]. split; [exact P2|]. split; [exact NE|]. split.
  - intro I. destruct (H _ I) as [I2|K]; [exact (N1 I2)| apply K; reflexivity].
  - intro I. destruct (H _ I) as [I2|K]; [exact (N2 I2)| apply K; reflexivity].
Qed.

 
Lemma Forall_skipnSA : forall (P : Z -> Prop) (l : list Z) n, Forall P l -> Forall P (skipn n l).
Proof.
  intros P l n H. rewrite Forall_forall in *. intros x Hx. apply H. rewrite <- (firstn_skipn n l).
  apply in_or_app. right. exact Hx.
Qed.

Lemma Forall_firstnSA : forall (P : Z -> Prop) (l : list Z) n, Forall P l -> Forall P (firstn n l).
Proof.
  intros P l n H. rewrite Forall_forall in *. intros x Hx. apply H. rewrite <- (firstn_skipn n l).
  apply in_or_app. left. exact Hx.
Qed.

 
Lemma outside_appSA : forall (W1 W2 : list ivl) x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof. induction W1 as [|[a b] W1 IH]; intros W2 x; cbn; [tauto| rewrite IH; tauto]. Qed.

 
Lemma stk_eqonSA : forall (m m' : word -> option byte) lo hi,
  (forall a, lo <= a < hi -> m' (Mem.wa a) = m (Mem.wa a)) -> stk psegsAS m lo hi -> stk psegsAS m' lo hi.
Proof.
  intros m m' lo hi E (L0 & L1 & S). split; [exact L0|]. split; [exact L1|]. intros a Ha.
  destruct (S a Ha) as (W & b & R). split.
  - unfold wview in *. unfold Mem.wa in E. rewrite (E a Ha). exact W.
  - exists b. unfold Mem.mrd in *. unfold Mem.wa in E. rewrite (E a Ha). exact R.
Qed.

 
Lemma wr_at_wmonoSA : forall (m m' : word -> option byte) a n, wr_at psegsAS m a n -> wmono psegsAS m m' -> wr_at psegsAS m' a n.
Proof.
  intros m m' a n (A0 & A1 & W) WM. split; [exact A0|]. split; [exact A1|]. intros i Hi. apply WM. exact (W i Hi).
Qed.

 
Lemma shz0_eqonSA : forall (m m' : word -> option byte) P len,
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  shz0 psegsAS m P len -> shz0 psegsAS m' P len.
Proof.
  intros m m' P len E Z0. unfold shz0, u8ro in *. eapply bytes_at_eqonSA; [| exact Z0].
  intros a Ha. rewrite repeat_length in Ha. apply E. exact Ha.
Qed.

Lemma shz_eqonSA : forall (m m' : word -> option byte) P len,
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) + 1 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  shz psegsAS m P len -> shz psegsAS m' P len.
Proof.
  intros m m' P len E (r & R & B). exists r. split; [exact R|]. unfold u8ro in *. eapply bytes_at_eqonSA; [| exact B].
  intros a Ha. apply E. unfold shz_bytes in Ha. rewrite length_app, repeat_length in Ha. cbn [length] in Ha. lia.
Qed.

 
Lemma filled_bytesSA : forall (m : word -> option byte) lo n bb, 0 <= lo -> 0 <= n -> lo + n <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m lo (lo + n) bb -> bytes_at psegsAS m lo (repeat bb (Z.to_nat n)).
Proof.
  intros m lo n bb L0 N0 L1 F. split; [exact L0|]. split; [rewrite repeat_length; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi. unfold Mem.mrd, Mem.wa.
  change (Z_to_bv 64 (lo + Z.of_nat i)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (lo + Z.of_nat i)).
  rewrite (F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (lo + Z.of_nat i))); [reflexivity|].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by lia. lia.
Qed.

 
Lemma dj_sm_shframeSA : forall L SP SPE a n,
  SP mod 16 = 0 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= SP - 4112 ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
     <= 2147446784
   \/ 0x10007fff8000 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) ->
  2 ^ 46 <= SP -> SP < SPE -> SPE <= 2 ^ 47 -> 0 <= n ->
  shadow_of SP <= a -> a + n <= shadow_of (SPE - 1) + 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) a n.
Proof.
  intros L SP SPE a n S16 F0 F1 F2 S1 S2 S3 N0 H1 H2 x Hx.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out,
    shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges app].
  rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  intros HF. repeat (destruct HF as [HF|HF]); try contradiction;
    rewrite ?Z2Nat.id in HF by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

 
Lemma le4_of_bytesSA : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (bytes_le_to_Z_nonneg bs) as N.
  assert (R : bytes_le_to_Z bs < 2^32).
  { rewrite bytes_le_to_Z_le_val. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
    rewrite length_map, HL in R. cbn in R. lia. }
  rewrite unsigned_lit by lia. rewrite <- HL. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.Z_to_le_bytes_to_Z.
Qed.

 
Lemma cb8_c4cb4SA : forall (m : word -> option byte) A bs, rw_cells psegsAS m A [CB 8 bs] ->
  rw_cells psegsAS m A [C4 (le_bytes_to_word (firstn 4 bs)); CB 4 (skipn 4 bs)].
Proof.
  intros m A bs H.
  assert (L : length bs = 8%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | |].
  - cbn. rewrite length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite le4_of_bytesSA by (rewrite length_firstn; lia).
    apply firstn_skipn.
  - cbn [cells_size csize Nat.add]. reflexivity.
Qed.

 
Lemma cb_splitSA : forall (m : word -> option byte) A n1 n2 bs, rw_cells psegsAS m A [CB (n1 + n2) bs] ->
  rw_cells psegsAS m A [CB n1 (firstn n1 bs)] /\ rw_cells psegsAS m (A + Z.of_nat n1) [CB n2 (skipn n1 bs)].
Proof.
  intros m A n1 n2 bs H.
  assert (L : length bs = (n1 + n2)%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsAS m A ([CB n1 (firstn n1 bs)] ++ [CB n2 (skipn n1 bs)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [app cells_size csize]. lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m A _ _)) in R.
  destruct R as [R1 R2]. cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. split; [exact R1| exact R2].
Qed.

 
Lemma sched_ext_shortSA : forall (l : list Z), (length l <= 2)%nat -> sched_ext l = [].
Proof. intros l H. destruct l as [|x [|y [|z t]]]; cbn in *; [reflexivity| reflexivity| reflexivity| lia]. Qed.

 
Definition stat_okbSA (X n : Z) : bool :=
  (0 <=? X) && (X + n <=? AddrAS.img_hi)
  && ((X + n <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT)
      || (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 <=? X))
  && ((X + n <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16)
      || (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <=? X))
  && ((X + n <=? AddrAS.d_dsl_alloc_armed) || (AddrAS.d_dsl_alloc_armed + 1 <=? X))
  && ((X + n <=? AddrAS.d_fa_ready) || (AddrAS.d_fa_ready + 1 <=? X)).

Lemma stat_okbSA_ok : forall X n, stat_okbSA X n = true -> forall a, X <= a < X + n ->
  (0 <= a < AddrAS.img_hi)
  /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096)
  /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24)
  /\ a <> AddrAS.d_dsl_alloc_armed /\ a <> AddrAS.d_fa_ready.
Proof.
  intros X n H a Ha. unfold stat_okbSA in H. rewrite !andb_true_iff, !orb_true_iff, !Z.leb_le in H. lia.
Qed.

 
Ltac stat_xportSA E H := eapply rw_cells_eqonSA; [| exact H]; intros ?a ?Ha;
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha;
  lazymatch type of Ha with
  | ?X <= _ < ?X + ?n =>
      let S := fresh "S" in
      pose proof (stat_okbSA_ok X n ltac:(vm_compute; reflexivity) _ Ha) as S;
      destruct S as (?S1 & ?S2 & ?S3 & ?S4 & ?S5); apply E; assumption
  end.

 
Lemma bytes_at_skipnSA : forall (m : word -> option byte) A bs k, bytes_at psegsAS m A bs -> (k <= length bs)%nat ->
  bytes_at psegsAS m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H L. pose proof (bytes_at_subSA m A bs k (length bs - k) H ltac:(lia)) as S.
  rewrite firstn_all2 in S by (rewrite length_skipn; lia). exact S.
Qed.

 
Fixpoint disj_frombSA (W : list (Z * Z)) (a n : Z) : bool :=
  match W with
  | [] => true
  | (lo, hi) :: W' => ((a + n <=? lo) || (hi <=? a)) && disj_frombSA W' a n
  end.

Lemma disj_frombSA_ok : forall W a n, disj_frombSA W a n = true -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn [disjoint_from disj_frombSA] in *; [exact I|].
  apply andb_true_iff in H as [H1 H2]. split; [| exact (IH a n H2)].
  apply orb_true_iff in H1 as [H1|H1]; apply Z.leb_le in H1; lia.
Qed.

 
Ltac vmleSA := first [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity.

 
Lemma shz_eqon2SA : forall (m m' : word -> option byte) P len, 0 < len ->
  (forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  shz psegsAS m P len -> shz psegsAS m' P len.
Proof.
  intros m m' P len L0 E (r & R & Bs). exists r. split; [exact R|]. unfold u8ro in *.
  assert (NZ : (1 <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
  eapply bytes_at_eqonSA; [| exact Bs]. intros a Ha. apply E.
  unfold shz_bytes in Ha. rewrite length_app, repeat_length in Ha. cbn [length] in Ha. lia.
Qed.

 
Lemma shz_imgSA : forall (m m' : word -> option byte) P len, 0 <= P -> 0 < len -> P + len <= AddrAS.img_hi ->
  AddrAS.img_hi mod 8 = 0 ->
  (forall a, 2147450880 <= a < shadow_of AddrAS.img_hi -> m' (Mem.wa a) = m (Mem.wa a)) ->
  shz psegsAS m P len -> shz psegsAS m' P len.
Proof.
  intros m m' P len P0 L0 PL I8 E S. eapply shz_eqon2SA; [exact L0| | exact S]. intros a Ha. apply E.
  clear - P0 L0 PL I8 Ha. unfold nshz, shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma shz0_imgSA : forall (m m' : word -> option byte) P len, 0 <= P -> 0 < len -> P + len <= AddrAS.img_hi ->
  AddrAS.img_hi mod 8 = 0 ->
  (forall a, 2147450880 <= a < shadow_of AddrAS.img_hi -> m' (Mem.wa a) = m (Mem.wa a)) ->
  shz0 psegsAS m P len -> shz0 psegsAS m' P len.
Proof.
  intros m m' P len P0 L0 PL I8 E S. eapply shz0_eqonSA; [| exact S]. intros a Ha. apply E.
  clear - P0 L0 PL I8 Ha. unfold nshz, shadow_of, SHB in *. rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

 
Lemma glob_tab_xportSA {rc : runConstT} : forall (m m' : word -> option byte), AddrAS.img_hi mod 8 = 0 ->
  (forall a, 2147450880 <= a < shadow_of AddrAS.img_hi -> m' (Mem.wa a) = m (Mem.wa a)) -> wmono psegsAS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA m'.
Proof.
  intros m m' I8 E W (F & W1 & W2 & W3). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz_tabA.
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.asan_globals_rowsA as R.
  assert (IL0 : 0 <= AddrAS.img_lo) by vmleSA.
  split; [| split; [| split]].
  - rewrite Forall_forall in F, R |- *. intros g Hg. destruct (F g Hg) as [X|X]; [left; exact X| right].
    destruct (R g Hg) as (R1 & R2 & R3 & R4). eapply shz_imgSA; [lia| exact R4| exact R2| exact I8| exact E| exact X].
  - unfold shw in *. eapply wr_at_wmonoSA; [exact W1| exact W].
  - unfold shw in *. eapply wr_at_wmonoSA; [exact W2| exact W].
  - unfold shw in *. eapply wr_at_wmonoSA; [exact W3| exact W].
Qed.

 
Lemma dj_sm_imgshSA : forall L SP a n,
  SP mod 16 = 0 -> AddrAS.img_hi < 2147450880 -> AddrAS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= SP - 4112 ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
     <= 2147446784
   \/ 0x10007fff8000 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) ->
  2 ^ 46 <= SP -> SP <= 2 ^ 47 -> 0 <= n ->
  2147450880 <= a -> a + n <= shadow_of AddrAS.img_hi ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) a n.
Proof.
  intros L SP a n S16 IH F0 F1 F2 S1 S2 N0 H1 H2 x Hx.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out,
    shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges app].
  rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  intros HF. repeat (destruct HF as [HF|HF]); try contradiction;
    rewrite ?Z2Nat.id in HF by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

 
Lemma dj_sm_stkshSA : forall L SP a n,
  SP mod 16 = 0 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= SP - 131072 ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
     <= 2147446784
   \/ 0x10007fff8000 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) ->
  2 ^ 46 <= SP -> SP <= 2 ^ 47 -> 0 <= n ->
  shadow_of (SP - 131072) <= a -> a + n <= shadow_of (SP - 4112) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L
     ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK) a n.
Proof.
  intros L SP a n S16 F0 F1 F2 S1 S2 N0 H1 H2 x Hx.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_out,
    shadow_of, nshz, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges app].
  rewrite ?Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  intros HF. repeat (destruct HF as [HF|HF]); try contradiction;
    rewrite ?Z2Nat.id in HF by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

 
Lemma ltakeN_firstnSA {T : Type} : forall (l : list T) (n : N), ltakeN n l = firstn (N.to_nat n) l.
Proof.
  induction l as [|x t IH]; intros n; unfold ltakeN in *; cbn [lsplitN].
  - rewrite firstn_nil. reflexivity.
  - destruct (N.eqb n 0) eqn:E.
    + apply N.eqb_eq in E. subst n. reflexivity.
    + apply N.eqb_neq in E. specialize (IH (N.pred n)).
      destruct (lsplitN (N.pred n) t) as [a b] eqn:ES. cbn [fst] in *.
      assert (K : N.to_nat n = S (N.to_nat (N.pred n))) by lia.
      rewrite K. cbn [firstn]. rewrite IH. reflexivity.
Qed.

 
Lemma sched_ext_hdrSA : forall (Lc : Z) (content : list Z), 3 <= Lc -> 6 + Lc <= Z.of_nat (length content) ->
  sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)
  = firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (skipn 4 content).
Proof.
  intros Lc content L3 LL. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config.
  destruct content as [|c0 [|c1 [|c2 [|c3 r]]]]; cbn [length] in LL; try lia.
  cbn [skipn]. replace (Z.to_nat Lc) with (S (S (Z.to_nat (Lc - 2)))) by lia. cbn [firstn sched_ext].
  rewrite ltakeN_firstnSA, firstn_firstn. change (N.to_nat 4096) with 4096%nat. f_equal. lia.
Qed.

 
Lemma asan_win_blkSA {rc : runConstT} : forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface)
    L RNG st LB m p A k P len,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A k) LB ->
  A <= P -> P + len <= A + k -> 0 <= len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P len.
Proof.
  intros AI L RNG st LB m p A k P len HA IN H1 H2 H3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
    as ((N1 & N2) & (BK & BN0 & BT & BM) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
  pose proof ATOP_range as [AL AH]. unfold ATOP_MIN, ATOP_MAX in AL, AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AREQMAX in *.
  assert (IH0 : 0 <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO; lia|].
  split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
  replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO)
    by (unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
  replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
  unfold nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

 
Lemma shz_of_shz0uSA : forall (m : word -> option byte) P len len', 0 <= P -> 1 <= len' <= len ->
  shz0 psegsAS m P len -> shz psegsAS m P len'.
Proof.
  intros m P len len' P0 L Z0. exists 0. split; [left; reflexivity|]. unfold shz_bytes, u8ro. unfold shz0, u8ro in Z0.
  assert (NP : (1 <= nshz P len')%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - L P0. Z.div_mod_to_equations. lia. }
  assert (NL : (nshz P len' <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z2Nat.inj_le;
      clear - L P0; Z.div_mod_to_equations; lia. }
  replace (repeat (Z_to_bv 8 0) (Nat.pred (nshz P len')) ++ [Z_to_bv 8 0]) with (repeat (Z_to_bv 8 0) (nshz P len')).
  2:{ change [Z_to_bv 8 0] with (repeat (Z_to_bv 8 0) 1). rewrite <- repeat_app. f_equal. lia. }
  destruct Z0 as (B0 & B1 & B). rewrite repeat_length in B1.
  split; [exact B0|]. split; [rewrite repeat_length; lia|].
  intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
  rewrite (B i) by (rewrite repeat_length; lia). apply nth_error_repeat. lia.
Qed.

   

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section FrTSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Lemma frag_T_keep_proofSA :
    frag_T_keep_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd AI.
  Proof.
    unfold frag_T_keep_stmtSA. intros until bitmap.
    intros HP INB LFB FKB SMF5 SMF4 SMF0 SMF3 ATR HSM ACI NDS RESOK
      BA FBC LC CAP L0 L6 C8M EBM TRC SYZ SBF AUX SAB AB47 ST CE LO SP0 ERR E0OK MI FRM SO RTC SZ0 SW0 GSZ PENV
      RLO RFRM RSLO RIMG RSIMG AFR RA0 RA1 RA2 ACS FTR MTR ZTR MTR0 TP SP16 A0 A1 A2 A3.
    cbv zeta.
     
    set (SPE := bv_unsigned sp) in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold SPE in SPR.
    pose proof ATOP_range as [ATL _]. unfold ATOP_MIN in ATL.
    assert (IMGHI : AddrAS.img_hi < 0x7fff7f800000) by (vm_compute; reflexivity).
    unfold PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in LO.
    assert (H512 : 512 <= SPE) by (first [clear - CE LO SPE SPR cap lo rc sp; lia | lia]).
    destruct (sa_tr_s1_cases SPE H512 SP16) as (SPC & SA32).
    assert (B : SPE - 528 <= sa_tr_s1 SPE <= SPE - 512) by (destruct SPC as [E|E]; rewrite E; (first [clear - SPE cap rc sp; lia | lia])).
    hideSA SPC.
    set (SP := sa_tr_s1 SPE) in *.
    assert (S47 : SPE <= 2^47) by (first [clear - AB AB47 B L0 L6 LC Lc SAB SP SPE cap content rc sp; lia | lia]).
    

    destruct (stk_split psegsAS m lo SP SPE ST ltac:((first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]))) as [STa STb].
    destruct (stk_split psegsAS m SP (SPE - 512) SPE STb ltac:((first [clear - B SP SPE cap rc sp; lia | lia]))) as [STlp STc].
    destruct (stk_split psegsAS m (SPE - 512) (SPE - 504) SPE STc ltac:((first [clear - SP SPE cap rc sp; lia | lia]))) as [STw0 STd].
    destruct (stk_split psegsAS m (SPE - 504) (SP + 208) SPE STd ltac:((first [clear - B SP SPE cap rc sp; lia | lia]))) as [STm1 STe].
    destruct (stk_split psegsAS m (SP + 208) (SP + 224) SPE STe ltac:((first [clear - B SP SPE cap rc sp; lia | lia]))) as [STsl STf].
    destruct (stk_split psegsAS m (SP + 224) (SPE - 104) SPE STf ltac:((first [clear - B SP SPE cap rc sp; lia | lia]))) as [STm2 STsv].
    clear STb STc STd STe STf.
    destruct (stk_w8sSA m (SPE - 512) 1 ltac:(replace (SPE - 512 + 8 * Z.of_nat 1) with (SPE - 504) by (first [clear - SP SPE cap rc sp; lia | lia]); exact STw0))
      as (bw0 & CW0).
    destruct (stk_w8sSA m (SP + 208) 2 ltac:(replace (SP + 208 + 8 * Z.of_nat 2) with (SP + 224) by (first [clear - SP SPE cap rc sp; lia | lia]); exact STsl))
      as (bsl & CSL).
    destruct (stk_w8sSA m (SPE - 104) 13 ltac:(replace (SPE - 104 + 8 * Z.of_nat 13) with SPE by (first [clear - SP SPE cap rc sp; lia | lia]); exact STsv))
      as (bsv & CSV).
    cbn [w8sSA] in CW0, CSL, CSV.
     
    pose proof RTC as (RSHB & RUAR & RUGOT & _).
    destruct RSHB as [RSHG RSHV].
    assert (GOTE : SA_TR_UAR_GOT = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.A_UARGOT /\ SA_TR_SHB_GOT = A_SHGOT)
      by (vm_compute; split; reflexivity).
    destruct GOTE as [GE1 GE2].
     
    rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold SPE.
    eapply (SA_tr_T01 RNG _ SPE);
      [unfold SA_TR_FRAME; (first [clear - H512 SP SPE cap rc sp; lia | lia])| exact SP16| fold SP; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia])| exact S47
      | unfold SA_TR_FRAME; eapply ExecF.rng_sub; [exact RFRM| (first [clear - LO SP SPE cap lo rc sp; lia | lia])| (first [clear - SP SPE cap lo rc sp; lia | lia])]
      | fold SP; eapply ExecF.rng_sub; [exact RFRM| (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia])| (first [clear - B SP SPE cap lo rc sp; lia | lia])]
      | unfold SA_TR_FRAME; exact CW0| unfold SA_TR_SAVES; exact CSV| fold SP; exact CSL
      | rewrite GE1; exact RUGOT| exact RUAR| rewrite GE2; exact RSHG| exact RSHV| exact MI| exact RIMG| ].
    fold SP. intros m1 C0 SAV SL1 MU1 WM1 MI1.
    unfold t01_wrSA, SA_TR_FRAME, SA_TR_SAVES in MU1.
     
    pose proof (stk_transport_disjoint psegsAS _ m m1 lo SP STa MU1 WM1 ltac:(cbn; (first [clear - B SP SPE cap lo rc sp; lia | lia]))) as STa1.
    pose proof (stk_transport_disjoint psegsAS _ m m1 SP (SPE - 512) STlp MU1 WM1 ltac:(cbn; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]))) as STlp1.
    pose proof (stk_transport_disjoint psegsAS _ m m1 (SPE - 504) (SP + 208) STm1 MU1 WM1 ltac:(cbn; (first [clear - B SP SPE cap rc sp; lia | lia]))) as STm11.
    pose proof (stk_transport_disjoint psegsAS _ m m1 (SP + 224) (SPE - 104) STm2 MU1 WM1 ltac:(cbn; (first [clear - B CE L0 L6 LC LO Lc SP SPE SPR cap content lo rc sp; lia | lia]))) as STm21.
    assert (UAR1 : uar_on psegsAS m1).
    { unfold uar_on in *. eapply (rw_cells_transport psegsAS _ m m1 _ _ RUAR MU1 WM1).
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold A_UAR; repeat split; try exact I; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]). }
    assert (SHB1 : shbase_ok psegsAS m1).
    { split.
      - eapply (rw_cells_transport psegsAS _ m m1 _ _ RSHG MU1 WM1).
        cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold A_SHGOT; repeat split; try exact I; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]).
      - eapply (rw_cells_transport psegsAS _ m m1 _ _ RSHV MU1 WM1).
        cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold A_SHVAR; repeat split; try exact I; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]). }
     
    assert (HP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st) (map to_ablock LB ++ LF) m1).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
      repeat (apply Forall_cons; [left; left; cbn [fst snd]; split; (first [clear - AB AB47 B CE LO S47 SAB SP SPE SPR cap lo rc sp; lia | lia])|]). apply Forall_nil. }
     
    assert (SZ1 : stk_shz0 psegsAS m1 SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in *.
      unfold PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in SZ0.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.shz0_munchA _ m m1); [| exact MU1|].
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (SPE - (512 + 131072 + 16)) (512 + 131072 + 16));
          [(first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia])| (first [clear - B SP SPE cap rc sp; lia | lia])| lia| (first [clear - B SP SPE cap rc sp; lia | lia])| (first [clear - S47 SP SPE cap rc sp; lia | lia])| exact SZ0].
      - cbn [disjoint_from]. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        repeat split; try exact I; Z.div_mod_to_equations; (first [clear - B CE H H0 H4 H5 H9 LO SA32 SP SPE lo q q0 q1 r r0 r1 rc sp; lia | lia]). }
    assert (MAP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK)
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.mapped_of_stkA m1 lo SP); [exact STa1| (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia])| (first [clear - SP SPE cap rc sp; lia | lia])| (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia])]. }
     
    assert (TOP : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L).
    { unfold SA_START_OFF in SP0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
      match goal with |- _ <= ?f ?x => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Gap.page_round_up_Z_bounds x) as PB end.
      lia. }
     
    eapply ExecF.evtF_cut.
    { change psegsAS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs.
      eapply (HSM L RNG (psa_m st) (map to_ablock LB ++ LF) m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                FR fc SA_TR_FKN lo);
        try (rewrite MState.unsigned_lit by (first [clear - B CE LO S47 SP SPE SPR cap lo rc sp; lia | lia])).
      - right; right; right; right; reflexivity.
      - exact HP1.
      - exact UAR1.
      - exact SHB1.
      - exact MI1.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]).
      - (first [clear - B CE L LO SP SPE SPR TOP cap lo rc sp; lia | lia]).
      - exact SZ1.
      - exact MAP1.
      - unfold SA_TR_FKN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize, SA_TR_FKC; cbn; lia.
      - reflexivity.
      - exact TP.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK; (first [clear - B CE LO SP SPE SPR cap lo rc sp; lia | lia]).
      - exact RLO.
      - exact RIMG.
      - exact AFR.
      - exact SMF5. }
    intros ms PSM.
    destruct PSM as (FB & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & AG2 & FK2 & GR2 & SZ2
                     & MI2 & FB0 & FB64 & FBK & FBLO & FBHI & HP2 & SHZ2 & SHW2 & (j0 & j1 & j2 & junk & FC2)).
    rewrite (MState.ret_pc_even SA_T_SM_RA); [| unfold SA_T_SM_RA; lia| reflexivity].
     
    rewrite MState.unsigned_lit in AG2, SZ2 by (first [clear - B CE FB FB0 LO S47 SP SPE SPR cap lo rc sp; lia | lia]).
    pose proof (agree_out_munchSA _ _ _ AG2) as MU2.
    pose proof (wmono_growSA _ _ GR2) as WM2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP1)
      as (_ & _ & _ & _ & _ & _ & FKLO & FKHI).
    pose proof ATOP_range as [_ ATU]. unfold ATOP_MAX in ATU.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize, SA_TR_FKC in FBK, FBHI, HP2, SHZ2, SHW2, FC2.
    change (2 ^ (6 + 5)) with 2048 in FBK, FBHI, HP2, SHZ2, SHW2, FC2.
    change (Z.to_nat (2048 - 32)) with 2016%nat in FC2.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKLO.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in FBHI.
     
    destruct (stk_split psegsAS m1 (SP + 224) (SP + 376) (SPE - 104) STm21 ltac:((first [clear - B FB SP SPE cap rc sp; lia | lia]))) as [STm3 STg].
    destruct (stk_split psegsAS m1 (SP + 376) (SP + 384) (SPE - 104) STg ltac:((first [clear - B FB SP SPE cap rc sp; lia | lia]))) as [ST376 STm4]. clear STg.
    destruct (stk_w8sSA m1 (SP + 376) 1 ltac:(replace (SP + 376 + 8 * Z.of_nat 1) with (SP + 384) by (first [clear - FB SP SPE cap rc sp; lia | lia]); exact ST376))
      as (b376 & C376).
    cbn [w8sSA] in C376.
    assert (C376b : rw_cells psegsAS m2 (SP + 376) [C8 (le_bytes_to_word (firstn 8 b376))]).
    { eapply (rw_cells_agreeSA _ m1 m2 _ _ AG2); [cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply dj_sm_aboveSA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - AB AB47 B CE FB FB0 FKHI FKLO L LO S47 SAB SP SPE SPR cap lo rc sp; lia | lia])| exact C376]. }
     
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m2 FB [C8 j0; C8 j1; C8 j2] _) FC2)
      as [FHD FREST].
    pose proof AFR as (RFK & RFKS & _).
     
    eapply (SA_tr_T2 RNG _ SP FB);
      [(first [clear - B CE FB FB0 LO SP SPE SPR cap lo rc sp; lia | lia])| (first [clear - AB AB47 B FB FB0 S47 SAB SP SPE SPR cap rc sp; lia | lia])| eapply ExecF.rng_sub; [exact RFRM| (first [clear - B CE FB FB0 LO SP SPE SPR cap lo rc sp; lia | lia])| (first [clear - B FB SP SPE cap lo rc sp; lia | lia])]
      | (first [clear - B CE FB FB0 FBLO FKLO L L0 L6 LC LO Lc SP SPE SPR cap content lo rc sp; lia | lia])| (first [clear - B CE FB FBHI FKHI L LO SP SPE SPR cap lo rc sp; lia | lia])| eapply ExecF.rng_sub; [exact RFK| (first [clear - FB FBLO L SP SPE cap rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - FB FBHI L SP SPE cap rc sp; lia | lia])]
      | left; (first [clear - B CE FB FB0 FBHI FKHI L LO SP SPE SPR cap lo rc sp; lia | lia])| exact C376b| exact FHD| exact MI2| exact RIMG| ].
    intros m3 SLF HDR MU3 WM3 MI3.
    unfold t2_wrSA in MU3.
    assert (IMGSH : AddrAS.img_hi < 2147450880) by (vm_compute; reflexivity).
     
    assert (SFE : 8 * shadow_of FB = FB + 8 * 2147450880).
    { clear - FB0 FB64. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations; (first [clear - FB FB64 H H0 H4 q q0 r r0; lia | lia]). }
    pose proof (v_shadowSA FB ltac:((first [clear - FB FB0 SP SPE cap rc sp; lia | lia])) FB64) as (VSa & VSb & VSc).
     
    assert (NS : nshz FB 2048 = 256%nat).
    { clear - FB0 FB64. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((FB + 2048 - 1) / 8 - FB / 8 + 1) with 256 by (Z.div_mod_to_equations; (first [clear - FB FB64 H H0 H4 H5 H9 q q0 q1 r r0 r1; lia | lia])). reflexivity. }
    pose proof (shz0_shw_cellsSA m2 FB 2048 SHZ2 SHW2) as SHC. rewrite NS in SHC.
    assert (SHC2 : rw_cells psegsAS m2 (shadow_of FB)
                     ([C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ++ [CB 252 (repeat (Z_to_bv 8 0) 252)])).
    { eapply rw_cells_recast; [exact SHC| cbn; repeat split; try exact I; try reflexivity; try apply repeat_length
                               | reflexivity| reflexivity]. }
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m2 (shadow_of FB) _ _)) in SHC2.
    destruct SHC2 as [SH4 SH252]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in SH252.
     
    assert (DSH : forall a n, shadow_of FB <= a -> a + n <= shadow_of FB + 256 ->
                  disjoint_from [(SP + 376, SP + 384); (FB, FB + 24)] a n).
    { pose proof FBK as FBK0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FBK0.
      clear - FBK0 SFE FBHI FKHI CE LO B ATL ATU S47 SPR H512 FB0.
      intros a n Ha Hn. cbn [disjoint_from]. destruct FBK0 as [[K1 K2]|[K1 K2]]; repeat split; try exact I; (first [clear - B CE FB FBHI FKHI Ha Hn K1 K2 L LO SFE SP SPE a lo n rc sp; lia | lia]). }
    pose proof (rw_cells_transport psegsAS _ m2 m3 _ _ SH4 MU3 WM3
                  ltac:(cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply DSH; (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia]))) as SH4b.
    pose proof (rw_cells_transport psegsAS _ m2 m3 _ _ SH252 MU3 WM3
                  ltac:(cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply DSH; (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia]))) as SH252b.
     
    eapply (SA_tr_T3 RNG _ (shadow_of FB));
      [(first [clear - B CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| (first [clear - B CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| exact SH4b| exact MI3
      | eapply (fk_sh_rngSA RNG L FB);
        [exact RFKS| (first [clear - FB FKLO L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB FBLO L NS SP SPE VSb cap rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - FB FBHI L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - B CE FB FB0 LO NS SP SPE SPR VSb VSc cap lo rc sp; lia | lia])| lia]
      | ].
    intros m4 SHH MU4 WM4 MI4.
    

    assert (HP3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP2| exact MU3| exact WM3|].
      apply Forall_cons; [left; left; cbn [fst snd]; split; (first [clear - AB AB47 B CE FB FB0 LO NS S47 SAB SP SPE SPR VSb cap lo rc sp; lia | lia])|].
      apply Forall_cons; [left; right; right; exists 5, FB, 2048; split; [left; reflexivity| cbn [fst snd]; (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])]|].
      apply Forall_nil. }
    assert (HP4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m4).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP3| exact MU4| exact WM4|].
      apply Forall_cons; [|apply Forall_nil].
      right; right. right; right. exists 5, FB, 2048. split; [left; reflexivity|].
      cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia. }
     
    pose proof (rw_cells_transport psegsAS _ m3 m4 _ _ SH252b MU4 WM4
                  ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; repeat split; try exact I; (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])))
      as SH252c.
    assert (SH2 : rw_cells psegsAS m4 (shadow_of FB + 4) ([CB 81 (repeat (Z_to_bv 8 0) 81)] ++ [CB 171 (repeat (Z_to_bv 8 0) 171)])).
    { eapply rw_cells_recast; [exact SH252c| cbn; repeat split; try exact I; try reflexivity; try apply repeat_length
                               | reflexivity| reflexivity]. }
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m4 (shadow_of FB + 4) _ _)) in SH2.
    destruct SH2 as [SH81 SH171]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in SH171.
    assert (MAP4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m4 (shadow_of FB + 4) 81).
    { pose proof (stk_of_rw_cells psegsAS m4 _ _ SH81) as STS. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in STS.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.mapped_of_stkA m4 (shadow_of FB + 4) (shadow_of FB + 4 + 81));
        [exact STS| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - B CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])]. }
     
    eapply (SA_tr_F8call RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (shadow_of FB + 4) 81);
      [(first [clear - B CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| lia| (first [clear - B CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| exact MAP4
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtMemsetArtA.rtms_heapA AI _ _ _ _ _ HP4)
      | exact MI4| exact RIMG
      | eapply (fk_sh_rngSA RNG L FB);
        [exact RFKS| (first [clear - FB FKLO L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB FBLO L NS SP SPE VSb cap rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - FB FBHI L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - B CE FB FB0 LO NS SP SPE SPR VSb VSc cap lo rc sp; lia | lia])| lia]
      | ].
    intros v0 v1 v2 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 m5 MU5 WM5 MI5 FIL5.
     
    pose proof (rw_cells_transport psegsAS _ m4 m5 _ _ SH171 MU5 WM5
                  ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; repeat split; try exact I; (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])))
      as SH171b.
    assert (SH3 : rw_cells psegsAS m5 (shadow_of FB + 85)
                    ([C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
                     ++ [CB 116 (repeat (Z_to_bv 8 0) 116)])).
    { replace (shadow_of FB + 85) with (shadow_of FB + 4 + 81) by (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia]).
      eapply rw_cells_recast; [exact SH171b| cbn; repeat split; try exact I; try reflexivity; try apply repeat_length
                               | reflexivity| reflexivity]. }
    apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m5 (shadow_of FB + 85) _ _)) in SH3.
    destruct SH3 as [SH55 SH116]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in SH116.
     
    eapply (SA_tr_T4a RNG _ (shadow_of FB));
      [(first [clear - B CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| (first [clear - B CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| exact SH55| exact MI5
      | eapply (fk_sh_rngSA RNG L FB);
        [exact RFKS| (first [clear - FB FKLO L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB FBLO L NS SP SPE VSb cap rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - FB FBHI L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - B CE FB FB0 LO NS SP SPE SPR VSb VSc cap lo rc sp; lia | lia])| lia]
      | ].
    intros m6 SH55b MU6 WM6 MI6.
     
    pose (z0 := Z_to_bv 8 0).
    eapply (SA_tr_T4b RNG _ (shadow_of FB) z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0 z0);
      [(first [clear - B CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| (first [clear - B CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| exact SH55b| exact MI6
      | eapply (fk_sh_rngSA RNG L FB);
        [exact RFKS| (first [clear - FB FKLO L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB FBLO L NS SP SPE VSb cap rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - FB FBHI L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - B CE FB FB0 LO NS SP SPE SPR VSb VSc cap lo rc sp; lia | lia])| lia]
      | ].
    intros m7 SHT MU7 WM7 MI7.
     
    assert (MU47 : munch [(shadow_of FB + 4, shadow_of FB + 140)] m4 m7).
    { assert (S1 : sub_fp [(shadow_of FB + 4, shadow_of FB + 4 + 81)] [(shadow_of FB + 4, shadow_of FB + 140)])
        by (intros ?x (Hx & _); split; [(first [clear - FB Hx NS SP SPE VSb cap rc sp x; lia | lia])| exact I]).
      assert (S2 : sub_fp [(shadow_of FB + 85, shadow_of FB + 140)] [(shadow_of FB + 4, shadow_of FB + 140)])
        by (intros ?x (Hx & _); split; [(first [clear - FB Hx NS SP SPE VSb cap rc sp x; lia | lia])| exact I]).
      eapply munch_trans; [eapply munch_weaken; [exact S1| exact MU5]|].
      eapply munch_trans; [eapply munch_weaken; [exact S2| exact MU6]| eapply munch_weaken; [exact S2| exact MU7]]. }
    pose proof (wmono_trans psegsAS _ _ _ WM5 (wmono_trans psegsAS _ _ _ WM6 WM7)) as WM47.
    assert (HP7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m7).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP4| exact MU47| exact WM47|].
      apply Forall_cons; [|apply Forall_nil].
      right; right. right; right. exists 5, FB, 2048. split; [left; reflexivity|].
      cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia. }
     
    assert (MAP7 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m7 (shadow_of FB + 4) 81).
    { pose proof (filled_mappedSA _ _ _ _ FIL5) as M5. replace (shadow_of FB + 4 + 81 - (shadow_of FB + 4)) with 81 in M5 by (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia]).
      eapply (mapped_munchSA _ m5 m7); [exact M5| eapply munch_trans; [exact MU6| exact MU7]|].
      cbn [disjoint_from]. repeat split; try exact I; (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia]). }
     
    eapply (SA_tr_00call RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (shadow_of FB + 4) 81);
      [(first [clear - B CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| lia| (first [clear - B CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap lo rc sp; lia | lia])| exact MAP7
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtMemsetArtA.rtms_heapA AI _ _ _ _ _ HP7)
      | exact MI7| exact RIMG
      | eapply (fk_sh_rngSA RNG L FB);
        [exact RFKS| (first [clear - FB FKLO L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB FBLO L NS SP SPE VSb cap rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - FB FBHI L NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - FB NS SP SPE VSb cap rc sp; lia | lia])| (first [clear - B CE FB FB0 LO NS SP SPE SPR VSb VSc cap lo rc sp; lia | lia])| lia]
      | ].
    intros w0' w1' w2' d1 d2 d3 d4 d5 d6 d7 w3' w4' w5' w6' m8 MU8 WM8 MI8 FIL8.
     
    assert (HP8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m8).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP7| exact MU8| exact WM8|].
      apply Forall_cons; [|apply Forall_nil].
      right; right. right; right. exists 5, FB, 2048. split; [left; reflexivity|].
      cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia. }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A cap HP8) as AB8.
    specialize (AB8 ltac:(right; apply in_or_app; left; exact (in_map _ LB _ INB))).
    destruct AB8 as (CAPB & ABR & RBA & RBS & ABS8 & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABR.
    destruct ABR as (ABK & _ & AHI & A16).
    assert (ZLC : zlength content = Z.of_nat (length content)) by reflexivity.
    rewrite ZLC in LC, L6.
    assert (CAP8 : 8 <= cap) by (clear - C8M LC L6 L0; Z.div_mod_to_equations; (first [clear - C8M H L0 L6 LC Lc cap content q r; lia | lia])).
    assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; (first [clear - A A16 H H0 H4 q q0 r r0; lia | lia])).
    assert (AL0 : 0 <= A) by (destruct ABK as [[K1 K2]|[K1 K2]]; (first [clear - A FB K1 NS SP SPE VSb cap content rc sp; lia | lia])).
    hideSA ABK.
     
    assert (DBF : A + cap <= FB \/ FB + 2048 <= A).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048) (to_ablock (p, A, cap)) HP2
                    ltac:(left; reflexivity) ltac:(right; apply in_or_app; left; exact (in_map _ LB _ INB))
                    ltac:(cbn; discriminate)) as D.
      cbn in D. lia. }
    hideSA DBF.
     
    assert (SFL : 2147450880 <= shadow_of FB) by (first [clear - A AL0 B CAPB CE FB FB0 FBLO FKLO L LO NS SFE SP SPE SPR VSb cap content lo rc sp; lia | lia]).
    assert (SFH : shadow_of FB + 256 <= SP) by (apply shadow_belowSA; (first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb VSc cap content lo rc sp; lia | lia])).
    assert (SFK : shadow_of FB + 256 <= 0x10007fff8000) by (first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap content lo rc sp; lia | lia]).
     
    destruct (stk_split psegsAS m1 (SPE - 504) (SP + 64) (SP + 208) STm11 ltac:((first [clear - A AL0 B FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [_ STq].
    destruct (stk_split psegsAS m1 (SP + 64) (SP + 72) (SP + 208) STq ltac:((first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [ST64 STq2]. clear STq.
    destruct (stk_split psegsAS m1 (SP + 72) (SP + 80) (SP + 208) STq2 ltac:((first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [_ STq3]. clear STq2.
    destruct (stk_split psegsAS m1 (SP + 80) (SP + 88) (SP + 208) STq3 ltac:((first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [ST80 STq4]. clear STq3.
    destruct (stk_split psegsAS m1 (SP + 88) (SP + 192) (SP + 208) STq4 ltac:((first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [_ STq5]. clear STq4.
    destruct (stk_split psegsAS m1 (SP + 192) (SP + 200) (SP + 208) STq5 ltac:((first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [ST192 _]. clear STq5.
    destruct (stk_split psegsAS m1 (SP + 224) (SP + 232) (SP + 376) STm3 ltac:((first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]))) as [ST224 _].
    destruct (stk_w8sSA m1 (SP + 64) 1 ltac:(replace (SP + 64 + 8 * Z.of_nat 1) with (SP + 72) by (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]); exact ST64)) as (b64 & C64).
    destruct (stk_w8sSA m1 (SP + 80) 1 ltac:(replace (SP + 80 + 8 * Z.of_nat 1) with (SP + 88) by (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]); exact ST80)) as (b80 & C80).
    destruct (stk_w8sSA m1 (SP + 192) 1 ltac:(replace (SP + 192 + 8 * Z.of_nat 1) with (SP + 200) by (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]); exact ST192))
      as (b192 & C192).
    destruct (stk_w8sSA m1 (SP + 224) 1 ltac:(replace (SP + 224 + 8 * Z.of_nat 1) with (SP + 232) by (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]); exact ST224))
      as (b224 & C224).
    cbn [w8sSA] in C64, C80, C192, C224.
     
    assert (C64b : rw_cells psegsAS m2 (SP + 64) [C8 (le_bytes_to_word (firstn 8 b64))]).
    { eapply (rw_cells_agreeSA _ m1 m2 _ _ AG2); [cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply dj_sm_aboveSA;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AB AB47 AL0 B CAPB CE FB FB0 FKHI FKLO L LO NS S47 SAB SP SPE SPR VSb cap content lo rc sp; lia | lia])| exact C64]. }
    assert (C80b : rw_cells psegsAS m2 (SP + 80) [C8 (le_bytes_to_word (firstn 8 b80))]).
    { eapply (rw_cells_agreeSA _ m1 m2 _ _ AG2); [cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply dj_sm_aboveSA;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AB AB47 AL0 B CAPB CE FB FB0 FKHI FKLO L LO NS S47 SAB SP SPE SPR VSb cap content lo rc sp; lia | lia])| exact C80]. }
    assert (C192b : rw_cells psegsAS m2 (SP + 192) [C8 (le_bytes_to_word (firstn 8 b192))]).
    { eapply (rw_cells_agreeSA _ m1 m2 _ _ AG2); [cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply dj_sm_aboveSA;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AB AB47 AL0 B CAPB CE FB FB0 FKHI FKLO L LO NS S47 SAB SP SPE SPR VSb cap content lo rc sp; lia | lia])| exact C192]. }
    assert (C224b : rw_cells psegsAS m2 (SP + 224) [C8 (le_bytes_to_word (firstn 8 b224))]).
    { eapply (rw_cells_agreeSA _ m1 m2 _ _ AG2); [cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; apply dj_sm_aboveSA;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AB AB47 AL0 B CAPB CE FB FB0 FKHI FKLO L LO NS S47 SAB SP SPE SPR VSb cap content lo rc sp; lia | lia])| exact C224]. }
     
    set (W28 := [(SP + 376, SP + 384); (FB, FB + 24); (shadow_of FB, shadow_of FB + 256)]).
    assert (SW : forall a b, shadow_of FB <= a -> b <= shadow_of FB + 256 -> sub_fp [(a, b)] W28).
    { intros a b Ha Hb. unfold W28. intros x (H1 & H2 & H3 & _). split; [(first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI H3 Ha Hb L LO NS SFE SP SPE SPR VSb a b cap content lo rc sp x; lia | lia])| exact I]. }
    assert (S3 : sub_fp [(SP + 376, SP + 384); (FB, FB + 24)] W28).
    { unfold W28. intros x (H1 & H2 & H3 & _). repeat split; try exact I; (first [clear - A AL0 FB H1 H2 NS SP SPE VSb cap content rc sp x; lia | lia]). }
    assert (MU28 : munch W28 m2 m8).
    { eapply munch_trans; [eapply munch_weaken; [exact S3| exact MU3]|].
      eapply munch_trans; [eapply munch_weaken; [| exact MU4]; apply SW; (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])|].
      eapply munch_trans; [eapply munch_weaken; [| exact MU5]; apply SW; (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])|].
      eapply munch_trans; [eapply munch_weaken; [| exact MU6]; apply SW; (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])|].
      eapply munch_trans; [eapply munch_weaken; [| exact MU7]; apply SW; (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])|].
      eapply munch_weaken; [| exact MU8]; apply SW; (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]). }
    pose proof (wmono_trans psegsAS _ _ _ WM3 (wmono_trans psegsAS _ _ _ WM4 (wmono_trans psegsAS _ _ _ WM5
                  (wmono_trans psegsAS _ _ _ WM6 (wmono_trans psegsAS _ _ _ WM7 WM8))))) as WM28.
    pose proof (rw_cells_transport psegsAS _ m2 m8 _ _ C64b MU28 WM28
                  ltac:(unfold W28; cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; repeat split; try exact I; (first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI L LO NS SFH SP SPE SPR VSb cap content lo rc sp; lia | lia])))
      as C64c.
    pose proof (rw_cells_transport psegsAS _ m2 m8 _ _ C80b MU28 WM28
                  ltac:(unfold W28; cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; repeat split; try exact I; (first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI L LO NS SFH SP SPE SPR VSb cap content lo rc sp; lia | lia])))
      as C80c.
    pose proof (rw_cells_transport psegsAS _ m2 m8 _ _ C192b MU28 WM28
                  ltac:(unfold W28; cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; repeat split; try exact I; (first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI L LO NS SFH SP SPE SPR VSb cap content lo rc sp; lia | lia])))
      as C192c.
    pose proof (rw_cells_transport psegsAS _ m2 m8 _ _ C224b MU28 WM28
                  ltac:(unfold W28; cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat]; repeat split; try exact I; (first [clear - A AL0 B CAPB CE FB FB0 FBHI FKHI L LO NS SFH SP SPE SPR VSb cap content lo rc sp; lia | lia])))
      as C224c.
     
    assert (LNB : Z.of_nat (length (map (Z_to_bv 8) content)) <= cap) by (rewrite length_map; (first [clear - A AL0 FB LC NS SP SPE VSb cap content rc sp; lia | lia])).
    assert (BA8 : bytes_at psegsAS m8 A (map (Z_to_bv 8) content)).
    { unfold hidSA in ABK, DBF.
      eapply (bytes_at_munchSA W28 m2 m8); [exact MU28| unfold W28; cbn [disjoint_from]; repeat split; try exact I; (first [clear - A ABK AHI AL0 B CAPB CE DBF FB FB0 FBHI FBLO FKHI FKLO L LNB LO NS SFE SP SPE SPR VSb cap content lo rc sp; lia | lia])|].
      eapply (bytes_at_fkkeepSA _ m1 m2 (to_ablock (p, A, cap)));
        [exact FK2| apply in_or_app; left; exact (in_map _ LB _ INB)| cbn; (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])| cbn; (first [clear - A AL0 FB LNB NS SP SPE VSb cap content rc sp; lia | lia])|].
      eapply (bytes_at_munchSA _ m m1); [exact MU1| cbn [disjoint_from]; repeat split; try exact I; (first [clear - A AHI AL0 B CAPB CE FB FB0 FBHI FKHI L LNB LO NS SP SPE SPR VSb cap content lo rc sp; lia | lia])| exact BA]. }
     
    pose proof (ro_cells_two_ofSA m8 A (map (Z_to_bv 8) content) 2 BA8 ltac:(rewrite length_map; (first [clear - A AL0 B CAPB CE FB FB0 L0 L6 LO Lc NS SP SPE SPR VSb cap content lo rc sp; lia | lia]))) as CF8.
    change (A + Z.of_nat 2) with (A + 2) in CF8.
    pose proof (shadow_of_blkSA A 2 AL0 A8 ltac:(lia)) as SO2.
    pose proof (shadow_of_blkSA A 3 AL0 A8 ltac:(lia)) as SO3. replace (A + 3) with (A + 2 + 1) in SO3 by (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia]).
    assert (SB0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + 256 <= SP).
    { rewrite <- SO2. apply shadow_belowSA; (first [clear - A AHI AL0 B CAP8 CAPB CE FB FB0 LO NS SP SPE SPR VSb cap content lo rc sp; lia | lia]). }
    assert (SZB : m8 (Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)) = Some (Z_to_bv 8 0)).
    { pose proof (ABS8 0 ltac:(lia) ltac:((first [clear - A AL0 CAPB FB NS SP SPE VSb cap content rc sp; lia | lia]))) as E. rewrite Z.add_0_r in E. rewrite E.
      replace (8 * 0 + 8 <=? cap) with true by (symmetry; apply Z.leb_le; (first [clear - A AL0 CAP8 FB NS SP SPE VSb cap content rc sp; lia | lia])). reflexivity. }
    assert (SHA : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A).
    { rewrite <- SO2. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - AL0. Z.div_mod_to_equations. lia. }
    assert (SH0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m8 (shadow_of (A + 2)) [C1 (Z_to_bv 8 0)]).
    { rewrite SO2. apply ro_cells_oneSA; [(first [clear - A AL0 FB NS SHA SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AB AB47 AL0 B CAPB FB FB0 NS SAB SB0 SP SPE SPR VSb cap content rc sp; lia | lia])| exact SZB]. }
    assert (SH1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAS m8 (shadow_of (A + 2 + 1)) [C1 (Z_to_bv 8 0)]).
    { rewrite SO3. apply ro_cells_oneSA; [(first [clear - A AL0 FB NS SHA SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AB AB47 AL0 B CAPB FB FB0 NS SAB SB0 SP SPE SPR VSb cap content rc sp; lia | lia])| exact SZB]. }
    assert (SHL : 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (cap + 7)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - CAP8. Z.div_mod_to_equations. lia. }
     
    subst a0 a1.
    eapply (SA_tr_T5 RNG _ SP (A + 2) Lc);
      [(first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AHI AL0 B CAP8 CAPB CE FB FB0 LO NS SP SPE SPR VSb cap content lo rc sp; lia | lia])| (first [clear - A AL0 B CAP CAPB CE FB FB0 L0 L6 LC LO Lc NS SP SPE SPR VSb cap content lo rc sp; lia | lia])| left; (first [clear - A AHI AL0 B CAP8 CAPB CE FB FB0 LO NS SP SPE SPR VSb cap content lo rc sp; lia | lia])| left; rewrite SO2; (first [clear - A AL0 FB NS SB0 SP SPE VSb cap content rc sp; lia | lia])| left; rewrite SO3; (first [clear - A AL0 FB NS SB0 SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AL0 B CAPB CE FB FB0 LO NS SP SPE SPR VSb cap content lo rc sp; lia | lia])| (first [clear - A AB AB47 AL0 B CAPB FB FB0 NS S47 SAB SP SPE SPR VSb cap content rc sp; lia | lia])
      | exact C64c| exact C80c| exact C192c| exact C224c| exact CF8| exact SH0| exact SH1| exact MI8
      | eapply ExecF.rng_sub; [exact RFRM| (first [clear - A AL0 B CAPB CE FB FB0 LO NS SP SPE SPR VSb cap content lo rc sp; lia | lia])| (first [clear - A AL0 B FB NS SP SPE VSb cap content lo rc sp; lia | lia])]
      | eapply ExecF.rng_sub; [exact RBA| (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AL0 CAP8 FB NS SP SPE VSb cap content rc sp; lia | lia])]
      | rewrite SO2; eapply ExecF.rng_sub; [exact RBS| (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AL0 FB NS SHL SP SPE VSb cap content rc sp; lia | lia])]
      | rewrite SO3; eapply ExecF.rng_sub; [exact RBS| (first [clear - A AL0 FB NS SP SPE VSb cap content rc sp; lia | lia])| (first [clear - A AL0 FB NS SHL SP SPE VSb cap content rc sp; lia | lia])]
      | exact RIMG| ].
    intros m9 a2' s4' v224 SL64 SL80 SL192 SL224 EV224 ES4 MU9 WM9 MI9.
     
    unfold t5_wrSA in MU9.
    assert (HP9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m9).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP8| exact MU9| exact WM9|].
      repeat (apply Forall_cons; [left; left; cbn [fst snd]; split; (first [clear - A AB AB47 AL0 B CAPB CE FB FB0 LO NS S47 SAB SP SPE SPR VSb cap content lo rc sp; lia | lia])|]). apply Forall_nil. }
     
    pose proof FKB as FKB'. pose proof FBK as FBK'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ
      in FKB', FBK'.
    hideSA FKB'. hideSA FBK'.
    assert (IMA : AddrAS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in IMA.
     
    assert (EQS : forall a, 0 <= a < AddrAS.img_hi -> m9 (Mem.wa a) = m (Mem.wa a)).
    { clear - MU9 MU28 AG2 MU1 IMGSH IMGHI IMA FKLO FKHI FBLO FBHI SFE SFL SFH CE LO B ATL ATU S47 SPR H512 FB0. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - Ha SPE a rc sp; lia | lia])).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE Ha LO SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FBLO FKLO Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      rewrite (AG2 _ ltac:(rewrite U; eapply (dj_sm_belowSA L SP a 1);
                             try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FKHI FKLO Ha L LO S47 SP SPE a lo rc sp; lia | lia]))).
      apply MU1. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE Ha LO SP SPE a lo rc sp; lia | lia]). }
     
    pose proof TRC as ((AEB1 & AEB2 & (el & AEL) & (ext & EXL & AEX)) & DSL & _ & _).
    assert (PAB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (PAB0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (PAX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (PAX0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (AEL9 : rw_cells psegsAS m9 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16) [C8 el]).
    { clear - AEL EQS PAB PAB0. eapply rw_cells_eqonSA; [| exact AEL]. intros a Ha. apply EQS.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. lia. }
    assert (AEX9 : rw_cells psegsAS m9 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT [CB 4096 ext]).
    { clear - AEX EQS PAX PAX0. eapply rw_cells_eqonSA; [| exact AEX]. intros a Ha. apply EQS.
      cbn [cells_size csize Nat.add] in Ha. lia. }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefXF.stk_grow m1 m2 lo SP STa1 ltac:((first [clear - A AL0 B CAPB CE EXL FB FB0 LO NS SP SPE SPR VSb cap content ext lo rc sp; lia | lia])) GR2) as STa2.
    pose proof (stk_transport_disjoint psegsAS _ m2 m8 lo SP STa2 MU28 WM28
                  ltac:(unfold W28; cbn [disjoint_from]; repeat split; try exact I; (first [clear - A AL0 B CAPB CE EXL FB FB0 FBHI FKHI L LO NS SFE SP SPE SPR VSb cap content ext lo rc sp; lia | lia]))) as STa8.
    pose proof (stk_transport_disjoint psegsAS _ m8 m9 lo SP STa8 MU9 WM9
                  ltac:(cbn [disjoint_from]; repeat split; try exact I; (first [clear - A AL0 EXL FB NS SP SPE VSb cap content ext lo rc sp; lia | lia]))) as STa9.
    

    assert (S8 : SP mod 8 = 0) by (clear - SA32; Z.div_mod_to_equations; (first [clear - H H0 H4 SA32 SP SPE q q0 r r0 sp; lia | lia])).
    assert (S16 : SP mod 16 = 0) by (clear - SA32; Z.div_mod_to_equations; (first [clear - H H0 H4 SA32 SP SPE q q0 r r0 sp; lia | lia])).
    assert (SSE : 8 * shadow_of (SP - 4112) = SP - 4112 + 8 * 2147450880).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - S8. Z.div_mod_to_equations. lia. }
    assert (SSE2 : shadow_of (SP - 4096) = shadow_of (SP - 4112) + 2).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - S8. Z.div_mod_to_equations. lia. }
    assert (N2 : nshz (SP - 4112) 16 = 2%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((SP - 4112 + 16 - 1) / 8 - (SP - 4112) / 8 + 1) with 2 by (clear - S8; Z.div_mod_to_equations; (first [clear - H H0 H4 H5 H9 S8 SP SPE q q0 q1 r r0 r1 sp; lia | lia])). reflexivity. }
    assert (N512 : nshz (SP - 4096) 4096 = 512%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((SP - 4096 + 4096 - 1) / 8 - (SP - 4096) / 8 + 1) with 512 by (clear - S8; Z.div_mod_to_equations; (first [clear - H H0 H4 H5 H9 S8 SP SPE q q0 q1 r r0 r1 sp; lia | lia])). reflexivity. }
    assert (SZA : shz0 psegsAS m9 (SP - 4112) 16).
    { assert (SZA0 : shz0 psegsAS m (SP - 4112) 16).
      { unfold stk_shz0, PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in SZ0.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (SPE - (512 + 131072 + 16)) (512 + 131072 + 16));
          [(first [clear - A AL0 CAPB CE EXL FB FB0 LO N2 N512 NS SP SPE SPR VSb cap content ext lo rc sp; lia | lia])| (first [clear - A AL0 B EXL FB N2 N512 NS SP SPE VSb cap content ext rc sp; lia | lia])| lia| (first [clear - A AL0 B EXL FB N2 N512 NS SP SPE VSb cap content ext rc sp; lia | lia])| (first [clear - A AL0 EXL FB N2 N512 NS S47 SP SPE VSb cap content ext rc sp; lia | lia])| exact SZ0]. }
      unfold shz0, u8ro in SZA0 |- *. rewrite N2 in SZA0 |- *. clear - SZA0 MU9 MU28 AG2 MU1 SSE SSE2 S16 S8 FKB' FBK' FKLO FKHI FBLO FBHI SFE SFH CE LO B ATL ATU S47 SPR H512 FB0 FB64.
      eapply bytes_at_eqonSA; [| exact SZA0]. intros a Ha. rewrite repeat_length in Ha. change (Z.of_nat 2) with 2 in Ha.
      unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 Ha LO S47 SP SPE SSE a lo rc sp; lia | lia])).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE a lo rc sp; lia | lia]))).
      rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; unfold hidSA in FBK'; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FBK' FKHI Ha L LO S47 SFE SP SPE SSE SSE2 a lo rc sp; lia | lia]))).
      rewrite (AG2 _ ltac:(rewrite U; unfold hidSA in FKB';
                             eapply (dj_sm_shbelowSA L SP a 1);
                             [exact S16| (first [clear - FB FKLO L SP SPE rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FKB' L LO SP SPE SSE SSE2 lo rc sp; lia | lia])
                             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ;
                               destruct FKB' as [[K1 K2]|[K1 K2]]; [left|right]; (first [clear - FB K1 K2 L SP SPE rc sp; lia | lia])
                             | (first [clear - B CE FB FB0 LO SP SPE SSE SSE2 lo rc sp; lia | lia])| (first [clear - B FB FB0 S47 SP SPE SSE SSE2 rc sp; lia | lia])| lia| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB SP SPE a rc sp; lia | lia])])).
      apply MU1. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE a lo rc sp; lia | lia]). }
    assert (SZC : shz0 psegsAS m9 (SP - 4096) 4096).
    { clear - SZ2 MU9 MU28 N512 SSE SSE2 FBK' SFE SFH FBLO FBHI FKLO FKHI CE LO B ATL ATU S47 SPR H512 FB0. unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.SM_STK in SZ2.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.shz0_munchA _ m8 m9); [| exact MU9|].
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.shz0_munchA _ m2 m8); [exact SZ2| exact MU28|].
        rewrite N512, SSE2. change (Z.of_nat 512) with 512. unfold W28. cbn [disjoint_from]. unfold hidSA in FBK'.
        repeat split; try exact I; (first [clear - B CE FB FBK' LO N512 S47 SFE SP SPE SSE SSE2 lo rc sp; lia | lia]).
      - rewrite N512, SSE2. change (Z.of_nat 512) with 512. cbn [disjoint_from]. repeat split; try exact I; (first [clear - B CE LO N512 SP SPE SSE SSE2 lo rc sp; lia | lia]). }
    assert (SZ9 : stk_shz0 psegsAS m9 SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK.
      replace (SP - (16 + 4096)) with (SP - 4112) by (first [clear - A AL0 EXL FB N2 N512 NS SP SPE VSb cap content ext rc sp; lia | lia]).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app psegsAS m9 (SP - 4112) 16 4096);
        [(first [clear - A AL0 B CAPB CE EXL FB FB0 LO N2 N512 NS SP SPE SPR SSE SSE2 VSb cap content ext lo rc sp; lia | lia])| lia| lia| clear - S8; Z.div_mod_to_equations; (first [clear - H H0 H4 S8 SP SPE q q0 r r0 sp; lia | lia])
        | clear - S8; Z.div_mod_to_equations; (first [clear - H H0 H4 S8 SP SPE q q0 r r0 sp; lia | lia])| (first [clear - A AL0 B CAPB EXL FB FB0 N2 N512 NS S47 SP SPE SPR SSE SSE2 VSb cap content ext rc sp; lia | lia])| exact SZA| replace (SP - 4112 + 16) with (SP - 4096) by (first [clear - A AL0 EXL FB N2 N512 NS SP SPE VSb cap content ext rc sp; lia | lia]); exact SZC]. }
     
    assert (EAE : SA_AE = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.paef_extend_entry) by (vm_compute; reflexivity).
    rewrite EAE.
    match goal with |- ExecF.evtF _ _ _ (MS (mkR ?ra ?sp ?gp ?tp _ _ _ ?r8 ?r9 _ _ _ _ _ _ _ _
                                                ?r18 ?r19 ?r20 ?r21 ?r22 ?r23 ?r24 ?r25 ?r26 ?r27 _ _ _ _) ?FF _ ?fc _ _ _) =>
      eapply (ExecF.evtF_cut _ _ (fun ms => exists n' ext',
                n' = zlength (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content))
                /\ (exists rest, length rest = (4096 - length (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)))%nat
                       /\ ext' = map (Z_to_bv 8) (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)) ++ rest)
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.A_aef_extend_post ra sp gp tp r8 r9 r18 r19 r20 r21 r22 r23
                  r24 r25 r26 r27 FF fc lo n' ext' m9 ms))
    end.
    { destruct (Z.ltb_spec Lc 3) as [LT3|GE3].
      -  
        eapply ExecF.evtF_mono.
        + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.A_aef_extend_null_spec RNG
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m9 lo el ext);
            try (rewrite MState.unsigned_lit by (first [clear - A AL0 B CAPB CE EXL FB FB0 LO N2 N512 NS S47 SP SPE SPR SSE SSE2 VSb cap content ext lo rc sp; lia | lia]));
            [exact STa9| clear - LO B; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK; (first [clear - B LO SP SPE lo sp; lia | lia])| clear - CE LO B ATL; (first [clear - CE SPE lo rc sp; lia | lia])| exact AEL9| exact AEX9| exact MI9
            | exact SZ9
            | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK;
              clear - ATL CE LO B S47 SPR H512; pose proof (shadow_belowSA SP (SP - (16 + 4096)) ltac:((first [clear - B CE LO S47 SP SPE lo rc sp; lia | lia])) ltac:((first [clear - B CE LO SP SPE lo rc sp; lia | lia]))); (first [clear - H SP SPE rc sp; lia | lia])
            | reflexivity
            | reflexivity
            | eapply ExecF.rng_sub; [exact RFRM| clear - LO B; (first [clear - SPE lo sp; lia | lia])| clear - B SPR; (first [clear - B SP SPE lo sp; lia | lia])]
            | exact RIMG].
        + intros ms H. exists 0, ext.
          assert (SE0 : sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) = []).
          { apply sched_ext_shortSA. pose proof (hdr_cfg_lenSA Lc content L0 L6) as HL. unfold zlength in HL. lia. }
          rewrite SE0. split; [reflexivity|]. split; [exists ext; split; [rewrite EXL; reflexivity| reflexivity]| exact H].
      -  
        (solve [
          assert (L6' : 6 + Lc <= Z.of_nat (length content)) by (((first [clear - A AL0 EXL FB L6 Lc N2 N512 NS SP SPE VSb cap content ext rc sp; lia | lia]) ));
          pose proof (sched_ext_hdrSA Lc content GE3 L6') as SE; set (n' := Z.min (Lc - 2) 4096);
          assert (N1 : 1 <= n' <= 4096) by (unfold n'; ((first [clear - A AL0 B CAPB CE EXL FB FB0 GE3 LO Lc N2 N512 NS SP SPE SPR SSE SSE2 VSb cap content ext lo rc sp; lia | lia]) ));
          assert (NL : n' <= Lc - 2) by (unfold n'; ((first [clear - A AL0 B CAPB CE EXL FB FB0 LO Lc N2 N512 NS SP SPE SPR SSE SSE2 VSb cap content ext lo rc sp; lia | lia]) ));
          assert (INB9 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A cap)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF))
            by ((right; apply in_or_app; left; exact (in_map _ LB _ INB) ));
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP9 INB9) as ABK9;
          destruct ABK9 as (_ & _ & _ & _ & ABS9 & _ & _ & (WLO & WHI & WL0 & WH0 & WLA & WHA & WRNG & _)); assert (SRC : bytes_at psegsAS m9 (A + 4)
                          (map (Z_to_bv 8) (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content))))
            by ((
                rewrite SE; assert (LEN8 : (4 + Z.to_nat n' <= length (map (Z_to_bv 8) content))%nat)
                  by (rewrite length_map;
                      first [(first [clear - A AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])
                            | unfold n'; lia
                            | apply (proj2 (Nat2Z.inj_le _ _)); rewrite Nat2Z.inj_add, Z2Nat.id by (unfold n'; lia); unfold n'; lia
                            ]);
                first [pose proof (bytes_at_subSA m8 A (map (Z_to_bv 8) content) 4 (Z.to_nat n') BA8 LEN8) as SB8
                      | pose proof (bytes_at_subSA _ _ _ 4 (Z.to_nat n') BA8 LEN8) as SB8
                      ];
                rewrite skipn_map, firstn_map in SB8; change (A + Z.of_nat 4) with (A + 4) in SB8; eapply bytes_at_eqonSA; [| exact SB8]; intros x Hx; rewrite length_map, length_firstn, length_skipn in Hx; assert (XB : A + 4 <= x < A + cap) by (first [time "ZPXB" (clear - Hx LC CAP8; (first [clear - A CAP8 Hx LC Lc cap content x; lia | lia])) | time "ZQXB" lia]); unfold hidSA in ABK; unfold Mem.wa; change (Z_to_bv 64 x) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x);
                apply MU9; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [time "ZP8" (clear - XB AL0 AHI ATU; (first [clear - A AHI AL0 XB cap rc x; lia | lia])) | time "ZQ8" lia]);
                cbn [outside]; repeat split; try exact I; ((first [time "ZP9" (clear - XB AHI CE LO B; (first [clear - A AHI B CE LO SP SPE XB cap lo rc sp x; lia | lia])) | time "ZQ9" lia]) )
              ));
          assert (SRCL : length (map (Z_to_bv 8) (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content)))
                         = Z.to_nat n')
            by ((rewrite length_map, SE, length_firstn, length_skipn; (first [time "ZP10" (clear - L6' GE3; unfold n'; (first [clear - GE3 L6' Lc content; lia | lia])) | time "ZQ10" lia]) ));
          assert (IMG8 : AddrAS.img_hi mod 8 = 0) by (vm_compute; reflexivity);
          assert (SIH8 : 8 * shadow_of AddrAS.img_hi <= AddrAS.img_hi + 8 * 2147450880) by ((vmleSA ));
          assert (EQIS9 : forall a, 2147450880 <= a < shadow_of AddrAS.img_hi -> m9 (Mem.wa a) = m (Mem.wa a))
            by ((
                clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SFK SSE FBK' FKB' S8 S16 SA32
                        MU1 AG2 MU28 MU9 SIH8 IMG8;
                intros a Ha; unfold Mem.wa; change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a);
                assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
                  by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - FB FB0 Ha SIH8 SP SPE a rc sp; lia | lia]));
                unfold hidSA in FBK', FKB';
                rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SIH8 SP SPE a lo rc sp; lia | lia])));
                rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' Ha L LO SFE SIH8 SP SPE SSE a lo rc sp; lia | lia])));
                rewrite (AG2 _ ltac:(rewrite U; eapply (dj_sm_imgshSA L SP a 1);
                                       [exact S16| exact IMGSH| (first [clear - FB FKLO L SP SPE rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FBLO FKB' L LO SP SPE SSE lo rc sp; lia | lia])
                                       | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ;
                                         destruct FKB' as [[K1 K2]|[K1 K2]]; [left|right]; (first [clear - FB K1 K2 L SP SPE rc sp; lia | lia])
                                       | (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' L LO SP SPE SSE lo rc sp; lia | lia])| (first [clear - B FB FB0 FBHI FBK' FBLO FKB' L S47 SP SPE SSE rc sp; lia | lia])| lia| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB SP SPE a rc sp; lia | lia])]));
                apply MU1; rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SIH8 SP SPE a lo rc sp; lia | lia])
              ));
          pose proof (wmono_trans psegsAS _ _ _ WM1 (wmono_trans psegsAS _ _ _ WM2 (wmono_trans psegsAS _ _ _ WM28 WM9))) as WM09;
          pose proof GSZ as (_ & GS & GW);
          pose proof GS as (_ & _ & _ & _ & _ & _ & _ & _ & GX & _); assert (XSZ : shz psegsAS m9 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT n')
            by ((
                lazymatch type of GX with
                | shz0 _ _ _ ?LEN =>
                    assert (GX9 : shz0 psegsAS m9 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT LEN)
                      by (eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS9| exact GX]);
                    assert (LEN4 : 4096 <= LEN) by vmleSA;
                    assert (XP0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT) by vmleSA;
                  assert (XLN : 1 <= n' <= LEN) by (first [clear - A AL0 B CAPB CE EXL FB FB0 L6' LC LEN4 LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia]);
                  exact (shz_of_shz0uSA m9 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT LEN n' XP0 XLN GX9)
                end
              ));
          assert (XW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m9 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT n')
            by ((
                assert (X1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4104 <= 2147450880) by vmleSA;
                assert (X2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096
                             <= 64 * ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 + 63) / 64)) by vmleSA;
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win; split; [(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng, SHB; (first [clear - A AL0 B CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS PAX PAX0 SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia]) )|];
                split; [((first [clear - A AL0 EXL FB Lc N1 N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia]) )|]; exists (64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64)),
                       (64 * ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 + 63) / 64)); split; [(vm_compute; reflexivity )|];
                split; [(vm_compute; reflexivity )|];
                split; [(vmleSA )|];
                split; [((first [clear - A AL0 B CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS PAX0 SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO X2 cap content ext lo n' rc sp; lia | lia]) )|]; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS;
                assert (XW1 : 0 <= A_DSLC_LO) by vmleSA; assert (XW2 : A_DSLC_LO <= 64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64)) by vmleSA;
                assert (XW3 : 0 < 64 * ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 + 63) / 64)
                                  - 64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64)) by vmleSA;
                assert (XW4 : 64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64)
                              + (64 * ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 + 63) / 64)
                                 - 64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64))
                              <= A_DSLC_LO + (A_DSLC_HI - A_DSLC_LO)) by vmleSA; assert (XW5 : A_DSLC_LO + (A_DSLC_HI - A_DSLC_LO) <= 2 ^ 60) by vmleSA; assert (SWm : shw psegsAS m (64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64))
                                (64 * ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 + 63) / 64)
                                 - 64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64)))
                  by (first [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)
                                      _ _ XW1 XW2 XW3 XW4 XW5 GW)
                            | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO));
                              [exact XW1| exact XW2| exact XW3| exact XW4| exact XW5| exact GW]
                            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub;
                              [| | | | | exact GW]; vmleSA
                            ]);
                first [unfold shw in SWm |- *; eapply wr_at_wmonoSA; [exact SWm| exact WM09]
                      | eapply wr_at_wmonoSA; [exact SWm| exact WM09]
                      ]
              ));
          eapply ExecF.evtF_mono;
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefXF.A_aef_extend_spec RNG
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m9 lo el ext
                      (map (Z_to_bv 8) (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content))) (A + 4) (Lc - 2));
            try (rewrite MState.unsigned_lit by (first [time "ZP28" (clear - SPR B SB0 SHA; (first [clear - A B SB0 SHA SP SPE SPR sp; lia | lia])) | time "ZQ28" lia])); [ (exact STa9 )
            | (clear - LO B; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK; (first [clear - B LO SP SPE lo sp; lia | lia]) )
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO; clear - CE ATL; (first [clear - CE lo rc; lia | lia]) )
            | ((first [clear - A AB AB47 AL0 B CAPB EXL FB FB0 L6' LC Lc N1 N2 N512 NS S47 SAB SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext n' rc sp; lia | lia]) )
            | (exact S16 )
            | (exact AEL9 )
            | (exact AEX9 )
            | (exact SRC )
            | (exact SRCL )
            | (unfold hidSA in ABK; (first [clear - A ABK AL0 EXL FB Lc N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia]) )
            | ((first [clear - A AHI AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia]) )
            | first [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK; unfold hidSA in ABK;
                     destruct ABK as [[K1 K2]|[K1 K2]]; [left|right]; lia
                   | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK, shadow_of, SHB; unfold hidSA in ABK;
                     rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                     destruct ABK as [[K1 K2]|[K1 K2]]; [left|right]; (first [time "ZPb12" (clear - K1 K2 CAPB B S47 H512 SPR AL0 LO CE ATL ATU AHI SB0 SHA SFH SFL; Z.div_mod_to_equations; (first [clear - A B CAPB CE H H0 K1 K2 LO Lc S47 SP SPE cap lo q r rc sp; lia | lia])) | time "ZQb12" (Z.div_mod_to_equations; lia)])]
            | (exact MI9 )
            | (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI); [exact HP| exact HP9| exact RTC]
                    )
            | (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP9) as AC;
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells in AC;
                     change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs in AC;
                     destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _);
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots; split; [exact G3| split; [exact G7| exact G4]]
                    )
            | (exact SZ9 )
            | (eapply (shz_of_blockSA m9 A cap); [exact A8| exact C8M| exact AL0| (first [clear - A AL0 EXL FB Lc N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia])| (first [clear - A AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])| (first [clear - A AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])| unfold hidSA in ABK; (first [clear - A AHI AL0 B CAPB CE EXL FB FB0 LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])| exact ABS9]
                    )
            | (eapply (asan_win_blkSA AI _ _ _ _ m9 p A cap); [exact HP9| exact INB9| (first [clear - A AL0 EXL FB Lc N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia])| (first [clear - A AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])| (first [clear - A AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])] )
            | (exact XSZ )
            | (exact XW )
            | (f_equal; cbv beta iota; (first [clear - A AL0 EXL FB Lc N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia]) )
            | (reflexivity )
            | ((first [clear - A AL0 EXL FB GE3 Lc N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia]) )
            | ((first [clear - A AHI AL0 CAPB EXL FB FB0 L6' LC Lc N1 N2 N512 NS SP SPE SPR SRCL VSb WHA WHI WLO cap content ext n' rc sp; lia | lia]) )
            | (exact RIMG )
            | (eapply ExecF.rng_sub; [exact RFRM| clear - LO B; (first [clear - SPE lo sp; lia | lia])| clear - B SPR; (first [clear - B SP SPE lo sp; lia | lia])] )
            | (eapply ExecF.rng_sub; [exact RBA| (first [clear - A AL0 EXL FB Lc N2 N512 NS SP SPE SRCL VSb WHI WLO cap content ext n' rc sp; lia | lia])| (first [clear - A AL0 B CAP8 CAPB CE EXL FB FB0 L6' LC LO Lc N1 N2 N512 NS SP SPE SPR SRCL SSE SSE2 VSb WHA WHI WLO cap content ext lo n' rc sp; lia | lia])] )
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact WRNG| |];
                     clear - WL0 WH0 WLA WHA N1 NL L6' LC AL0 A8;
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen;
                     rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; (first [clear - A A8 H H0 H10 H14 H15 H19 H20 H24 H29 H34 H39 H4 H5 H9 L6' LC Lc WH0 WHA WHI WL0 WLA WLO cap content q q0 q1 q2 q3 q4 q5 q6 q7 r r0 r1 r2 r3 r4 r5 r6 r7; lia | lia])
                    )
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact RSIMG| |];
                     assert (F1 : shadow_of AddrAS.img_lo
                                  <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT / 64)))
                       by vmleSA;
                     assert (F2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                                    (64 * ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 + 63) / 64)) <= shadow_of AddrAS.img_hi)
                       by vmleSA;
                     clear - F1 F2 N1;
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *;
                     rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; (first [clear - F1 F2 H H0 H10 H19 H20 H24 H25 H4 H5 H9 Lc q q0 q1 q2 q3 q4 r r0 r1 r3 r4; lia | lia])
                    ) ]
          | (intros ms H; exists n', (map (Z_to_bv 8) (sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content))
                                     ++ skipn (Z.to_nat n') ext);
                   split; [rewrite SE; unfold zlength; rewrite length_firstn, length_skipn; unfold n'; (first [time "ZP55" (clear - L6' GE3; (first [clear - GE3 L6' Lc content; lia | lia])) | time "ZQ55" lia])|];
                   split; [exists (skipn (Z.to_nat n') ext); split; [rewrite length_skipn, EXL, SE, length_firstn, length_skipn; unfold n'; (first [time "ZP56" (clear - L6' GE3; (first [clear - GE3 L6' Lc content; lia | lia])) | time "ZQ56" lia])| reflexivity]|];
                   exact H
                  ) ]]). }
    intros ms (n' & ext' & EN' & (rest & ERL & EEXT) & POST).
    destruct POST as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & m10 & -> & MU10 & WM10 & MI10
                      & STK10 & SZ10 & CEL10 & CEX10).
    rewrite (MState.ret_pc_even SA_T_AE_RA); [| unfold SA_T_AE_RA; lia| reflexivity].
     
    rewrite MState.unsigned_lit in MU10, STK10, SZ10 by (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LO Lc N2 N512 NS S47 SP SPE SPR SSE SSE2 VSb cap content ext lo rc rest sp; lia | lia]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK in MU10.
    replace (SP - (16 + 4096)) with (SP - 4112) in MU10 by (first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]).
    pose proof (shadow_belowSA SP SP ltac:((first [clear - A AB AB47 AL0 B CAPB CE ERL EXL FB FB0 LO Lc N2 N512 NS S47 SAB SP SPE SPR SSE SSE2 VSb cap content ext lo rc rest sp; lia | lia])) ltac:((first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LO Lc N2 N512 NS SP SPE SPR SSE SSE2 VSb cap content ext lo rc rest sp; lia | lia]))) as SHSP.
    

    assert (EQ9 : forall a, SP + 40 <= a < SP + 352 -> m10 (Mem.wa a) = m9 (Mem.wa a)).
    { clear - MU10 SHSP PAX PAB B CE LO ATL IMGHI S47 SPR H512. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      apply MU10. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - B CE Ha LO S47 SP SPE a lo rc sp; lia | lia]).
      cbn [outside]. repeat split; try exact I; (first [clear - B CE Ha LO PAB PAX SHSP SP SPE a lo rc sp; lia | lia]). }
    assert (EQ1 : forall a, SP + 40 <= a < SP + 352 -> outside (t5_wrSA SP) a -> m10 (Mem.wa a) = m1 (Mem.wa a)).
    { clear - EQ9 MU9 MU28 AG2 SFH FKLO FKHI FBLO FBHI B CE LO ATL ATU IMGHI S47 SPR H512 FB0. intros a Ha Ho. rewrite (EQ9 a Ha). unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE Ha LO S47 SP SPE a lo rc sp; lia | lia])).
      rewrite (MU9 _ ltac:(rewrite U; unfold t5_wrSA in Ho; exact Ho)).
      rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FBHI FKHI Ha L LO SFH SP SPE a lo rc sp; lia | lia]))).
      apply AG2. rewrite U. eapply (dj_sm_aboveSA L SP a 1);
        try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FKHI FKLO Ha L LO S47 SP SPE a lo rc sp; lia | lia]). }
     
    destruct (stk_split psegsAS m1 (SPE - 504) (SP + 40) (SP + 208) STm11 ltac:((first [clear - A AL0 B ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [_ STr].
    destruct (stk_split psegsAS m1 (SP + 40) (SP + 64) (SP + 208) STr ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [SR40 STr2]. clear STr.
    destruct (stk_split psegsAS m1 (SP + 64) (SP + 72) (SP + 208) STr2 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [_ STr3]. clear STr2.
    destruct (stk_split psegsAS m1 (SP + 72) (SP + 80) (SP + 208) STr3 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [SR72 STr4]. clear STr3.
    destruct (stk_split psegsAS m1 (SP + 80) (SP + 88) (SP + 208) STr4 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [_ STr5]. clear STr4.
    destruct (stk_split psegsAS m1 (SP + 88) (SP + 192) (SP + 208) STr5 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [SR88 STr6]. clear STr5.
    destruct (stk_split psegsAS m1 (SP + 192) (SP + 200) (SP + 208) STr6 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [_ SR200]. clear STr6.
    destruct (stk_split psegsAS m1 (SP + 224) (SP + 232) (SP + 376) STm3 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [_ STr7].
    destruct (stk_split psegsAS m1 (SP + 232) (SP + 352) (SP + 376) STr7 ltac:((first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]))) as [SR232 _]. clear STr7.
    destruct (stk_w8sSA m1 (SP + 40) 3 ltac:(replace (SP + 40 + 8 * Z.of_nat 3) with (SP + 64) by (first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]); exact SR40)) as (r40 & W40).
    destruct (stk_w8sSA m1 (SP + 72) 1 ltac:(replace (SP + 72 + 8 * Z.of_nat 1) with (SP + 80) by (first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]); exact SR72)) as (r72 & W72).
    destruct (stk_w8sSA m1 (SP + 88) 13 ltac:(replace (SP + 88 + 8 * Z.of_nat 13) with (SP + 192) by (first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]); exact SR88))
      as (r88 & W88).
    destruct (stk_w8sSA m1 (SP + 200) 1 ltac:(replace (SP + 200 + 8 * Z.of_nat 1) with (SP + 208) by (first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]); exact SR200))
      as (r200 & W200).
    destruct (stk_w8sSA m1 (SP + 232) 15 ltac:(replace (SP + 232 + 8 * Z.of_nat 15) with (SP + 352) by (first [clear - A AL0 ERL EXL FB Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia]); exact SR232))
      as (r232 & W232).
    cbn [w8sSA] in W40, W72, W88, W200, W232.
     
    eassert (V40 : rw_cells psegsAS m10 (SP + 40) _); [slot1SA EQ1 W40|].
    eassert (V72 : rw_cells psegsAS m10 (SP + 72) _); [slot1SA EQ1 W72|].
    eassert (V88 : rw_cells psegsAS m10 (SP + 88) _); [slot1SA EQ1 W88|].
    eassert (V200 : rw_cells psegsAS m10 (SP + 200) _); [slot1SA EQ1 W200|].
    eassert (V208 : rw_cells psegsAS m10 (SP + 208) _); [slot1SA EQ1 SL1|].
    eassert (V232 : rw_cells psegsAS m10 (SP + 232) _); [slot1SA EQ1 W232|].
    eassert (V64 : rw_cells psegsAS m10 (SP + 64) _); [slot5SA EQ9 SL64|].
    eassert (V80 : rw_cells psegsAS m10 (SP + 80) _); [slot5SA EQ9 SL80|].
    eassert (V192 : rw_cells psegsAS m10 (SP + 192) _); [slot5SA EQ9 SL192|].
    eassert (V224 : rw_cells psegsAS m10 (SP + 224) _); [slot5SA EQ9 SL224|].
     
    eassert (J9 : rw_cells psegsAS m10 (SP + 224) (_ ++ _)); [joinSA V224 V232|].
    eassert (J8 : rw_cells psegsAS m10 (SP + 208) (_ ++ _)); [joinSA V208 J9|].
    eassert (J7 : rw_cells psegsAS m10 (SP + 200) (_ ++ _)); [joinSA V200 J8|].
    eassert (J6 : rw_cells psegsAS m10 (SP + 192) (_ ++ _)); [joinSA V192 J7|].
    eassert (J5 : rw_cells psegsAS m10 (SP + 88) (_ ++ _)); [joinSA V88 J6|].
    eassert (J4 : rw_cells psegsAS m10 (SP + 80) (_ ++ _)); [joinSA V80 J5|].
    eassert (J3 : rw_cells psegsAS m10 (SP + 72) (_ ++ _)); [joinSA V72 J4|].
    eassert (J2 : rw_cells psegsAS m10 (SP + 64) (_ ++ _)); [joinSA V64 J3|].
    eassert (J1 : rw_cells psegsAS m10 (SP + 40) (_ ++ _)); [joinSA V40 J2|].
    cbn [app] in J1. clear J2 J3 J4 J5 J6 J7 J8 J9.
     
    pose proof DSL as (DA0 & DR0 & _).
    assert (DAA : rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]) by exact DA0.
    assert (DRR : rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 0)]) by exact DR0.
    assert (DAB : 0 <= AddrAS.d_dsl_alloc_armed /\ AddrAS.d_dsl_alloc_armed + 1 <= AddrAS.img_hi
                  /\ (AddrAS.d_dsl_alloc_armed + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 <= AddrAS.d_dsl_alloc_armed)
                  /\ (AddrAS.d_dsl_alloc_armed + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= AddrAS.d_dsl_alloc_armed)).
    { repeat split; try (apply Z.leb_le; vm_compute; reflexivity);
        first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]. }
    assert (DRB : 0 <= AddrAS.d_fa_ready /\ AddrAS.d_fa_ready + 1 <= AddrAS.img_hi
                  /\ (AddrAS.d_fa_ready + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 <= AddrAS.d_fa_ready)
                  /\ (AddrAS.d_fa_ready + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= AddrAS.d_fa_ready)).
    { repeat split; try (apply Z.leb_le; vm_compute; reflexivity);
        first [left; apply Z.leb_le; vm_compute; reflexivity| right; apply Z.leb_le; vm_compute; reflexivity]. }
    assert (SHL4 : 2147450880 <= shadow_of (SP - 4112)) by (clear - SSE B SPR H512 ATL CE LO; (first [clear - B CE LO SP SPE SSE lo rc sp; lia | lia])).
    assert (DA10 : rw_cells psegsAS m10 AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]).
    { clear - DAA DAB EQS MU10 SHL4 B CE LO ATL IMGHI IMGSH S47 SPR H512. eapply rw_cells_eqonSA; [| exact DAA]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. destruct DAB as (B0 & B1 & B2 & B3).
      rewrite <- (EQS a ltac:((first [clear - Ha SPE a rc sp; lia | lia]))). unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      apply MU10. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - Ha SPE a rc sp; lia | lia]).
      cbn [outside]. repeat split; try exact I; (first [clear - B B2 B3 CE Ha LO SHL4 SP SPE a lo rc sp; lia | lia]). }
    assert (DR10 : rw_cells psegsAS m10 AddrAS.d_fa_ready [C1 (Z_to_bv 8 0)]).
    { clear - DRR DRB EQS MU10 SHL4 B CE LO ATL IMGHI IMGSH S47 SPR H512. eapply rw_cells_eqonSA; [| exact DRR]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. destruct DRB as (B0 & B1 & B2 & B3).
      rewrite <- (EQS a ltac:((first [clear - Ha SPE a rc sp; lia | lia]))). unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      apply MU10. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - Ha SPE a rc sp; lia | lia]).
      cbn [outside]. repeat split; try exact I; (first [clear - B B2 B3 CE Ha LO SHL4 SP SPE a lo rc sp; lia | lia]). }
     
    assert (XB : 0 <= (if Lc =? 0 then 0 else bv_unsigned (nth 2 (map (Z_to_bv 8) content) (Z_to_bv 8 0))) < 256).
    { destruct (Lc =? 0); [lia|].
      pose proof (bv_unsigned_in_range 8 (nth 2 (map (Z_to_bv 8) content) (Z_to_bv 8 0))) as R.
      unfold bv_modulus in R. cbn in R. lia. }
     
    subst s4'.
    eapply (SA_tr_T6 RNG _ SP FB _ Lc);
      [exact XB| clear - IMGHI ATL CE LO B; (first [clear - B CE LO SP SPE lo rc sp; lia | lia])| clear - B S47; (first [clear - B S47 SP SPE sp; lia | lia])| eapply ExecF.rng_sub; [exact RFRM| clear - LO B; (first [clear - B LO SP SPE lo sp; lia | lia])| clear - B SPR; (first [clear - B SP SPE lo sp; lia | lia])]
      | exact J1| exact DA10| exact DR10| exact MI10| exact RIMG| ].
    intros m11 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 SLT ARM FAR MU11 WM11 MI11.
     
    unfold t6_wrSA in MU11.
    destruct DAB as (DA0' & DA1' & DA2' & DA3'). destruct DRB as (DR0' & DR1' & DR2' & DR3').
    hideSA DA2'. hideSA DA3'. hideSA DR2'. hideSA DR3'.
    assert (SSP : shadow_of SP = shadow_of (SP - 4112) + 514).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - S8. Z.div_mod_to_equations. lia. }
    assert (SSPE1 : 8 * shadow_of SPE <= SPE + 8 * 2147450880).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - SPR. Z.div_mod_to_equations. lia. }
    assert (SSPE2 : 8 * shadow_of (SPE - 1) <= SPE - 1 + 8 * 2147450880).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - SPR H512. Z.div_mod_to_equations. lia. }
    assert (SFS : shadow_of FB + 256 <= shadow_of (SP - 4112)) by (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 FBHI FKHI L LO Lc N2 N512 NS SFE SP SPE SPR SSE SSP VSb cap content ext lo rc rest sp; lia | lia]).
    assert (FBA : AddrAS.img_hi <= FB) by (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 FBLO FKLO L LO Lc N2 N512 NS SFE SP SPE SPR SSE SSP VSb VSc cap content ext lo rc rest sp; lia | lia]).
     
    assert (EQFR : forall a, SP <= a < SPE -> ~ (SP + 40 <= a < SP + 352) -> ~ (SP + 376 <= a < SP + 384) ->
                   m11 (Mem.wa a) = m1 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha H1 H2. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 H1 H2 Ha LO S47 SP SPE a lo rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 H1 Ha LO SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 H1 Ha LO PAB PAX SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - FB H1 SP SPE a rc sp; lia | lia]))).
      rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI H1 H2 Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      apply AG2. rewrite U. eapply (dj_sm_aboveSA L SP a 1);
        try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FKHI FKLO H2 Ha L LO S47 SP SPE SSE SSP a lo rc sp; lia | lia]). }
     
    assert (EQ376 : forall a, SP + 376 <= a < SP + 384 -> m11 (Mem.wa a) = m3 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 Ha LO S47 SP SPE a lo rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO PAB PAX SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - FB Ha SP SPE a rc sp; lia | lia]))).
      rewrite (MU8 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU7 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU6 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU5 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      apply MU4. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]). }
     
    assert (EQFK : forall a, FB <= a < FB + 2048 -> m11 (Mem.wa a) = m3 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SP SPE SSE SSP a lo rc sp; lia | lia])).
      unfold hidSA in FBK'.
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FBK' FKHI Ha L LO PAB PAX S47 SP SPE SSE SSE2 SSP a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU8 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBK' Ha LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU7 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBK' Ha LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU6 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBK' Ha LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU5 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBK' Ha LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      apply MU4. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 FBK' Ha LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]). }
    assert (EQFK2 : forall a, FB + 24 <= a < FB + 2048 -> m11 (Mem.wa a) = m2 (Mem.wa a)).
    { intros a Ha. rewrite (EQFK a ltac:((first [clear - A AL0 ERL EXL FB Ha Lc N2 N512 NS SP SPE VSb a cap content ext rc rest sp; lia | lia]))). unfold Mem.wa.
      change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      apply MU3. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 FBA FBHI FKHI Ha L LO Lc N2 N512 NS SP SPE SPR SSE SSP VSb a cap content ext lo rc rest sp; lia | lia]).
      cbn [outside]. repeat split; try exact I; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 FBHI FKHI Ha L LO Lc N2 N512 NS SP SPE SPR SSE SSP VSb a cap content ext lo rc rest sp; lia | lia]). }
     
    assert (EQSH4 : forall a, shadow_of FB <= a < shadow_of FB + 4 -> m11 (Mem.wa a) = m4 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO PAB PAX SFE SP SPE SSE SSE2 SSP a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      rewrite (MU8 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - FB Ha SP SPE a rc sp; lia | lia]))).
      rewrite (MU7 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - FB Ha SP SPE a rc sp; lia | lia]))).
      rewrite (MU6 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - FB Ha SP SPE a rc sp; lia | lia]))).
      apply MU5. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - FB Ha SP SPE a rc sp; lia | lia]). }
    assert (EQSH81 : forall a, shadow_of FB + 4 <= a < shadow_of FB + 85 -> m11 (Mem.wa a) = m8 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO PAB PAX SFE SP SPE SSE SSE2 SSP a lo rc sp; lia | lia]))).
      apply MU9. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]). }
    assert (EQSHT : forall a, shadow_of FB + 85 <= a < shadow_of FB + 140 -> m11 (Mem.wa a) = m7 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FKHI Ha L LO PAB PAX SFE SP SPE SSE SSE2 SSP a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE a lo rc sp; lia | lia]))).
      apply MU8. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - FB Ha SP SPE a rc sp; lia | lia]). }
     
    assert (EQSHF : forall a, shadow_of SP <= a < shadow_of (SPE - 1) + 1 -> m11 (Mem.wa a) = m (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 Ha LO S47 SP SPE SSE SSP SSPE2 a lo rc sp; lia | lia])).
      unfold hidSA in FBK'.
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE SSP SSPE2 a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO PAB PAX SP SPE SSE SSP SSPE2 a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSPE2 a lo rc sp; lia | lia]))).
      rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBK' Ha LO S47 SFE SP SPE SSE SSP SSPE2 a lo rc sp; lia | lia]))).
      rewrite (AG2 _ ltac:(rewrite U; unfold hidSA in FKB';
                             eapply (dj_sm_shframeSA L SP SPE a 1);
                             [exact S16| (first [clear - FB FKLO L SP SPE rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FBLO FKB' L LO SP SPE SSE SSP lo rc sp; lia | lia])
                             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ;
                               destruct FKB' as [[K1 K2]|[K1 K2]]; [left|right]; (first [clear - FB K1 K2 L SP SPE rc sp; lia | lia])
                             | (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' L LO SP SPE SSE SSP lo rc sp; lia | lia])| (first [clear - B FB SP SPE rc sp; lia | lia])| (first [clear - FB S47 SP SPE rc sp; lia | lia])| lia| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB SP SPE a rc sp; lia | lia])])).
      apply MU1. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSPE2 a lo rc sp; lia | lia]). }
     
    assert (EQST : forall a, 0 <= a < AddrAS.img_hi ->
                   ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096) ->
                   ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24) ->
                   a <> AddrAS.d_dsl_alloc_armed -> a <> AddrAS.d_fa_ready -> m11 (Mem.wa a) = m (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11 EQS. intros a Ha N1 N2 N3 N4. rewrite <- (EQS a Ha). unfold Mem.wa.
      change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - FB Ha SP SPE a rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO N3 N4 PAB PAX SP SPE a lo rc sp; lia | lia]))).
      apply MU10. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO N1 N2 N3 N4 PAB PAX SP SPE SSE a lo rc sp; lia | lia]). }
     
    assert (EQHI : forall a, SPE <= a < 2 ^ 47 -> m11 (Mem.wa a) = m (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - CE FB FB0 Ha LO SP SPE a lo rc sp; lia | lia])).
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO PAB PAX SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FKHI Ha L LO SFE SP SPE SSE SSP a lo rc sp; lia | lia]))).
      rewrite (AG2 _ ltac:(rewrite U; eapply (dj_sm_aboveSA L SP a 1);
                             try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FKHI FKLO Ha L LO SP SPE SSE SSP a lo rc sp; lia | lia]))).
      apply MU1. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE SSP a lo rc sp; lia | lia]). }
     
    assert (EQHP : forall a, A <= a < A + cap -> m11 (Mem.wa a) = m8 (Mem.wa a)).
    { clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SSPE1 SSPE2 SFS FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' FBK' FKB' S8 S16 SA32 ABK AHI AL0 MU1 AG2 MU3 MU4 MU5 MU6 MU7 MU8 MU28 MU9 MU10 MU11. intros a Ha. unfold Mem.wa. change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a).
      assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - A AHI AL0 B CE FB FB0 Ha LO SP SPE SSE SSP a cap lo rc sp; lia | lia])).
      unfold hidSA in ABK.
      rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - A ABK AHI B CE FB FB0 Ha LO SP SPE SSE SSP a cap lo rc sp; lia | lia]))).
      rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - A ABK AHI B CE FB FB0 Ha LO PAB PAX S47 SP SPE SSE SSE2 SSP a cap lo rc sp; lia | lia]))).
      apply MU9. rewrite U. cbn [outside]. repeat split; try exact I; (first [clear - A AHI B CE FB FB0 Ha LO SP SPE SSE SSP a cap lo rc sp; lia | lia]). }
     
    pose proof (wmono_trans psegsAS _ _ _ WM1 (wmono_trans psegsAS _ _ _ WM2 (wmono_trans psegsAS _ _ _ WM28
                  (wmono_trans psegsAS _ _ _ WM9 (wmono_trans psegsAS _ _ _ WM10 WM11))))) as WMT.
     
     
    assert (KASk : astr_okSA m -> astr_okSA m11).
    { unfold astr_okSA. intros (sak & SAk & OKk). exists sak. split; [stat_xportSA EQST SAk| exact OKk]. }
     
    assert (KODRk : odr4_keepSA m m11).
    { intros ak _ INk. split; [| intros WVk; exact (WMT _ WVk)].
      cbn [In] in INk. destruct INk as [<-|[<-|[<-|[<-|[]]]]].
      all: lazymatch goal with
           | |- _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa ?X) = _ =>
               destruct (stat_okbSA_ok X 1 ltac:(vm_compute; reflexivity) X (conj (Z.le_refl X) (Z.lt_succ_diag_r X)))
                 as (KOa & KOb & KOc & KOd & KOe);
               exact (EQST X KOa KOb KOc KOd KOe)
           end. }
     
    assert (KIMGk : imgsh_keepSA m m11).
    { intros Aik nik Wk _ _. eapply wr_at_wmonoSA; [exact Wk| exact WMT]. }
     
    apply ExecF.evtF_done.
    lazymatch type of SLT with
    | rw_cells _ _ _ (t6_slotsSA _ _ _ _ _ _ _ _ _ _ ?q320) => set (Q320 := q320) in SLT
    end.
    set (X0 := if Lc =? 0 then 0 else bv_unsigned (nth 2 (map (Z_to_bv 8) content) (Z_to_bv 8 0))) in *.
     
    assert (LEN6 : (6 <= length content)%nat) by (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 L0 L6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VSb cap content ext lo rc rest sp; lia | lia]).
    assert (C0E : X0 = nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0).
    { rewrite (hdr_c0SA Lc content L0 L6). unfold X0. destruct (Lc =? 0); [reflexivity|].
      apply bvu_nthSA; [exact FBC| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia])]. }
    pose proof (v_shadowSA FB ltac:((first [clear - A AL0 ERL EXL FB FB0 LEN6 Lc N2 N512 NS SP SPE VSb cap content ext rc rest sp; lia | lia])) FB64) as (VS1 & VS2 & VS3).
    exists FB, (Z_to_bv 64 SA_T_AE_RA), f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, (Z_to_bv 64 X0), f10, f11, f12, f13, e14, FR, fc, m11,
      (SACONST X0 (A + 2) Lc (A + 6 + Lc) (zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content))
         (seed_ofSA (nth 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0))),
      (PSLSA 0 (bv_unsigned Q320)).
    cbv zeta.
    

    assert (DSLC1 : A_DSLC_LO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 <= A_DSLC_HI)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (DSLC2 : A_DSLC_LO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= A_DSLC_HI)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (DSLC3 : A_DSLC_LO <= AddrAS.d_dsl_alloc_armed /\ AddrAS.d_dsl_alloc_armed + 1 <= A_DSLC_HI)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    assert (DSLC4 : A_DSLC_LO <= AddrAS.d_fa_ready /\ AddrAS.d_fa_ready + 1 <= A_DSLC_HI)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    pose proof ACI as (iv & IV & IV1 & IV2).
    assert (HP10 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m10).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP9| exact MU10| exact WM10|].
      apply Forall_cons; [left; left; cbn [fst snd]; split; clear - CE LO B ATL ATU S47; (first [clear - B CE LO S47 SP SPE lo rc sp; lia | lia])|].
      apply Forall_cons; [right; right; left; cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                          split; clear - SSE SSP CE LO B ATL ATU S47; (first [clear - B CE LO S47 SP SPE SSE SSP lo rc sp; lia | lia])|].
      apply Forall_cons; [left; right; left; exists iv; split; [exact IV| cbn [fst snd]; (first [clear - A AL0 B CAPB CE DSLC1 ERL EXL FB FB0 IV1 IV2 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS2 VSb cap content ext iv lo rc rest sp; lia | lia])]|].
      apply Forall_cons; [left; right; left; exists iv; split; [exact IV| cbn [fst snd]; (first [clear - A AL0 B CAPB CE DSLC2 ERL EXL FB FB0 IV1 IV2 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS2 VSb cap content ext iv lo rc rest sp; lia | lia])]|].
      apply Forall_nil. }
    assert (HP11 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF) m11).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP10| exact MU11| exact WM11|].
      try unfold t6_wrSA.
      apply Forall_cons; [left; left; cbn [fst snd]; split; clear - CE LO B ATL ATU S47; (first [clear - B CE LO S47 SP SPE lo rc sp; lia | lia])|].
      apply Forall_cons; [left; right; left; exists iv; split; [exact IV| cbn [fst snd]; (first [clear - A AL0 B CAPB CE DSLC3 DSLC4 ERL EXL FB FB0 IV1 IV2 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS2 VSb cap content ext iv lo rc rest sp; lia | lia])]|].
      apply Forall_cons; [left; right; left; exists iv; split; [exact IV| cbn [fst snd]; (first [clear - A AL0 B CAPB CE DSLC3 DSLC4 ERL EXL FB FB0 IV1 IV2 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS2 VSb cap content ext iv lo rc rest sp; lia | lia])]|].
      apply Forall_nil. }
    assert (IH0 : 0 <= AddrAS.img_hi) by vmleSA.
    split.
    {  
      unfold hregsSA, lregsSA, V_A, SA_V_OFF. cbn [ac_sp ac_s1 ac_fr ac_gp pk_cfg_len].
      rewrite TP, (MState.Z_to_bv_bv_unsigned gp).
      replace (FB + 32 + 576) with (FB + 608) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]). replace (FB + 32 + 192) with (FB + 224) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]). reflexivity. }
    split; [exact FRM|].
    split.
    {  
      unfold RepHeadSA, V_A, SA_V_OFF, SA_V_SIZE. cbn [ac_fr ac_L ac_lb ac_fk].
      split.
      {  
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FREST.
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m2 (FB + 24) [CB 2016 junk] _))
          in FREST.
        destruct FREST as [FJ _].
        change 2016%nat with (8 + 2008)%nat in FJ. destruct (cb_splitSA _ _ _ _ _ FJ) as [_ FJR].
        change 2008%nat with (648 + 1360)%nat in FJR. destruct (cb_splitSA _ _ _ _ _ FJR) as [FJV _].
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in FJV.
        eexists. split.
        - replace (FB + 32) with (FB + 24 + 8) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
          eapply rw_cells_eqonSA; [| exact FJV]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK2. clear - Ha; (first [clear - FB Ha a; lia | lia]).
        - reflexivity. }
      split.
      {  
        unfold shz0, u8ro. rewrite VS1, VS2.
        pose proof (filled_bytesSA m8 (shadow_of FB + 4) 81 _ ltac:((first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SFL SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])) ltac:(lia) ltac:((first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SFK SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])) FIL8) as FB8.
        change (Z.to_nat 81) with 81%nat in FB8.
        eapply bytes_at_eqonSA; [| exact FB8]. intros a Ha. rewrite repeat_length in Ha.
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQSH81. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
      split.
      {  
        pose proof DSL as (_ & _ & DI & DS1 & DS2 & DS3 & DS4).
        unfold statics0SA. split; [exists 0; split; [lia| exact ARM]|]. split; [exact FAR|].
        split; [stat_xportSA EQST DI|]. split; [stat_xportSA EQST DS1|]. split; [stat_xportSA EQST DS2|].
        split; [stat_xportSA EQST DS3| stat_xportSA EQST DS4]. }
      split.
      {  
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm AI); [| exact HP11].
        rewrite app_assoc.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) FB
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC))
          with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048).
        apply Stdlib.Sorting.Permutation.Permutation_cons_append. }
      split.
      {  
        lazymatch goal with |- BaseSA _ _ ?D _ _ => set (DD := D) end.
        assert (DCFG : d_cfg DD = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) by reflexivity.
        assert (DPRG : d_prog DD = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content) by reflexivity.
        assert (DS32 : d_sched32 DD = bitmap) by reflexivity.
        assert (DALN : d_alloc_n DD = 0) by reflexivity.
        assert (DERR : zt_errno (d_t DD) = bv_unsigned errv) by reflexivity.
        assert (DSYS : zt_sys (d_t DD) = SysState.sys_zero) by reflexivity.
         
        assert (SIH8 : 8 * shadow_of AddrAS.img_hi <= AddrAS.img_hi + 8 * 2147450880).
        { (vmleSA ). }
        assert (IMG8 : AddrAS.img_hi mod 8 = 0).
        { (solve [vm_compute; reflexivity] ). }
        assert (SSL : 8 * shadow_of (SP - 131072) = SP - 131072 + 8 * 2147450880).
        { (solve [clear - S8; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        Z.div_mod_to_equations; (first [clear - H H0 H4 S8 SP SPE q q0 r r0 sp; lia | lia])] ). }
        assert (NSL : shadow_of (SP - 131072) + Z.of_nat (nshz (SP - 131072) 126960) = shadow_of (SP - 4112)).
        { (solve [clear - S8; unfold nshz, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        rewrite Z2Nat.id by (Z.div_mod_to_equations; (first [clear - H H0 H4 H5 SP SPE q q0 r r0 sp; lia | lia])); Z.div_mod_to_equations; (first [clear - H10 H14 H4 H5 H9 S8 SP SPE q q0 q1 q2 r0 r1 r2 sp; lia | lia])]
                ). }
        assert (N514 : Z.of_nat (nshz (SP - 4112) 4112) = 514).
        { (solve [clear - S8; unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        rewrite Z2Nat.id by (Z.div_mod_to_equations; (first [clear - H H0 H4 H5 SP SPE q q0 r r0 sp; lia | lia])); Z.div_mod_to_equations; (first [clear - H H0 H4 H5 H9 S8 SP SPE q q0 q1 r r0 r1 sp; lia | lia])]
                ). }
         
        assert (EQ10S : forall a, lo <= a < SP -> m11 (Mem.wa a) = m10 (Mem.wa a)).
        { (solve [
            clear - MU11 DA0' DA1' DR0' DR1' IMGHI IMGSH IMA FKLO FKHI CE LO B ATL S47 SPR H512;
            intros a Ha; unfold Mem.wa; change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a);
            apply MU11; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - B CE Ha S47 SP SPE a lo rc sp; lia | lia]);
            cbn [outside]; repeat split; try exact I; (first [clear - CE Ha SP SPE a lo rc sp; lia | lia])]
          ). }
        assert (EQ10H : forall a, shadow_of (SP - 4112) <= a < shadow_of SP + 1 -> m11 (Mem.wa a) = m10 (Mem.wa a)).
        { (solve [
            clear - MU11 DA0' DA1' DR0' DR1' IMGHI IMGSH SSE SSP SHSP CE LO B ATL S47 SPR H512;
            intros a Ha; unfold Mem.wa; change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a);
            apply MU11; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - B CE Ha LO S47 SP SPE SSE SSP a lo rc sp; lia | lia]);
            cbn [outside]; repeat split; try exact I; (first [clear - B CE Ha LO SP SPE SSE SSP a lo rc sp; lia | lia])]
          ). }
        assert (EQAE : forall a, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24
                                  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096) ->
                                 m11 (Mem.wa a) = m10 (Mem.wa a)).
        { (solve [
            clear - MU11 PAB PAB0 PAX PAX0 DA0' DA1' DA2' DA3' DR0' DR1' DR2' DR3' IMGHI IMGSH IMA FKLO FKHI CE LO B ATL S47 SPR H512;
            intros a Ha; unfold hidSA in DA2', DA3', DR2', DR3'; unfold Mem.wa;
            change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a);
            apply MU11; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by (first [clear - DA2' DA3' DR2' DR3' Ha PAB PAB0 PAX PAX0 SPE a rc sp; lia | lia]);
            cbn [outside]; repeat split; try exact I; (first [clear - B CE DA2' DA3' DR2' DR3' Ha LO PAB PAX SP SPE a lo rc sp; lia | lia])]
          ). }
         
        assert (EQIS : forall a, 2147450880 <= a < shadow_of AddrAS.img_hi -> m11 (Mem.wa a) = m (Mem.wa a)).
        { (solve [
            clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SFK SSE SSE2 SSP SFS FBA SHSP
                    PAB PAB0 PAX PAX0 DA0' DA1' DR0' DR1' FBK' FKB' S8 S16 SA32 MU1 AG2 MU28 MU9 MU10 MU11 SIH8 IMG8 IH0;
            intros a Ha; unfold Mem.wa; change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a);
            assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
              by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - FB FB0 Ha IH0 SIH8 SP SPE a rc sp; lia | lia]));
            unfold hidSA in FBK', FKB';
            rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha IH0 LO SIH8 SP SPE a lo rc sp; lia | lia])));
            rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' Ha IH0 L LO PAB PAX SIH8 SP SPE SSE SSP a lo rc sp; lia | lia])));
            rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha IH0 LO SIH8 SP SPE a lo rc sp; lia | lia])));
            rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBA FBHI FBK' FBLO FKB' Ha IH0 L LO SFE SIH8 SP SPE SSE SSP a lo rc sp; lia | lia])));
            rewrite (AG2 _ ltac:(rewrite U; eapply (dj_sm_imgshSA L SP a 1);
                                   [exact S16| exact IMGSH| (first [clear - FB FKLO IH0 L SP SPE rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FBLO FKB' IH0 L LO SP SPE SSE SSP lo rc sp; lia | lia])
                                   | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ;
                                     destruct FKB' as [[K1 K2]|[K1 K2]]; [left|right]; (first [clear - FB IH0 K1 K2 L SP SPE rc sp; lia | lia])
                                   | (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' IH0 L LO SP SPE SSE SSP lo rc sp; lia | lia])| (first [clear - B FB FB0 FBHI FBK' FBLO FKB' IH0 L S47 SP SPE SSE SSP rc sp; lia | lia])| lia| (first [clear - FB Ha IH0 SP SPE a rc sp; lia | lia])| (first [clear - FB Ha IH0 SP SPE a rc sp; lia | lia])| (first [clear - FB IH0 SP SPE a rc sp; lia | lia])]));
            apply MU1; rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha IH0 LO SIH8 SP SPE a lo rc sp; lia | lia])]
          ). }
        assert (EQSL : forall a, shadow_of (SP - 131072) <= a < shadow_of (SP - 4112) -> m11 (Mem.wa a) = m (Mem.wa a)).
        { (solve [
            clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SSE SSE2 SSP SFS FBA SHSP
                    PAB PAB0 PAX PAX0 DA0' DA1' DR0' DR1' FBK' FKB' S8 S16 SA32 MU1 AG2 MU28 MU9 MU10 MU11 SSL IH0 SFK;
            intros a Ha; unfold Mem.wa; change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a);
            assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw a) = a)
              by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 Ha LO S47 SP SPE SSE SSL a lo rc sp; lia | lia]));
            unfold hidSA in FBK', FKB';
            rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE SSL a lo rc sp; lia | lia])));
            rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO PAB PAX SP SPE SSE SSL a lo rc sp; lia | lia])));
            rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE a lo rc sp; lia | lia])));
            rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' Ha L LO S47 SFE SP SPE SSE SSL a lo rc sp; lia | lia])));
            rewrite (AG2 _ ltac:(rewrite U; eapply (dj_sm_stkshSA L SP a 1);
                                   [exact S16| (first [clear - FB FKLO L SP SPE rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FBLO FKB' L LO SP SPE SSL lo rc sp; lia | lia])
                                   | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ;
                                     destruct FKB' as [[K1 K2]|[K1 K2]]; [left|right]; (first [clear - FB K1 K2 L SP SPE rc sp; lia | lia])
                                   | (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' L LO SP SPE SSL lo rc sp; lia | lia])| (first [clear - B FB FB0 FBHI FBK' FBLO FKB' L S47 SP SPE SSL rc sp; lia | lia])| lia| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB Ha SP SPE a rc sp; lia | lia])| (first [clear - FB SP SPE a rc sp; lia | lia])]));
            apply MU1; rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Ha LO SP SPE SSE a lo rc sp; lia | lia])]
          ). }
        

        assert (MUW : munch [(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096);
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 16, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24);
                             (AddrAS.d_dsl_alloc_armed, AddrAS.d_dsl_alloc_armed + 1); (AddrAS.d_fa_ready, AddrAS.d_fa_ready + 1);
                             (0, AddrAS.img_lo); (AddrAS.img_hi, 2147450880); (shadow_of AddrAS.img_hi, 2 ^ 64)] m m11).
        { (solve [
            intros x Hx; cbn [outside] in Hx; destruct Hx as (MW1 & MW2 & MW3 & MW4 & MW5 & MW6 & MW7 & _);
            change (2 ^ 64) with 18446744073709551616 in MW7;
            pose proof (bv_unsigned_in_range 64 x) as XR; unfold bv_modulus in XR; cbn in XR;
            rewrite <- (MState.Z_to_bv_bv_unsigned x); change (Z_to_bv 64 (bv_unsigned x)) with (Mem.wa (bv_unsigned x));
            destruct (Z_lt_le_dec (bv_unsigned x) AddrAS.img_hi) as [L1|L1];
            [apply EQST; [(first [clear - A AL0 ERL EXL FB IH0 L1 LEN6 Lc MW3 MW4 MW5 MW6 N2 N512 NS SP SPE VS2 VSb XR cap content ext rc rest sp x; lia | lia])| exact MW1| exact MW2| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 IH0 LEN6 LO Lc MW3 N2 N512 NS NSL SP SPE SPR SSE SSL VS2 VSb XR cap content ext lo rc rest sp x; lia | lia])| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 IH0 LEN6 LO Lc MW3 MW4 N2 N512 NS NSL SP SPE SPR SSE SSL VS2 VSb XR cap content ext lo rc rest sp x; lia | lia])] | apply EQIS; (first [clear - A AL0 ERL EXL FB IH0 L1 LEN6 Lc MW3 MW4 MW6 MW7 N2 N512 NS SP SPE VS2 VSb XR cap content ext rc rest sp x; lia | lia])]]
          ). }
        unfold BaseSA. cbn [ac_pay ac_cfg ac_buf ac_lo ac_sp ac_ab ab3_addr ab3_size fst snd].
        split.
        { (solve [
            unfold aef_cells; rewrite DS32, DALN, DCFG;
            split; [stat_xportSA EQST AEB1|];
            split; [stat_xportSA EQST AEB2|];
            split; [rewrite EN' in CEL10; eapply rw_cells_eqonSA; [| exact CEL10]; intros aa Haa;
                    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Haa; apply EQAE; (first [clear - A AL0 ERL EXL FB Haa IH0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb aa cap content ext rc rest sp; lia | lia])|];
            exists rest; split; [exact ERL|]; rewrite EEXT in CEX10; eapply rw_cells_eqonSA; [| exact CEX10]; intros aa Haa;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Haa; apply EQAE; (first [clear - A AL0 ERL EXL FB Haa IH0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb aa cap content ext rc rest sp; lia | lia])]
          ). }
        split.
        { (solve [
            pose proof SO as (zsf & zsmode & zstl & zsbb & ZSO1 & ZSO2 & ZSO3 & ZSO4 & ZSO5 & ZSO6);
            exists zsf, zsmode, zstl, zsbb;
            split; [stat_xportSA EQST ZSO1|]; split; [exact ZSO2|]; split; [stat_xportSA EQST ZSO3|];
            split; [exact ZSO4|]; split; [exact ZSO5| exact ZSO6]]
          ). }
        split.
        { (solve [
            rewrite DPRG; unfold to_bytes, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload;
            pose proof (bytes_at_skipnSA m8 A _ (Z.to_nat (6 + Lc)) BA8 ltac:(rewrite length_map; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 IH0 L0 L6 LEN6 LO Lc N2 N512 NS SP SPE SPR SSL VS2 VSb cap content ext lo rc rest sp; lia | lia]))) as PY8;
            rewrite skipn_map in PY8; replace (A + Z.of_nat (Z.to_nat (6 + Lc))) with (A + 6 + Lc) in PY8 by (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 IH0 L0 LEN6 LO Lc N2 N512 NS NSL SP SPE SPR SSE SSL VS2 VSb cap content ext lo rc rest sp; lia | lia]);
            eapply bytes_at_eqonSA; [| exact PY8]; intros aa Haa; rewrite length_map, length_skipn in Haa; apply EQHP; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 Haa IH0 L0 LC LEN6 LO Lc N2 N512 NS SP SPE SPR SSL VS2 VSb aa cap content ext lo rc rest sp; lia | lia])]
          ). }
        split.
        { (solve [
            rewrite DCFG; unfold to_bytes, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config;
            pose proof (bytes_at_subSA m8 A _ 2 (Z.to_nat Lc) BA8 ltac:(rewrite length_map; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 IH0 L6 LEN6 LO Lc N2 N512 NS SP SPE SPR SSL VS2 VSb cap content ext lo rc rest sp; lia | lia]))) as CG8;
            rewrite skipn_map, firstn_map in CG8; change (A + Z.of_nat 2) with (A + 2) in CG8;
            eapply bytes_at_eqonSA; [| exact CG8]; intros aa Haa; rewrite length_map, length_firstn, length_skipn in Haa;
            apply EQHP; (first [clear - A AL0 B CAP8 CAPB CE ERL EXL FB FB0 Haa IH0 L6 LC LEN6 LO Lc N2 N512 NS SP SPE SPR SSL VS2 VSb aa cap content ext lo rc rest sp; lia | lia])]
          ). }
        split; [(solve [(first [clear - A AL0 ERL EXL FB IH0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])] )|].
        split.
        { (solve [rewrite DCFG; pose proof (hdr_cfg_lenSA Lc content L0 L6) as HCL; (first [clear - A AL0 ERL EXL FB HCL IH0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])] ). }
        split.
        { (solve [rewrite DPRG; pose proof (hdr_pay_lenSA Lc content L0 L6) as HPL; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 HPL IH0 LC LEN6 LO Lc N2 N512 NS SP SPE SPR SSL VS2 VSb cap content ext lo rc rest sp; lia | lia])] ). }
        split.
        { (solve [rewrite DERR, (MState.Z_to_bv_bv_unsigned errv); stat_xportSA EQST ERR] ). }
        split.
        { (solve [pose proof TRC as (_ & _ & (AS1 & AS2) & _); split; [stat_xportSA EQST AS1| stat_xportSA EQST AS2]]
                ). }
        split; [exact MI11|].
        split.
        { (solve [eapply stk_eqonSA; [| exact STK10]; intros aa Haa; apply EQ10S; exact Haa] ). }
        split.
        { (solve [
            pose proof AUX as (zav & zvs & zrr & zrnd & ZRA1 & ZRA2 & ZRA3 & ZRA4 & ZRA5 & ZRA6 & ZRA7 & ZRA8 & ZRA9);
            exists zav, zvs, zrr, zrnd;
            split; [stat_xportSA EQST ZRA1|];
            split; [eapply bytes_at_eqonSA; [| exact ZRA2]; intros aa Haa; rewrite u64s_length in Haa; apply EQHI; (first [clear - A AB AL0 B CAPB CE ERL EXL FB FB0 Haa IH0 LEN6 LO Lc N2 N512 NS SAB SP SPE SPR SSL VS2 VSb ZRA5 ZRA6 aa cap content ext lo rc rest sp zav zrnd zrr zvs; lia | lia])|];
            split; [eapply bytes_at_eqonSA; [| exact ZRA3]; intros aa Haa; rewrite Mem.length_le8 in Haa; apply EQHI; (first [clear - A AB AL0 B CAPB CE ERL EXL FB FB0 Haa IH0 LEN6 LO Lc N2 N512 NS SAB SP SPE SPR SSL VS2 VSb ZRA7 ZRA8 aa cap content ext lo rc rest sp zrnd zrr zvs; lia | lia])|];
            exact (conj ZRA4 (conj ZRA5 (conj ZRA6 (conj ZRA7 (conj ZRA8 ZRA9)))))]
          ). }
        split.
        { (solve [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap AI); [exact HP| exact HP11| exact RTC]]
                ). }
        split.
        { (solve [
            unfold stk_shz0, ARM_STACK_A;
            assert (P1 : shz0 psegsAS m (SP - 131072) 126960)
              by (unfold stk_shz0, PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in SZ0;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (SPE - (512 + 131072 + 16)) (512 + 131072 + 16));
                  [clear - LO CE B ATL; (first [clear - CE LO SPE lo rc sp; lia | lia])| clear - B; (first [clear - B SP SPE sp; lia | lia])| lia| clear - B; (first [clear - B SP SPE sp; lia | lia])| clear - B S47; (first [clear - S47 SPE sp; lia | lia])| exact SZ0]);
            assert (P1' : shz0 psegsAS m11 (SP - 131072) 126960)
              by (eapply shz0_eqonSA; [| exact P1]; intros aa Haa; apply EQSL; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 Haa IH0 LEN6 LO Lc N2 N512 NS NSL SP SPE SPR SSE SSP VS2 VSb aa cap content ext lo rc rest sp; lia | lia]));
            unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefF.AEF_EXT_STK in SZ10;
            replace (SP - (16 + 4096)) with (SP - 4112) in SZ10 by (first [clear - A AL0 ERL EXL FB IH0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]); replace (16 + 4096) with 4112 in SZ10 by lia;
            assert (P2 : shz0 psegsAS m11 (SP - 4112) 4112)
              by (eapply shz0_eqonSA; [| exact SZ10]; intros aa Haa; apply EQ10H; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 Haa IH0 LEN6 LO Lc N2 N512 N514 NS SP SPE SPR SSL SSP VS2 VSb aa cap content ext lo rc rest sp; lia | lia]));
            assert (J : shz0 psegsAS m11 (SP - 131072) (126960 + 4112))
              by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app;
                  [(first [clear - A AL0 B CAPB CE ERL EXL FB FB0 IH0 LEN6 LO Lc N2 N512 NS SP SPE SPR SSL VS2 VSb cap content ext lo rc rest sp; lia | lia])| lia| lia| clear - S8; Z.div_mod_to_equations; (first [clear - H H0 H4 S8 SP SPE q q0 r r0 sp; lia | lia])| clear - S8; Z.div_mod_to_equations; (first [clear - H H0 H4 S8 SP SPE q q0 r r0 sp; lia | lia])| (first [clear - A AL0 B CAPB ERL EXL FB FB0 IH0 LEN6 Lc N2 N512 NS S47 SP SPE SPR SSL VS2 VSb cap content ext rc rest sp; lia | lia])
                  | exact P1'| replace (SP - 131072 + 126960) with (SP - 4112) by (first [clear - A AL0 ERL EXL FB IH0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]); exact P2]);
            exact J]
          ). }
        split.
        { (solve [
            unfold stk_shw, ARM_STACK_A;
            assert (W0 : shw psegsAS m (SP - 131072) 131072)
              by (unfold stk_shw, PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in SW0;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m (SPE - (512 + 131072 + 16)) (512 + 131072 + 16));
                  [clear - LO CE B ATL; (first [clear - CE LO SPE lo rc sp; lia | lia])| clear - B; (first [clear - B SP SPE sp; lia | lia])| lia| clear - B; (first [clear - B SP SPE sp; lia | lia])| clear - B S47; (first [clear - S47 SPE sp; lia | lia])| exact SW0]);
            unfold shw in W0 |- *; eapply wr_at_wmonoSA; [exact W0| exact WMT]]
          ). }
        split.
        { (solve [
            pose proof GSZ as (GT & GS & GW);
            split; [eapply glob_tab_xportSA; [exact IMG8| exact EQIS| exact WMT| exact GT]|];
            split; [| unfold shw in GW |- *; eapply wr_at_wmonoSA; [exact GW| exact WMT]];
            destruct GS as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & table);
            unfold glob_stat_shzSA;
            split; [eapply shz_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G1]|];
            split; [eapply shz_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G2]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G3]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G4]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G5]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G6]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G7]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G8]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G9]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G10]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G11]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G12]|];
            split; [eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact G13]|];
            eapply shz0_imgSA; [vmleSA| vmleSA| vmleSA| exact IMG8| exact EQIS| exact table]]
          ). }
        split.
        { split.
          - (solve [
              eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_s0kit.penvA_m_munch;
              [exact PENV| exact MUW| exact WMT
              | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe;
                repeat (first [apply disj_frombSA_ok; vm_compute; reflexivity | split])
              | apply disj_frombSA_ok; vm_compute; reflexivity| apply disj_frombSA_ok; vm_compute; reflexivity
              | apply disj_frombSA_ok; vm_compute; reflexivity| apply disj_frombSA_ok; vm_compute; reflexivity
              | apply disj_frombSA_ok; vm_compute; reflexivity]]
            ).
          - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_rng; split.
            + (solve [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.rrng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi]; eapply ExecF.rng_sub; [exact RSIMG| |]; vm_compute; congruence] ).
            + (solve [assert (SPOK : forallb (fun q : Z * list Z => Z.leb (shadow_of AddrAS.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64 * (fst q / 64))) && Z.leb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64 * ((fst q + (zlength (snd q) + 1) + 63) / 64))) (shadow_of AddrAS.img_hi)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.A_SPINE_STRS = true) by (vm_compute; reflexivity); apply Forall_forall; intros q Hq; pose proof (proj1 (forallb_forall _ _) SPOK q Hq) as Hb; cbv beta in Hb |- *; apply andb_prop in Hb; destruct Hb as [Hb1 Hb2]; apply Z.leb_le in Hb1; apply Z.leb_le in Hb2; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact RSIMG| clear - Hb1 Hb2; (first [clear - Hb1 q; lia | lia])| clear - Hb1 Hb2; (first [clear - Hb2 q; lia | lia])]]
                ). }
        split.
        { (solve [
            rewrite DSYS; pose proof SYZ as SYZ';
            unfold SYSZ_SA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in SYZ' |- *;
            destruct SYZ' as (Y1 & Y2 & Y3 & Y4 & (jk & Y5) & Y6);
            split; [stat_xportSA EQST Y1|]; split; [stat_xportSA EQST Y2|]; split; [stat_xportSA EQST Y3|];
            split; [stat_xportSA EQST Y4|]; split; [exists jk; stat_xportSA EQST Y5| exact Y6]]
          ). }
        { (solve [
            pose proof SBF as ((io & SB1) & (fbb & SB2) & (sa & SB3) & (sw & SB4));
            split; [exists io; stat_xportSA EQST SB1|]; split; [exists fbb; stat_xportSA EQST SB2|];
            split; [exists sa; stat_xportSA EQST SB3| exists sw; stat_xportSA EQST SB4]]
          ). } }
      {  
        unfold vhull_okA.
        assert (VL : vhullA_lo (FB + 32) = FB) by (unfold vhullA_lo; clear - FB64; Z.div_mod_to_equations; (first [clear - FB FB64 H H0 H4 q q0 r r0; lia | lia])).
        assert (VH : vhullA_hi (FB + 32) = FB + 704)
          by (unfold vhullA_hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE; clear - FB64; Z.div_mod_to_equations; (first [clear - FB FB64 H H0 H4 q q0 r r0; lia | lia])).
        rewrite VL, VH.
        assert (SHADE : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = shadow_of x)
          by (intros x; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
                shadow_of, SHB; (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp x; lia | lia])).
        rewrite !SHADE.
        assert (S704 : 8 * shadow_of (FB + 704) = FB + 704 + 8 * 2147450880).
        { clear - FB0 FB64. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations; (first [clear - FB FB64 H H0 H4 q q0 r r0; lia | lia]). }
        split.
        - assert (W704 : shw psegsAS m2 FB (FB + 704 - FB)).
          { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m2 FB 2048); [(first [clear - A AL0 ERL EXL FB FB0 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 CAPB ERL EXL FB FBHI FKHI L LEN6 Lc N2 N512 NS S704 SP SPE SPR VS2 VSb cap content ext rc rest sp; lia | lia])| exact SHW2]. }
          unfold shw in W704 |- *. eapply wr_at_wmonoSA; [exact W704|].
          exact (wmono_trans psegsAS _ _ _ WM28 (wmono_trans psegsAS _ _ _ WM9 (wmono_trans psegsAS _ _ _ WM10 WM11))).
        - eapply (fk_sh_rngSA RNG L FB);
            [exact RFKS| (first [clear - A AL0 ERL EXL FB FKLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB FBLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AL0 ERL EXL FB FBHI L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS S704 SFE SP SPE SPR SSE SSP VS2 VS3 VSb cap content ext lo rc rest sp; lia | lia])| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS S704 SFE SP SPE SPR SSE SSP VS2 VSb cap content ext lo rc rest sp; lia | lia])]. } }
    split.
    {  
      unfold sprivSA. cbn [ac_sp ac_fr ac_L ps_af ps_rep].
      split.
      {  
        pose proof (stk_of_rw_cells psegsAS m1 _ _ C0) as SC0. unfold SA_TR_FRAME in SC0.
        cbn [cells_size csize Z.of_nat Pos.of_succ_nat Pos.succ] in SC0.
        destruct (stk_split psegsAS m1 (SPE - 504) (SP + 40) (SP + 208) STm11 ltac:(clear - B; (first [clear - B SP SPE sp; lia | lia]))) as [SQ0 _].
        assert (FS0m1 : stk psegsAS m1 SP (SP + 40)).
        { eapply stk_merge; [| exact SQ0| clear - B; (first [clear - B SP SPE sp; lia | lia])]. eapply stk_merge; [exact STlp1| | clear - B; (first [clear - B SP SPE sp; lia | lia])].
          replace (SPE - 504) with (SPE - 512 + 8) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]). exact SC0. }
        pose proof (stk_eqonSA m1 m11 SP (SP + 40) ltac:(intros a Ha; apply EQFR; clear - Ha B; (first [clear - B Ha SP SPE a sp; lia | lia])) FS0m1) as FS0.
        destruct (stk_w8sSA m11 SP 5 ltac:(replace (SP + 8 * Z.of_nat 5) with (SP + 40) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]); exact FS0)) as (x0 & X0C).
        cbn [w8sSA] in X0C.
        destruct (stk_split psegsAS m1 (SP + 224) (SP + 352) (SP + 376) STm3 ltac:(clear - B; (first [clear - SP SPE sp; lia | lia]))) as [_ SQ2].
        pose proof (stk_eqonSA m1 m11 (SP + 352) (SP + 376) ltac:(intros a Ha; apply EQFR; clear - Ha B; (first [clear - B Ha SP SPE a sp; lia | lia])) SQ2) as FS2.
        destruct (stk_w8sSA m11 (SP + 352) 3 ltac:(replace (SP + 352 + 8 * Z.of_nat 3) with (SP + 376) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]); exact FS2))
          as (x2 & X2C).
        cbn [w8sSA] in X2C.
        assert (S376 : rw_cells psegsAS m11 (SP + 376) [C8 (Z_to_bv 64 FB)]).
        { eapply rw_cells_eqonSA; [| exact SLF]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQ376. clear - Ha; (first [clear - Ha SP SPE a sp; lia | lia]). }
        destruct (stk_split psegsAS m1 (SP + 384) (SP + 408) (SPE - 104) STm4 ltac:(clear - B; (first [clear - B SP SPE sp; lia | lia]))) as [SQ4 _].
        pose proof (stk_eqonSA m1 m11 (SP + 384) (SP + 408) ltac:(intros a Ha; apply EQFR; clear - Ha B; (first [clear - B Ha SP SPE a sp; lia | lia])) SQ4) as FS4.
        destruct (stk_carve psegsAS m11 (SP + 384) (SP + 408) 24 FS4 ltac:(clear - B SPR S47; (first [clear - SP SPE sp; lia | lia]))) as (_ & j24 & CJ24).
        replace (SP + 408 - Z.of_nat 24) with (SP + 384) in CJ24 by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
        change 24%nat with (16 + 8)%nat in CJ24.
        destruct (cb_splitSA _ _ _ _ _ CJ24) as [CJ16 CJ8].
        change 16%nat with (8 * 2)%nat in CJ16. apply rw_cells_cb_w8sSA in CJ16. cbn [w8sSA] in CJ16.
        apply cb8_c4cb4SA in CJ8.
         
        unfold t6_slotsSA in SLT.
        rewrite (cfg_step_mod_byteSA X0 XB) in SLT.
        assert (SEEDE : (if Lc <? 2 then SA_RNG_XOR
                         else Z.lxor (bv_unsigned (nth 3 (map (Z_to_bv 8) content) (Z_to_bv 8 0))) SA_RNG_XOR)
                        = seed_ofSA (nth 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0)).
        { rewrite (hdr_c1SA Lc content L0 L6). unfold seed_ofSA. destruct (Lc <? 2).
          - rewrite Z.lxor_0_r. reflexivity.
          - rewrite (bvu_nthSA content 3 FBC ltac:((first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]))). apply Z.lxor_comm. }
        rewrite EV224, SEEDE, A2, A3 in SLT. rewrite ZLC in SLT.
        rewrite <- (hdr_pay_lenSA Lc content L0 L6) in SLT.
         
        eassert (K5 : rw_cells psegsAS m11 (SP + 384) (_ ++ _)); [joinSA CJ16 CJ8|].
        eassert (K4 : rw_cells psegsAS m11 (SP + 376) (_ ++ _)); [joinSA S376 K5|].
        eassert (K3 : rw_cells psegsAS m11 (SP + 352) (_ ++ _)); [joinSA X2C K4|].
        eassert (K2 : rw_cells psegsAS m11 (SP + 40) (_ ++ _)); [joinSA SLT K3|].
        eassert (K1 : rw_cells psegsAS m11 SP (_ ++ _)); [joinSA X0C K2|].
        cbn [app] in K1.
        eexists (SASCR _ _ _ _ _ _ _ _ _), _, _, _, _.
        unfold sa_tr_slot_cells, SA_TR_SH_V, SA_V_OFF, SA_TR_LINE.
        cbn [sx_0 sx_8 sx_16 sx_24 sx_32 sx_56 sx_352 sx_360 sx_368 pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].
        unfold cfg_step_max, cfg_scale2, cfg_terse, cfg_repeats.
        replace (FB + 32 + 16) with (FB + 48) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]). replace (FB + 32 + 176) with (FB + 208) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
        rewrite (MState.Z_to_bv_bv_unsigned Q320).
        exact K1. }
      split.
      {  
        destruct (stk_split psegsAS m1 (SP + 384) (SP + 408) (SPE - 104) STm4 ltac:(clear - B; (first [clear - B SP SPE sp; lia | lia]))) as [_ SQ5].
        pose proof (stk_eqonSA m1 m11 (SP + 408) (SPE - 104) ltac:(intros a Ha; apply EQFR; clear - Ha B; (first [clear - Ha SP SPE a sp; lia | lia])) SQ5) as FS5.
        assert (PD8 : SPE - 104 = SP + 408 + 8 * Z.of_nat (Z.to_nat ((SPE - 512 - SP) / 8))).
        { clear - B SP16 SA32. rewrite Z2Nat.id by (Z.div_mod_to_equations; (first [clear - B H H0 H4 H9 SA32 SP SP16 SPE q q0 q1 r r0 r1 sp; lia | lia])). Z.div_mod_to_equations. lia. }
        destruct (stk_w8sSA m11 (SP + 408) (Z.to_nat ((SPE - 512 - SP) / 8)) ltac:(rewrite <- PD8; exact FS5)) as (pb & PDC).
        unfold SA_TR_SAVES in SAV.
        assert (SAV11 : rw_cells psegsAS m11 (SPE - 104) (sa_saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
        { eapply rw_cells_eqonSA; [| exact SAV]. intros a Ha. unfold sa_saves_cells in Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFR; clear - Ha B; (first [clear - B Ha SP SPE a sp; lia | lia]). }
        exists (w8sSA (Z.to_nat ((SPE - 512 - SP) / 8)) pb). unfold SA_TR_FRAME, SA_TR_SAVES.
        split.
        - rewrite w8sSA_size. lia.
        - replace (SP + (512 - 104)) with (SP + 408) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS PD8 SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]). cbn [sv_cellsSA sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1].
          eapply rw_cells_joinSA; [| exact PDC| exact SAV11]. rewrite w8sSA_size. lia. }
      split.
      {  
        unfold fkprivSA. cbn [ac_fr ac_L].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FREST.
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.rw_cells_app psegsAS m2 (FB + 24) [CB 2016 junk] _))
          in FREST.
        destruct FREST as [FJ FFL]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FFL.
        change 2016%nat with (8 + 2008)%nat in FJ. destruct (cb_splitSA _ _ _ _ _ FJ) as [FJ1 FJR].
        change 2008%nat with (648 + 1360)%nat in FJR. destruct (cb_splitSA _ _ _ _ _ FJR) as [FJV FJR2].
        change 1360%nat with (136 + 1224)%nat in FJR2. destruct (cb_splitSA _ _ _ _ _ FJR2) as [FJ3 FJR3].
        change 1224%nat with (240 + 984)%nat in FJR3. destruct (cb_splitSA _ _ _ _ _ FJR3) as [FJL FJ4].
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in FJV, FJ3, FJL, FJ4.
        split.
        { eapply rw_cells_eqonSA; [| exact HDR]. intros a Ha. unfold sa_tr_fkhdr_cells in Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        split.
        { eexists. eapply rw_cells_eqonSA; [| exact FJ1]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK2. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        split.
        { eexists. unfold SA_V_OFF, SA_V_SIZE. replace (FB + 32 + 648) with (FB + 24 + 8 + 648) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
          eapply rw_cells_eqonSA; [| exact FJ3]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK2. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        split.
        { eexists. unfold SA_TR_LINE. replace (FB + 816) with (FB + 24 + 8 + 648 + 136) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
          eapply rw_cells_eqonSA; [| exact FJL]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK2. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        split.
        { eexists. unfold SA_TR_LINE, SA_TR_LINE_SZ. replace (FB + 816 + 240) with (FB + 24 + 8 + 648 + 136 + 240) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
          eapply rw_cells_eqonSA; [| exact FJ4]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK2. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        split.
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize, SA_TR_FKC. change (2 ^ (6 + 5)) with 2048.
          replace (FB + 2048 - 8) with (FB + 24 + 2016) by (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia]).
          eapply rw_cells_eqonSA; [| exact FFL]. intros a Ha.
          cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQFK2. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        split.
        { eapply rw_cells_eqonSA; [| exact SHH]. intros a Ha. unfold sa_tr_sh_hd_cells, sa_tr_sh_hd in Ha.
          cbn [repeat map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQSH4. clear - Ha; (first [clear - FB Ha a; lia | lia]). }
        { unfold SA_TR_SH_TL. eapply rw_cells_eqonSA; [| exact SHT]. intros a Ha. unfold sa_tr_sh_tl_cells, sa_tr_sh_tl in Ha.
          cbn [repeat app map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply EQSHT. clear - Ha; (first [clear - FB Ha a; lia | lia]). } }
      split.
      {  
        assert (Z0SP : shz0 psegsAS m SP (SPE - SP)).
        { unfold stk_shz0, PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in SZ0.
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (SPE - (512 + 131072 + 16)) (512 + 131072 + 16));
            [clear - LO CE B ATL; (first [clear - CE LO SPE lo rc sp; lia | lia])| clear - B; (first [clear - B SP SPE sp; lia | lia])| clear - B; (first [clear - B SP SPE sp; lia | lia])| clear - B; (first [clear - SP SPE sp; lia | lia])| clear - B S47; (first [clear - S47 SPE sp; lia | lia])| exact SZ0]. }
        assert (NN : shadow_of SP + Z.of_nat (nshz SP (SPE - SP)) = shadow_of (SPE - 1) + 1).
        { clear - B SPR S8 H512. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace (SP + (SPE - SP) - 1) with (SPE - 1) by (first [clear - SP SPE sp; lia | lia]).
          rewrite Z2Nat.id by (Z.div_mod_to_equations; (first [clear - B H H0 H4 S8 SP SPE q q0 r r0 sp; lia | lia])). lia. }
        eapply shz0_eqonSA; [| exact Z0SP]. intros a Ha. apply EQSHF. clear - Ha NN; (first [clear - Ha NN SP SPE a sp; lia | lia]). }
      {  
        assert (W0SP : shw psegsAS m SP (SPE - SP)).
        { unfold stk_shw, PTARGET_RUN_STACK_SA, TR_STACK_SA, SA_TR_FRAME, ARM_STACK_A in SW0.
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shw_sub psegsAS m (SPE - (512 + 131072 + 16)) (512 + 131072 + 16));
            [clear - LO CE B ATL; (first [clear - CE LO SPE lo rc sp; lia | lia])| clear - B; (first [clear - B SP SPE sp; lia | lia])| clear - B; (first [clear - B SP SPE sp; lia | lia])| clear - B; (first [clear - SP SPE sp; lia | lia])| clear - B S47; (first [clear - S47 SPE sp; lia | lia])| exact SW0]. }
        unfold shw in W0SP |- *. eapply wr_at_wmonoSA; [exact W0SP| exact WMT]. } }
    split.
    {  
      unfold slots_invSA. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max].
      split; [exact XB|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [symmetry; apply hdr_cfg_lenSA; (first [clear - A AL0 ERL EXL FB L0 L6 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])|].
      split; [unfold cfg_repeats; rewrite <- C0E; apply cfg_rep_byteSA; exact XB|].
      split; [unfold cfg_terse; rewrite <- C0E; apply cfg_terse_byteSA; exact XB|].
      split; [unfold cfg_step_max, cfg_scale2; rewrite <- C0E; apply cfg_step_byteSA; exact XB|].
      reflexivity. }
    split; [reflexivity|].
    split.
    {  
      assert (CFL : zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) = Lc)
        by (apply hdr_cfg_lenSA; (first [clear - A AL0 ERL EXL FB L0 L6 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])).
      assert (PYL : zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content)
                    = Z.of_nat (length content) - 6 - Lc) by (apply hdr_pay_lenSA; (first [clear - A AL0 ERL EXL FB L0 L6 LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])).
      assert (C0B : 0 <= nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0 < 256)
        by (rewrite <- C0E; exact XB).
      set (FK5 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) FB
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC)).
      assert (INF : In FK5 (LF ++ [FK5])) by (apply in_or_app; right; left; reflexivity).
      assert (KND : forall b, In b (LF ++ [FK5]) -> In b LF \/ b = FK5).
      { intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|[Hb|[]]]; [left; exact Hb| right; symmetry; exact Hb]. }
      unfold spctx_okSA, actx_okA, V_A, SA_V_OFF, SA_V_SIZE.
      cbn [ac_sp ac_s1 ac_fr ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L ab3_addr ab3_size fst snd
           k_prog k_cfg k_repeats k_step_max].
      fold FK5.
      split.
      { split; [exact SA32|]. split; [exact CE|].
        split; [unfold ARM_STACK_A in *; (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS2 VSb cap content ext lo rc rest sp; lia | lia])|]. split; [(first [clear - A AB AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS SAB SP SPE SPR SSE SSP VS2 VSb cap content ext lo rc rest sp; lia | lia])|]. split; [exact AB47|].
        split; [clear - FB64; Z.div_mod_to_equations; (first [clear - FB FB64 H H0 H4 q q0 r r0; lia | lia])|]. split; [exact INB|]. split; [(first [clear - A AL0 B CAPB CE ERL EXL FB FB0 L LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP TOP VS2 VSb cap content ext lo rc rest sp; lia | lia])|]. split; [exact FKB|].
        split.
        { intros b Hb. destruct (KND b Hb) as [H|H]; [exact (LFB b H)| subst b; exact FBK]. }
        split.
        { exists SA_TR_FKC. split; [exact INF|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize, SA_TR_FKC. change (2 ^ (6 + 5)) with 2048. lia. }
        split.
        { eapply sm_free_subSA; [exact SMF4|]. intros b Hb. destruct (KND b Hb) as [H|H];
            [left; apply in_or_app; right; exact H| right; subst b; unfold FK5, SA_TR_FKC; cbn; discriminate]. }
        split; [exact ZTR|]. split; [exact MTR0|].
        split.
        { unfold hidSA in FBK'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO, SHB. lia. }
        split; [(first [clear - A AL0 ERL EXL FB FBA LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])|]. split; [(first [clear - A AB AL0 B CAPB CE ERL EXL FB FB0 FBHI FKHI L LEN6 LO Lc N2 N512 NS SAB SP SPE SPR SSE SSP VS2 VSb cap content ext lo rc rest sp; lia | lia])|].
        split.
        { eapply sm_free_subSA; [exact SMF0|]. intros b Hb. destruct (KND b Hb) as [H|H];
            [left; apply in_or_app; right; exact H| right; subst b; unfold FK5, SA_TR_FKC; cbn; discriminate]. }
        split.
        { eapply sm_free2_subSA; [exact SMF3|]. intros b Hb. destruct (KND b Hb) as [H|H];
            [left; apply in_or_app; right; exact H| right; subst b; unfold FK5, SA_TR_FKC; cbn; discriminate]. }
        exact ATR. }
      split; [exact INF|].
      split.
      { intros a n Hin. destruct (KND _ Hin) as [H|H]; [exact (NDS a n H)|].
        unfold FK5, SA_TR_FKC, SA_DS_FKC in H. discriminate H. }
      split; [reflexivity|]. split; [exact SP16|]. split; [exact SAB|]. split; [(first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])|].
      split; [rewrite CFL; (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])|]. split; [rewrite PYL; (first [clear - A AL0 ERL EXL FB LC LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])|]. split; [exact CAP|]. split; [exact C8M|].
      split; [apply Forall_skipnSA; exact FBC|]. split; [apply Forall_firstnSA, Forall_skipnSA; exact FBC|].
      split; [pose proof (Z.mod_pos_bound (nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0) 4
                            ltac:(lia)); (first [clear - A AL0 ERL EXL FB H LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])|].
      split; [exact (cfg_step_set_byteSA _ C0B)|].
      split; [exact SP0| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])]. }
    split.
    {  
      unfold fpA, V_A, SA_V_OFF, SA_V_SIZE. cbn [ac_lo ac_L ac_fr].
      split; [exact RLO|]. split; [exact RSLO|]. split; [exact RIMG|]. split; [exact RSIMG|]. split; [exact AFR|].
      split; [eapply ExecF.rng_sub; [exact RFK| (first [clear - A AL0 ERL EXL FB FBLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AL0 ERL EXL FB FBHI L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])]|].
      split; [rewrite VS2; change (Z.of_nat 81) with 81; eapply (fk_sh_rngSA RNG L FB);
              [exact RFKS| (first [clear - A AL0 ERL EXL FB FKLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB FBLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AL0 ERL EXL FB FBHI L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS1 VS2 VSb cap content ext lo rc rest sp; lia | lia])| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS1 VS2 VS3 VSb cap content ext lo rc rest sp; lia | lia])| lia]|].
      split; [eapply ExecF.rng_sub; [exact RFK| (first [clear - A AL0 ERL EXL FB FBLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AL0 ERL EXL FB FBHI L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])]|].
      eapply (fk_sh_rngSA RNG L FB);
        [exact RFKS| (first [clear - A AL0 ERL EXL FB FKLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB FBLO L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - A AL0 ERL EXL FB FBHI L LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb cap content ext rc rest sp; lia | lia])| (first [clear - A AL0 B CAPB CE ERL EXL FB FB0 LEN6 LO Lc N2 N512 NS SP SPE SPR SSE SSP VS2 VS3 VSb cap content ext lo rc rest sp; lia | lia])| lia]. }
    split.
    {  
      unfold unw_okSA. cbn [sv1 sv8 ac_L].
      change (Z_to_bv 64 SPE) with (Z_to_bv 64 (bv_unsigned sp)). rewrite (MState.Z_to_bv_bv_unsigned sp).
      split; [exact RA0|]. split; [exact RA1|]. split; [exact RA2|]. split; [exact ACS|]. split; [exact MTR| exact FTR]. }
     
    split; [| exact (conj KASk (conj KODRk KIMGk))].
    unfold presFA. intros a A64 HC. split; [| intros WV; exact (WMT _ WV)].
    unfold aclientA, winFSA in HC. cbn [ac_sp ac_lb ac_fk ac_fr] in HC.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND2.
    apply NoDup_cons_iff in ND2 as [NIN2 _].
    assert (DJ5 : forall b, In b (map to_ablock LB ++ LF) ->
                  FB + 2048 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                     + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b <= FB).
    { (solve [
        intros b Hb;
        assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 <> b)
          by (intro E; subst b; exact (NIN2 Hb));
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (in_eq _ _) (in_cons _ _ _ Hb) NE) as D;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D;
        (first [clear - A AL0 D ERL EXL FB LEN6 Lc N2 N512 NS SP SPE VS2 VSb b cap content ext rc rest sp; lia | lia])]
      ). }
    assert (BLK : forall b, In b (map to_ablock LB ++ LF) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)).
    { (solve [
        intros [[pb|cb] Ab nb] Hb;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size];
        [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP Hb) as (_ & (BK & _) & _);
          exact BK
        | destruct (ZF cb Ab nb Hb) as (Z1 & Z2 & _);
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in FKB |- *;
          first [time "ZPBLK" (clear - FKB Z1 Z2; (first [clear - Ab FKB L Z1 Z2 nb rc; lia | lia])) | time "ZQBLK" lia] ]]
      ). }
     
    assert (EQB : forall b x, In b (map to_ablock LB ++ LF) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= x
                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b ->
                  m11 (Mem.wa x) = m (Mem.wa x)).
    { (solve [
        intros b x Hb Hx;
        pose proof (BLK b Hb) as BK; pose proof (DJ5 b Hb) as D5;
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP Hb) as (BB1 & BB2 & BB3);
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK, BB1;
        clear - BK D5 BB1 BB2 BB3 Hx Hb FK2 B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IH0 FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SFK
                SSE SSP FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DR0' DR1' FBK' S8 S16 MU1 MU28 MU9 MU10 MU11;
        unfold hidSA in FBK';
        unfold Mem.wa; change (Z_to_bv 64 x) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x);
        assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x) = x)
          by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B BB1 BB3 BK CE D5 FB FB0 FBA FBK' Hx LO SP SPE SSE SSP b lo rc sp x; lia | lia]));
        rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B BB1 BB3 CE FB FB0 FBA FBK' Hx LO SP SPE SSE SSP b lo rc sp x; lia | lia])));
        rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B BB1 BB3 BK CE D5 FB FB0 FBA FBK' Hx LO PAB PAX S47 SP SPE SSE SSP b lo rc sp x; lia | lia])));
        rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B BB3 CE FB FB0 FBK' Hx LO SP SPE SSE SSP b lo rc sp x; lia | lia])));
        rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B BB3 BK CE D5 FB FB0 FBA FBK' Hx LO SFE SP SPE SSE SSP b lo rc sp x; lia | lia])));
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x) with (Z_to_bv 64 x);
        rewrite (FK2 x ltac:((first [clear - B BB1 BB3 BK CE D5 FB FB0 FBA FBK' Hx LO SP SPE SSE SSP b lo rc sp x; lia | lia])) (or_introl (ex_intro _ b (conj Hb Hx))));
        change (Z_to_bv 64 x) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x);
        apply MU1; rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B BB3 CE FB FB0 FBK' Hx LO SP SPE SSE SSP b lo rc sp x; lia | lia])]
      ). }
     
    assert (EQFSH : forall c Ab nb x', In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) Ab nb) LF ->
                    Ab <= x' < Ab + nb -> m11 (Mem.wa (shadow_of x')) = m (Mem.wa (shadow_of x'))).
    { (solve [
        intros c Ab nb x' Hb Hx;
        assert (Hb0 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake c) Ab nb) (map to_ablock LB ++ LF))
          by (apply in_or_app; right; exact Hb);
        pose proof (DJ5 _ Hb0) as D5;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in D5;
        destruct (ZF c Ab nb Hb0) as (Z1 & Z2 & _);
        assert (SA0 : 8 * shadow_of x' <= x' + 8 * 2147450880 < 8 * shadow_of x' + 8)
          by (clear - Hx Z1 FKLO IH0; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
              Z.div_mod_to_equations; (first [clear - H H0 q r x'; lia | lia]));
        clear - SA0 D5 Z1 Z2 Hx Hb0 FK2 B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IH0 FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SFK
                SSE SSP FBA SHSP PAB PAB0 PAX PAX0 DA0' DA1' DR0' DR1' FBK' S8 S16 MU1 MU28 MU9 MU10 MU11;
        unfold hidSA in FBK';
        unfold Mem.wa;
        change (Z_to_bv 64 (shadow_of x')) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (shadow_of x'));
        assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (shadow_of x')) = shadow_of x')
          by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - Ab B CE D5 FB FB0 FBA FBHI FBK' FBLO FKHI FKLO Hx L LO SA0 SP SPE SSE SSP Z1 Z2 lo nb rc sp x'; lia | lia]));
        rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - Ab B CE FB FB0 FBA FBHI FBLO FKHI FKLO Hx L LO SA0 SP SPE SSE SSP Z1 Z2 lo nb rc sp x'; lia | lia])));
        rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - Ab B CE FB FB0 FBA FBHI FBLO FKHI FKLO Hx L LO PAB PAX SA0 SP SPE SSE SSP Z1 Z2 lo nb rc sp x'; lia | lia])));
        rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - Ab B CE FB FB0 FBHI FBLO FKHI Hx L LO SA0 SP SPE Z2 lo nb rc sp x'; lia | lia])));
        rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - Ab B CE D5 FB FB0 FBHI FBK' FBLO FKHI Hx L LO SA0 SFE SP SPE SSE SSP Z1 Z2 lo nb rc sp x'; lia | lia])));
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (shadow_of x')) with (Z_to_bv 64 (shadow_of x'));
        rewrite (FK2 (shadow_of x') ltac:((first [clear - Ab B CE D5 FB FB0 FBA FBHI FBK' FBLO FKHI FKLO Hx L LO SA0 SP SPE SSE SSP Z1 Z2 lo nb rc sp x'; lia | lia]))
                   (or_intror (ex_intro _ x' (conj (ex_intro _ c (ex_intro _ Ab (ex_intro _ nb (conj Hb0 Hx)))) eq_refl))));
        change (Z_to_bv 64 (shadow_of x')) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (shadow_of x'));
        apply MU1; rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - Ab B CE FB FB0 FBHI FBLO FKHI Hx L LO SA0 SP SPE Z2 lo nb rc sp x'; lia | lia])]
      ). }
     
    assert (SH47 : shadow_of (2 ^ 47 - 1) + 1 = 2 ^ 44 + 2147450880).
    { (solve [vm_compute; reflexivity] ). }
    assert (EQSHU : forall x, shadow_of SP <= x < shadow_of (2 ^ 47 - 1) + 1 -> m11 (Mem.wa x) = m (Mem.wa x)).
    { (solve [
        clear - B CE LO SPR S47 H512 ATL ATU IMGHI IMGSH IMA FKLO FKHI FBLO FBHI FB0 FB64 SFE SFL SFH SFK SSE SSE2 SSP SSPE1 SSPE2 SFS FBA
                SHSP PAB PAB0 PAX PAX0 DA0' DA1' DR0' DR1' FBK' FKB' S8 S16 SA32 MU1 AG2 MU28 MU9 MU10 MU11 SH47;
        intros x Hx; unfold Mem.wa; change (Z_to_bv 64 x) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x);
        assert (U : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw x) = x)
          by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small; (first [clear - B CE FB FB0 Hx LO SH47 SP SPE SSE SSP lo rc sp x; lia | lia]));
        unfold hidSA in FBK';
        rewrite (MU11 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Hx LO SH47 SP SPE SSE SSP lo rc sp x; lia | lia])));
        rewrite (MU10 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Hx LO PAB PAX SH47 SP SPE SSE SSP lo rc sp x; lia | lia])));
        rewrite (MU9 _ ltac:(rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Hx LO SH47 SP SPE lo rc sp x; lia | lia])));
        rewrite (MU28 _ ltac:(rewrite U; unfold W28; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 FBHI FBK' FKHI Hx L LO SFE SH47 SP SPE SSE SSP lo rc sp x; lia | lia])));
        rewrite (AG2 _ ltac:(rewrite U; unfold hidSA in FKB';
                               eapply (dj_sm_shframeSA L SP (2 ^ 47) x 1);
                               [exact S16| (first [clear - FB FKLO L SP SPE rc sp; lia | lia])| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ; (first [clear - B CE FB FB0 FBLO FKB' L LO SP SPE SSE SSP lo rc sp; lia | lia])
                               | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ;
                                 destruct FKB' as [[K1 K2]|[K1 K2]]; [left|right]; (first [clear - FB K1 K2 L SP SPE rc sp; lia | lia])
                               | (first [clear - B CE FB FB0 FBHI FBK' FBLO FKB' L LO SP SPE SSE SSP lo rc sp; lia | lia])| (first [clear - B FB FB0 FBHI FBK' FBLO FKB' L S47 SP SPE rc sp; lia | lia])| lia| lia| (first [clear - FB Hx SP SPE rc sp x; lia | lia])| (first [clear - FB Hx SP SPE rc sp x; lia | lia])| (first [clear - FB SP SPE rc sp x; lia | lia])]));
        apply MU1; rewrite U; cbn [outside]; repeat split; try exact I; (first [clear - B CE FB FB0 Hx LO SH47 SP SPE lo rc sp x; lia | lia])]
      ). }
    destruct HC as [C1|[C2|[C3|[C4|C5]]]].
    - (solve [destruct C1 as [R1 NW]; apply EQHI; (first [clear - A AL0 ERL EXL FB LEN6 Lc N2 N512 NS NW R1 SP SPE VS2 VSb a cap content ext rc rest sp; lia | lia])] ).
    - (solve [
        destruct C2 as (b & Hb & Hab);
        apply (EQB (to_ablock b) a); [apply in_or_app; left; apply in_map; exact Hb|];
        destruct b as [[pb Ab] nb];
        cbn [to_ablock ab3_addr ab3_size fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in *;
        exact Hab]
      ).
    - (solve [
        destruct C3 as (b & Hb & Hab & NW); apply in_app_or in Hb; destruct Hb as [Hb|[Hb|[]]];
        [ apply (EQB b a); [apply in_or_app; right; exact Hb| exact Hab]
        | subst b;
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in Hab;
          exfalso; apply NW; right; exact Hab ]]
      ).
    - (solve [
        destruct C4 as [(iv' & IV' & IVR) NL]; unfold alib_w in NL;
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv' IV') as AIH;
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv' IV') as AIL;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in AIH;
        apply EQST; first [time "ZPP4" (clear - IVR AIL AIH NL DSLC1 DSLC2 DSLC3 DSLC4; (first [clear - AIH AIL DSLC1 DSLC2 DSLC3 DSLC4 IVR NL a iv'; lia | lia])) | time "ZQP4" lia]]
      ).
    - destruct C5 as (a' & Ha' & NW' & ->). destruct Ha' as [S|(b & Hb & Hab)].
      + (solve [
          apply EQSHU; clear - S NW' SH47 B S47 SPR H512;
          unfold shadow_of, SHB in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
          Z.div_mod_to_equations; (first [clear - B FB H H0 H4 H5 NW' S SH47 SP SPE a' q q0 q1 r r0 sp; lia | lia])]
        ).
      + apply in_app_or in Hb. destruct Hb as [Hb|[Hb|[]]].
        * destruct b as [[pb|cb] Ab nb].
          -- cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in Hab.
             (solve [
              assert (Hb0 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb) (map to_ablock LB ++ LF))
                by (apply in_or_app; right; exact Hb);
              assert (Hb11 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 5) FB 2048 :: map to_ablock LB ++ LF))
                by (right; exact Hb0);
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP Hb0)
                as (_ & (_ & P5N0 & _ & P5A16) & _ & _ & SHm & _);
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP11 Hb11)
                as (_ & _ & _ & _ & SH11 & _);
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_shadow in SHm, SH11;
              assert (G0 : 0 <= (a' - Ab) / 8) by (clear - Hab; Z.div_mod_to_equations; (first [clear - Ab H H0 Hab a' nb q r; lia | lia]));
              assert (G1 : 8 * ((a' - Ab) / 8) < nb) by (clear - Hab; Z.div_mod_to_equations; (first [clear - Ab H H0 Hab a' nb q r; lia | lia]));
              assert (E : shadow_of a' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab + (a' - Ab) / 8)
                by (clear - P5A16 Hab; unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
                    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; (first [clear - Ab H H0 H10 H14 H4 H5 H9 P5A16 a' q q0 q1 q2 r r0 r1 r2; lia | lia]));
              pose proof (SH11 _ G0 G1) as E11; pose proof (SHm _ G0 G1) as Em;
              rewrite <- E in E11, Em;
              etransitivity; [exact E11| symmetry; exact Em]]
             ).
          -- cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in Hab.
             (solve [exact (EQFSH cb Ab nb a' Hb Hab)] ).
        * (solve [
            subst b;
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in Hab;
            exfalso; apply NW'; right; exact Hab]
          ).
  Qed.

   
  Lemma frag_T_proofSA : frag_T_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd AI.
  Proof.
    pose proof frag_T_keep_proofSA as KP. unfold frag_T_keep_stmtSA in KP.
    unfold frag_T_stmtSA. intros.
    eapply ExecF.evtF_mono; [eapply KP; eassumption|].
    intros ms' HK. cbv beta in HK |- *.
    destruct HK as (Ff & x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x19 & x20 & x28 & x29 & x30 & x31
                    & FR' & fc' & m' & k & s & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & _).
    exists Ff, x1, x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x19, x20, x28, x29, x30, x31, FR', fc', m', k, s.
    exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 E10))))))))).
  Qed.
End FrTSA.
