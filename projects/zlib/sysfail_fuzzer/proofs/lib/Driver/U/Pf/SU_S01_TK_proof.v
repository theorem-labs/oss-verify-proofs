(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr Mem FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS RMallocE RMalloc_ifaceP SysZeroSU TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S01_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_S01_T_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S01_TK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FrTSUK.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  #[local] Abbreviation mem := (word -> option byte).
  Lemma cb_sizeSUK : forall n bs, Z.of_nat (cells_size [CB n bs]) = Z.of_nat n.
  Proof using. intros n bs. cbn [cells_size csize fold_right]. rewrite ?Nat.add_0_r. reflexivity. Qed.
  Lemma of_nat_40001SUK : Z.of_nat 40001 = 40001. Proof using. vm_compute. reflexivity. Qed.
  Lemma astr_winSUK : PLIB_W_LO <= SU_SC_ASTR /\ SU_SC_ASTR + 40001 <= PLIB_W_HI.
  Proof using. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
  Lemma astr_disjSUK : forall a b, (Z.leb (SU_SC_ASTR + 40001) a || Z.leb b SU_SC_ASTR)%bool = true -> SU_SC_ASTR + 40001 <= a \/ b <= SU_SC_ASTR.
  Proof using. intros a b H. apply orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; lia. Qed.
  Lemma DEXTSUK : (Z.leb (SU_SC_ASTR + 40001) PAEF_EXT || Z.leb (PAEF_EXT + 4096) SU_SC_ASTR)%bool = true. Proof using. vm_compute. reflexivity. Qed.
  Lemma DBLKSUK : (Z.leb (SU_SC_ASTR + 40001) PAEF_BLOCK || Z.leb (PAEF_BLOCK + 24) SU_SC_ASTR)%bool = true. Proof using. vm_compute. reflexivity. Qed.
  Lemma DSTASUK : (Z.leb (SU_SC_ASTR + 40001) PDSL_STATICS || Z.leb (PDSL_STATICS + 88) SU_SC_ASTR)%bool = true. Proof using. vm_compute. reflexivity. Qed.

  Lemma frag_T_keep_proofSU : frag_T_keep_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  Proof using.
    unfold frag_T_keep_stmtSU. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM TC1 SYZ AUX SAB AB47 ST CE LO ERR E0K NRB MEMI FRM SO TP SP16 A0 A1 A2 A3 EXK. cbv zeta.
    unfold PTARGET_RUN_STACK in LO.
    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (SPF16 : (usp - 1184) mod 16 = 0) by (rewrite Zminus_mod, SP16; reflexivity).
    assert (LEN : length (DrvAgree.zbytes content) = length content) by (unfold DrvAgree.zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }
    assert (CFGB : bytes_at psegsUS m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstnSU, to_bytes_skipnSU, <- zbytes_to_bytesSU. apply bytes_at_firstnSU.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipnSU; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegsUS m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipnSU, <- zbytes_to_bytesSU.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipnSU; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct TC1 as (AEF0 & DSLC & UP & UR & _).
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    change (wz PTARGET_RUN) with (Z_to_bv 64 SU_TARGET_RUN).
    unfold wz.

    eapply (tr_T0SU _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_lengthSU, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr zB line vjunk y12 y13 ZBL SC BD LN VJ SV ST1 PB1 MU1 WM1 MI1.
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RATP, SU_AEF_EXTEND in *.

    assert (T1f : forall A1 cs, rw_cells psegsUS m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1184 \/ usp <= A1 -> rw_cells psegsUS m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegsUS m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); unfold PAEF_BLOCK; cbn; lia).
    assert (AEFd1 : rw_cells psegsUS m1 PAEF_EXT [CB 4096 ext]) by (apply (T1f _ _ AEFd); change (Z.of_nat (cells_size _)) with 4096; unfold PAEF_EXT; lia).

    eapply evt_cut; [eapply (tramp_extSU usp lo A L config m1 el ext FR fc gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s1 y12 y13 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
      [lia| exact CLEN| exact LEXT| lia| unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia| lia| lia| lia
      | exact ST1| exact AEFc1| exact AEFd1| exact PB1| exact MI1]|]. cbv beta.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold AEF_EXTEND_DEPTH in MU2. unfold PAEF_BLOCK, PAEF_EXT in MU2, LC2, EX2.
    assert (T2f : forall A1 cs, rw_cells psegsUS m1 A1 cs ->
              disjoint_from [(usp - 1184 - 16, usp - 1184); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    unfold PAEF_EXT, PAEF_BLOCK in T2f.
    assert (EC0 : t0_c0SU L (to_bytes config) = c0).
    { unfold t0_c0SU, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytesSU by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    assert (ESEED : t0_seedSU L (to_bytes config) = seed_ofSU (nth 1 config 0)).
    { unfold t0_seedSU, seed_ofSU. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. reflexivity.
      - rewrite zbyte_at_to_bytesSU by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat]. apply Z.lxor_comm. }
    set (zB2 := t0_bandSU zB (A + 6 + L) (zlength content - 6 - L) (t0_seedSU L (to_bytes config)) L) in *.
    assert (BD2 : rw_cells psegsUS m2 (usp - 1184 + 64) (band_ofSU zB2)).
    { apply (T2f _ _ BD). unfold band_ofSU. cbn. pose proof ATOP_lo as AL0. unfold PAEF_EXT, PAEF_BLOCK. lia. }
    assert (STC2 : rw_cells psegsUS m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PDSL_STATICS; lia)). cbn. unfold PAEF_EXT, PAEF_BLOCK, PDSL_STATICS. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia| apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia]. }
    rewrite EC0.
    eapply (tr_T1SU _ (usp - 1184) c0 (A + 2) zB2 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| exact SPF16| exact C0R| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BD2
      | unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y11 y12' y13' y14 y15 BD3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
    assert (T3f : forall A1 cs, rw_cells psegsUS m2 A1 cs ->
              disjoint_from [(usp - 1184 + 64, usp - 1184 + 192); (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
    unfold PDSL_STATICS in T3f.

    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia| constructor]. }
    assert (HP2 : RHEAP st LB m2).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU2| exact WM2|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PAEF_EXT, PAEF_BLOCK.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (HP3 : RHEAP st LB m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PDSL_STATICS.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }

    assert (EK : t1_kSU c0 (A + 2) zB2 = t_sconstSU A L content config).
    { unfold zB2, t1_kSU, t0_bandSU, t_sconstSU. cbn [nth]. rewrite ESEED. reflexivity. }
    rewrite EK in BD3.
    exists (bv_unsigned s10).
    do 17 eexists. exists FR, fc, m3, (PSLSU 0).
    split.
    { unfold hregsSU, slregsSU, wz, SU_VH_END, SU_VH_OFF, SU_TR_FRAME. cbn [ac_sp ac_gp ac_cfg].
      rewrite !MState.Z_to_bv_bv_unsigned. fold usp. reflexivity. }
    split; [exact FRM|].
    split.
    {
      cbn [Z.eqb] in STC3.
      assert (HB4 : A + cap <= lo) by lia. assert (HB5 : A + cap <= AddrUS.img_lo \/ AddrUS.img_hi <= A) by lia.
      eapply (rephead_TSU st LB p A cap L AB lo usp (bv_unsigned gp) bitmap (t_sconstSU A L content config) _ config payload errv m m1 m2 m3 vjunk p1 p2 rest);
        [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | lia| lia| lia| lia| exact HB4| exact HB5| lia| unfold zlength; rewrite CLEN; lia| rewrite PLEN; unfold zlength in *; lia
        | exact MU1| exact WM1| exact MU2| exact WM2| exact MU3| exact WM3| exact VJ| exact LP1| exact LP2| exact STC3| exact HP3
        | exact AEFa| exact AEFb| exact LC2| exact LR2| exact EX2| exact SO| exact PAYB| exact CFGB| exact ERR| exact UP3| exact UR| exact SYZ
        | exact NRB| exact MI3| exact ST2| exact AUX]. }
    split.
    {
      split; [| split; [| split]].
      - exists scr. cbn [ac_sp]. unfold SU_TR_FRAME. fold usp. apply (T3f _ _ ltac:(apply (T2f _ _ SC); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - unfold SUCONSTS. cbn [ps_af ac_sp ac_k]. unfold SU_TR_FRAME, SU_BAND_OFF. fold usp. exact BD3.
      - exists line. cbn [ac_sp]. unfold SU_TR_FRAME, SU_S_OFF. fold usp. apply (T3f _ _ ltac:(apply (T2f _ _ LN); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia.
      - unfold sv_cellsSU. cbn [sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1 ac_sp]. unfold SU_TR_FRAME, SU_SAVES_OFF. fold usp.
        apply (T3f _ _ ltac:(apply (T2f _ _ SV); cbn; unfold PAEF_EXT, PAEF_BLOCK; lia)). cbn. unfold PDSL_STATICS. lia. }
    split.
    {
      unfold slots_invSU, t_sconstSU. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_k ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max]. fold c0.
      split; [exact C0R|]. split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact PLEN|]. split; [unfold zlength; rewrite CLEN; lia|].
      split. { unfold cfg_repeats. rewrite land3_mod4SU by exact C0R. lia. }
      split; [apply cfg_terse_testbitSU; exact C0R|]. split; [apply cfg_step_max_shiftlSU; exact C0R| reflexivity]. }
    split; [reflexivity|].
    split.
    {
      unfold spctx_okSU, suactx_ok. cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_cfg ac_pay ac_k pk_cfg blk_addr blk_size fst snd k_prog k_cfg k_repeats k_terse k_step_max t_sconstSU].
      unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME.
      split. { split; [exact SPF16|]. split; [exact CE|]. split; [lia|]. split; [lia|]. split; [exact AB47|]. split; [exact INB| reflexivity]. }
      split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|]. split; [exact CAP|].
      split; [exact FBP|]. split; [exact FBCF|]. split; [pose proof (Z.mod_pos_bound c0 4 ltac:(lia)); lia|].
      rewrite <- cfg_step_max_shiftlSU by exact C0R. pose proof (cfg_scale2_cases c0 C0R) as CC. unfold cfg_step_max.
      destruct CC as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }

    split; [eapply presSU_trans; [| eapply presSU_trans]|].
    - eapply (presSU_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP| exact CE| unfold SU_TR_FRAME; lia| exact MU1| exact WM1|].
      constructor; [left; cbn; unfold SU_TR_FRAME; lia| constructor].
    - eapply (presSU_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP1| exact CE| unfold SU_TR_FRAME; lia| exact MU2| exact WM2|].
      unfold PLIB_W_LO, PLIB_W_HI, PAEF_EXT, PAEF_BLOCK. constructor; [left; cbn; unfold SU_TR_FRAME; lia|]. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia| constructor].
    - eapply (presSU_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP2| exact CE| unfold SU_TR_FRAME; lia| exact MU3| exact WM3|].
      unfold PLIB_W_LO, PLIB_W_HI, PDSL_STATICS. constructor; [left; cbn; unfold SU_TR_FRAME; lia|]. constructor; [right; cbn; lia| constructor].
    - intros (saK & CK & AOKK). exists saK. split; [| exact AOKK].
      pose proof astr_winSUK as (AW1 & AW2).
      pose proof (astr_disjSUK _ _ DEXTSUK) as D1. pose proof (astr_disjSUK _ _ DBLKSUK) as D2.
      pose proof (astr_disjSUK _ _ DSTASUK) as D3.
      assert (SZ : Z.of_nat (cells_size [CB 40001 saK]) = 40001) by (rewrite cb_sizeSUK; exact of_nat_40001SUK).
      set (SA := SU_SC_ASTR) in *. clearbody SA.
      eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact CK| exact MU1| exact WM1| ]
        | exact MU2| exact WM2| ]| exact MU3| exact WM3| ];
        rewrite SZ; cbn; unfold PAEF_EXT, PAEF_BLOCK, PDSL_STATICS, PLIB_W_LO, PLIB_W_HI in *; lia.
  Qed.
End FrTSUK.
