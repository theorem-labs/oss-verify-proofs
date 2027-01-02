(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (                  , DEV;                     ): the 1.3.1 W5W text W5W/Zg_infl_a_type.v re-based onto route Z's 1.4 W5U/U text W5U/Zg_infl_a_type.v by declaration blocks (base = the 1.3.1 U text W5V/Zg_infl_a_type.v). NOT A DELIVERABLE until checked. *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_infl_a_type.v md5                                  over W5R/P/Zg_infl_a_type.v) on W5V/U/Zg_infl_a_type.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                        md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* w5u-carry (       ): U/Zg_infl_a_type.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_TYPE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].


Lemma bk_to1050 : forall s s', bk_ok s -> is_back s' = is_back s -> bkmax (is_mode s') = 1050 -> bk_ok s'.
Proof. intros s s' B E H. unfold bk_ok in *. rewrite E, H. pose proof (bkmax_range (is_mode s)). lia. Qed.
Local Ltac bk_t := let B := fresh "B" in intro B; refine (bk_to1050 _ _ B _ _); [reflexivity | vm_compute; reflexivity].

Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition PC_TYPEDO_NB : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x60c)%Z).
Definition PC_TYPEDO_J : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x64c)%Z).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma typedo_nb3 : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_TYPEDO_NB x26 x12 ms -> ix_ok X -> REGS c r -> PATG X (mkW s c r) -> ir_bits r < 8 ->
  evt usegs (NBJ X s c r 3 PC_TYPEDO_J x26) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS HP MFB.
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_TYPEDO_NB. ix_open XO.
  do 2 zs. br_cases K.
  -
    apply evt_done. left. exists r, (wz 2). split; [|split].
    + rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + left. split; [reflexivity| lia].
    + eapply ILOOP_intro; ired; [ireg .. |]. exact HMEM.
  - zs. br_cases K2.
    +
      assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
      pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      do 2 zs. gT.
      zs. clear RD. do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite lor8_small by lia.
      apply evt_done. left. eexists (pullr c r), _. split; [|split].
      * rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (ir_have r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
      * right. split; [reflexivity| lia].
      * eapply ILOOP_intro; pullr_rw c r; ired; [ireg .. |].
        eapply IMEM_regs; [exact HMEM| reflexivity..].
    +
      do 4 zs.
      apply evt_done. right. exists r. split; [|split].
      * rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (ir_have r =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
      * left. reflexivity.
      * eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.
Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
Local Ltac close_memL j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEML_intro; inorm;
  [ eexists _, j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma typedo_core : forall flush X w x26 x12 ms,
  ix_flush X = flush -> 0 <= flush <= 6 ->
  ILOOP X w PC_TYPEDO x26 x12 ms -> ix_ok X -> WINV w -> PATG X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  evt usegs (fun ms' => IPOST X (arm_TYPEDO ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] x26 x12 ms EF RF HL XO HW HP HM.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (Pf0 : FLW (is_wrap s) (is_flags s) (is_check s)).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{
      rewrite (arm_TYPEDO_last flush s c r L1).
      assert (L1' : is_last s = 1) by (destruct PL; [contradiction| assumption]).
      clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HM HREGS.
      iarm_open HL. ix_open XO.
      pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
      pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
      open_IST ST. open_isA GA. open_izs ZS. ifineS m.
      unfold PC_TYPEDO. zs. rewrite L1'. zs. br_false.
      do 6 zs. rewrite (land63_small (Z.land (ir_bits r) 7)) by (pose proof (land7_range (ir_bits r)); lia).
      rewrite land_m8_u64 by lia. pose proof (land7_le (ir_bits r) ltac:(lia)) as L7.
      itr_groups MUf WMf.
      apply evt_done. split.
      - cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      - cbn [wof]. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold CHECK, FLAGS, HCRC; cbn; lia| reflexivity.. | idtac | bk_t].
        exact HISR. }

  eapply evt_cut.
  { destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_TYPEDO. zs. rewrite L0. zs. br_true.
    eapply (typedo_nb3 X s c r x26); [eapply ILOOP_intro; ired; [ireg .. | exact HMEM] | exact XO | exact HREGS | exact HP | exact MFB]. }
  intros ms1 [(r1 & x12' & EN & HR1 & HJ)|(r1 & EN & HR1 & HLV)].
  2:{
      rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply PATG_regs; [exact HP| reflexivity..]]. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (R1 : 3 <= ir_bits r1 < 64 /\ 0 <= ir_hold r1 < 2 ^ ir_bits r1 /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_left r1 = ir_left r).
  { destruct HR1 as [[-> H3]|(-> & H1 & H2)]; [split; [lia|]; split; [exact RH|]; repeat split; reflexivity|].
    pullr_rw c r. pose proof (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH) as PR.
    split; [lia|]. split; [exact PR|]. repeat split; reflexivity. }
  destruct R1 as (RB1 & RH1 & EP1 & EO1 & EL1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN RB1 RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (RH164 : 0 <= ir_hold r1 < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH1)|]. apply Z.pow_le_mono_r; lia. }
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  assert (HISR' : forall M, ISR (iset_mode (iset_last s v) M)) by (intros M; destruct HISR as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (destruct HISR as [_ H2]; split; [cbn; lia| exact H2]).
  clear HL RH RH1 HCORE HMF HWF HWB Rin Pfl PL PHD HR1 HM HISR EN RBy HREGS.
  iarm_open HJ. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_TYPEDO_J. do 3 zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et.
  do 3 zs. br_cases K; rewrite ?signed_wz in K by lia.
  -
    do 2 zs. br_cases K2.
    +
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
      do 5 zs. do 4 zs. rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity.. | idtac | bk_t]. apply HISR'.
    +
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with true by (symmetry; apply Z.eqb_eq; lia).
      do 3 zs. do 4 zs. rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold TABLE, FLAGS, HCRC; cbn; lia| reflexivity.. | idtac | bk_t]. apply HISR'.
  - zs. br_cases K2.
    +
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with true by (symmetry; apply Z.eqb_eq; lia).
      (* [14] pc-inflate 11-11: route Z's 1.4 walk of the fixed-table branch (the UBSan null checks at         and the
         1.4 head cells), with W's isA cells (reqwrap / reqbits fields) and W's W6 split at the flush test *)
      zs. zs. ustep (symaddr (Symbols.Ubsan.s_inflate_fixed + 0x38)%Z). ustep (symaddr (Symbols.Ubsan.s_inflate_fixed + 0x38)%Z). ustep (symaddr (Symbols.Ubsan.s_inflate_fixed + 0x38)%Z). do 9 zs.
      destruct (le8_of_bytes (le4 (wz (is_lenbits s)) ++ le4 (wz (is_distbits s))) ltac:(rewrite length_app, !length_le4; reflexivity)) as (zz & _ & Hzz).
      eapply (rw_cells_recast _ _ _
        [C8 (wz (il_S (ix_L X))); C4 (wz (is_mode s)); C4 (wz v); C4 (wz (is_wrap s)); C4 (wz (is_reqwrap s)); C4 (wz (is_havedict s)); C4 (wz (is_flags s)); C4 (wz (is_dmax s)); C4 (wz 0);
         C8 (wz (is_check s)); C8 (wz (is_total s)); C8 (wz (is_head s)); C4 (wz (is_reqbits s)); C4 (wz (is_wbits s)); C4 (wz (is_wsize s)); C4 (wz (is_whave s)); C4 (wz (is_wnext s)); C4 (wz 0);
         C8 (wz (win_addr (ix_L X) (is_window_blk s))); C8 (wz (is_hold s)); C4 (wz (is_bits s)); C4 (wz (is_length s)); C4 (wz (is_offset s)); C4 (wz (is_extra s));
         C8 (wz Z_LENFIX); C8 (wz Z_DISTFIX); C8 (wz zz);
         C4 (wz (is_ncode s)); C4 (wz (is_nlen s)); C4 (wz (is_ndist s)); C4 (wz (is_have s)); C8 (wz (il_As (ix_L X) + 1384 + 4 * is_next s))]) in GA.
      2:{ cbn [cells_wf cell_wf]; repeat split. }
      2:{ cbn [cells_bytes cbytes]; rewrite Hzz, <- !app_assoc; reflexivity. }
      zs.
      eapply (rw_cells_recast _ _ _
        [C8 (wz (il_S (ix_L X))); C4 (wz (is_mode s)); C4 (wz v); C4 (wz (is_wrap s)); C4 (wz (is_reqwrap s)); C4 (wz (is_havedict s)); C4 (wz (is_flags s)); C4 (wz (is_dmax s)); C4 (wz 0);
         C8 (wz (is_check s)); C8 (wz (is_total s)); C8 (wz (is_head s)); C4 (wz (is_reqbits s)); C4 (wz (is_wbits s)); C4 (wz (is_wsize s)); C4 (wz (is_whave s)); C4 (wz (is_wnext s)); C4 (wz 0);
         C8 (wz (win_addr (ix_L X) (is_window_blk s))); C8 (wz (is_hold s)); C4 (wz (is_bits s)); C4 (wz (is_length s)); C4 (wz (is_offset s)); C4 (wz (is_extra s));
         C8 (wz Z_LENFIX); C8 (wz Z_DISTFIX); C4 (wz 9); C4 (wz 5);
         C4 (wz (is_ncode s)); C4 (wz (is_nlen s)); C4 (wz (is_ndist s)); C4 (wz (is_have s)); C8 (wz (il_As (ix_L X) + 1384 + 4 * is_next s))]) in GA.
      2:{ cbn [cells_wf cell_wf]; repeat split. }
      2:{ cbn [cells_bytes cbytes]; rewrite le8_fixed_bits; rewrite <- !app_assoc; reflexivity. }
      destruct (Z.eq_dec flush 6) as [E6|N6].
      * (* W6: Z_TREES leaves after the fixed tables and DROPBITS 2. [14] the walk to the flush test is route Z's 9 steps;
           the leave tail after it is W's (to be re-counted at 1.4). *)
        replace (flush =? Z_TREES) with true by (symmetry; apply Z.eqb_eq; unfold Z_TREES; lia).
        do 9 zs. br_false. do 6 zs. rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
        itr_groups MUf WMf.
        apply evt_done. split.
        -- cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
           close_memL j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold LEN_, FLAGS, HCRC; cbn; lia| reflexivity.. | idtac | bk_t]. exact HISRf.
      * replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
        do 9 zs. br_true. do 3 zs. rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.   (* [14] route Z's walk *)
        itr_groups MUf WMf.
        apply evt_done. split.
        -- cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold LEN_, FLAGS, HCRC; cbn; lia| reflexivity.. | idtac | bk_t]. exact HISRf.
    +
      replace (t =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      do 3 zs. do 4 zs. rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold STORED, FLAGS, HCRC; cbn; lia| reflexivity.. | idtac | bk_t]. apply HISR'.
Qed.

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma arm_TYPEDO_ok : forall flush, 0 <= flush <= 6 -> arm_stmtg flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush).
Proof. intros flush RF X w x12 ms EF HL XO HW _ HP HM. exact (typedo_core flush X w _ x12 ms EF RF HL XO HW HP (or_intror HM)). Qed.

(* W6: at Z_BLOCK / Z_TREES the TYPE arm leaves at once: 40(sp) holds flush - 5, `bgeu a3, 2` falls through to
   `         `, `ld s0, 64(sp)` (ret), PC_LEAVE. *)
Lemma type_leave : forall flush X w x8 x12 ms,
  ix_flush X = flush -> 5 <= flush <= 6 ->
  ILOOP X w PC_TYPE x8 x12 ms -> PATG X w ->
  evt usegs (fun ms' => IPOST X (arm_TYPE ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] x8 x12 ms EF RF HL HP.
  assert (EA : arm_TYPE ivar_ref flush (mkW s c r) = ALeave (mkW s c r)).
  { unfold arm_TYPE. cbn [iv_flush_exits ivar_ref andb].
    destruct (Z.eq_dec flush 5) as [E5|N5].
    - replace (flush =? Z_BLOCK) with true by (symmetry; apply Z.eqb_eq; unfold Z_BLOCK; lia). reflexivity.
    - replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
      replace (flush =? Z_TREES) with true by (symmetry; apply Z.eqb_eq; unfold Z_TREES; lia). reflexivity. }
  rewrite EA. cbn [IPOST wof].
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM).
  pose proof HMEM as ((j0 & jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_s w_c w_r] in *.
  unfold PC_TYPE. do 3 zs. rewrite EF. if_cases K; zify_cond K; rewrite ?land_ones64 in K by lia; [exfalso; lia| clear K].
  do 3 zs. apply evt_done. split; [| exact HP].
  eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma type_core : forall flush X w x26 x12 ms,
  ix_flush X = flush -> 0 <= flush <= 6 ->
  ILOOP X w PC_TYPE x26 x12 ms -> ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = TYPE ->
  evt usegs (fun ms' => IPOST X (arm_TYPE ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X w x26 x12 ms EF RF6 HL XO HW HP HM.
  destruct (Z_le_gt_dec flush 4) as [RF4|R5]; [| exact (type_leave flush X w x26 x12 ms EF ltac:(lia) HL HP)].
  assert (RF : 0 <= flush <= 4) by lia.
  assert (EA : arm_TYPE ivar_ref flush w = arm_TYPEDO ivar_ref flush w).
  { unfold arm_TYPE. cbn [iv_flush_exits ivar_ref andb].
    replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
    replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia). reflexivity. }
  rewrite EA.
  eapply (evt_cut usegs (ILOOP X w PC_TYPEDO x26 (wz 2))); [| intros ms1 H1; exact (typedo_core flush X w _ _ ms1 EF RF6 H1 XO HW HP (or_introl HM))].
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM).
  pose proof HMEM as ((j0 & jf & FRM) & _). unfold iframe_cells in FRM.
  unfold PC_TYPE. do 3 zs. rewrite EF. if_cases K; zify_cond K; rewrite land_ones64_neg in K by lia; [clear K| exfalso; lia].
  apply evt_done. eapply ILOOP_intro; try reflexivity; [rewrite EF; reflexivity| exact HMEM].
Qed.

(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma arm_TYPE_ok : forall flush, 0 <= flush <= 6 -> arm_stmtg flush TYPE PC_TYPE (arm_TYPE ivar_ref flush).
Proof. intros flush RF X w x12 ms EF HL XO HW _ HP HM. exact (type_core flush X w _ x12 ms EF RF HL XO HW HP HM). Qed.

