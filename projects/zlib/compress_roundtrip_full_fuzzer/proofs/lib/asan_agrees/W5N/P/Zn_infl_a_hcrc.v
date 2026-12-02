(* W5N (                  , N6: gzip and auto-detect). NEW. inflate's HCRC arm on rt292, at PATGz:
   -        : FHCRC off (flags & 0x200 = 0) goes to the tail;
   -        ..       : NEEDBITS 16 (the LENGTH loop's shape, Zg_infl_a_check.length_loop);
   -        ..       : wrap & 4, then hold against the check's low 16 bits; BAD header crc mismatch at        ;
   -        ..        (the tail): INITBITS; head is NULL; check = strm->adler = crc32(0, Z_NULL, 0) = 0; mode TYPE.
   The model: Zn_gzh_model.arm_HCRC_* . The post is PATG (TYPE), or PATGz (BAD), or the NEEDBITS leave at PATGz. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_crc_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gz_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_gzh_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zn_infl_loop0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2C Require Import Crc32Null.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition PC_HCRC_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0x135c)%Z).
Definition PC_HCRC_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x1368)%Z).
Definition PC_HCRC_J : Z := (symaddr (Symbols.Plain.s_inflate + 0x13a0)%Z).
Definition PC_HCRC_T : Z := (symaddr (Symbols.Plain.s_inflate + 0x13bc)%Z).

Lemma hcrc_loop : forall f X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_HCRC_L q ms -> sc14 q = wz (ir_bits r) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 16 (mkW s c r)) PC_HCRC_J
               (fun r1 q1 => sc12 q1 = v12 /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E14 E26 E12 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x14 x26 v12.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_HCRC_L. ix_open XO.
  zs. br_cases K.
  -
    rewrite (NB_dry f 16 s c r) by lia.
    zs.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    do 2 zs.
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc14]; rewrite E6; ireg | cbn [sc26]; rewrite E1; ireg | reflexivity
                 | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc12 sc26 sc27]. rewrite E1. split; [reflexivity| split; ireg].
Qed.

Lemma hcrc_nb16 : forall X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_HCRC_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  evt psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_HCRC_J (fun r1 q1 => sc12 q1 = v12
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E26 E12 XO HREGS Pin Pin1.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 v12.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_HCRC_NB. ix_open XO. rewrite NB_top.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 16 s c r) by lia.
    zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPg_intro; ired; [ireg .. |]. exact HMEM.
    + cbn [sc12 sc26 sc27]. repeat split; reflexivity.
  - zs.
    eapply (hcrc_loop 8%nat X s c r (mkSC x5 x6 x7 x8 x12 (wz 15) (wz (ir_bits r)) x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
      | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** the tail from         (head NULL; check = strm->adler = crc32(0, Z_NULL, 0); mode TYPE); the check path
    does INITBITS (       ) before it *)
Lemma hcrc_tail : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HCRC_T q ms -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt psegs (fun ms' => IPOST X (hc_ok s c r) ms' /\ LINV X (wof (hc_ok s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E27 XO HREGS HP HM.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  clear RH Rin PL PHD HREGS.
  iarm_openg HL. subst x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HCRC_T. zs. zs. rewrite Phd. zs. br_true.
  do 3 zs. zs.
  call (crc32_null_spec). 1:{ eassumption. }
  do 13 zs.
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists. unfold hc_ok, icrc32_init. eapply ILOOP_intro; ired; [ireg .. |].
    close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + cbn [wof]. unfold hc_ok. left. eapply PATG_of_PATGz; [exact HP| reflexivity| reflexivity| reflexivity
      | right; split; [exact GZ| cbn; unfold icrc32_init; lia]| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact HISR.
Qed.

(** past NEEDBITS 16 *)
Definition hc_res (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_check s) 65535)
  then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)
  else hc_ok s c (irset_bits (irset_hold r1 0) 0).

Lemma arm_HCRC_res : forall s c r r1, Z.land (is_flags s) 512 <> 0 -> NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_HCRC (mkW s c r) = hc_res s c r1.
Proof.
  intros s c r r1 Hf HN. unfold hc_res.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W|W]; [cbn [negb andb]; apply arm_HCRC_ok_run; [exact Hf| exact HN| left; exact W]|].
  destruct (Z.eqb_spec (ir_hold r1) (Z.land (is_check s) 65535)) as [K|K]; cbn [negb andb].
  - apply arm_HCRC_ok_run; [exact Hf| exact HN| right; exact K].
  - apply arm_HCRC_bad; assumption.
Qed.

(** from         past NEEDBITS 16: wrap & 4 is on (wrap 6 / 7), hold against the check's low 16 bits *)
Lemma hcrc_check : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HCRC_J q ms -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt psegs (fun ms' => IPOST X (hc_res s c r) ms' /\ LINV X (wof (hc_res s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E27 XO HREGS HP HM.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (ET2 : is_check s mod 2 ^ 16 = Z.land (is_check s) 65535).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  clear RH Rin PL PHD.
  unfold hc_res. rewrite W4. change (negb (4 =? 0)) with true. cbn [andb].
  iarm_openg HL. subst x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HCRC_J. rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.
  zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. br_false.
  rd_sub GA 40%nat 0%nat 2%nat. zs. clear RD.
  zs. br_cases K; rewrite ?zx16_lit in K by lia.
  - (* hold is not the header crc's low 16 bits: BAD header crc mismatch (       ) *)
    replace (ir_hold r =? Z.land (is_check s) 65535) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET2; exact K).
    cbn [negb andb].
    do 7 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity
        | right; left; reflexivity| exact P6| reflexivity..| exact HISR].
  - (* equal: INITBITS (       ), then the tail *)
    replace (ir_hold r =? Z.land (is_check s) 65535) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET2; exact K).
    cbn [negb andb].
    zs. zs.
    eapply (hcrc_tail X s c (irset_bits (irset_hold r 0) 0) (mkSC _ _ _ _ _ _ _ _ _ _ _ (wz (il_NI (ix_L X) + ir_next r)) _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |]. close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + reflexivity.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_regs; [exact HP| reflexivity| reflexivity| reflexivity| intros E; rewrite HM in E; discriminate E].
    + exact HM.
Qed.

(** the HCRC arm from         at any registers (the dispatch's, or COMMENT's fall-through), at PATGz *)
Lemma hcrc_core : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HCRC q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt psegs (fun ms' => IPOST X (arm_HCRC (mkW s c r)) ms' /\ LINV X (wof (arm_HCRC (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
  unfold PC_HCRC. zs. zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [F0|F1].
  - (* FHCRC off: straight to the tail (       ,        ) *)
    rewrite (arm_HCRC_skip_run s c r F0).
    rewrite F0. zs. br_false. zs. zs.
    eapply (hcrc_tail X s c r (mkSC x5 x6 x7 x8 _ _ x14 x15 x16 x17 _ _ x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM].
  - (* FHCRC on: NEEDBITS 16, then the check *)
    zs. br_true.
    eapply evt_cut.
    { eapply (hcrc_nb16 X s c r (mkSC x5 x6 x7 x8 _ _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
        [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact Pin | exact Pin1]. }
    intros ms1 [(r1 & q1 & EN & HJ & E12 & E26 & E27)|(r1 & EN & HLV)].
    2:{ rewrite (arm_HCRC_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
        destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
    rewrite (arm_HCRC_res s c r r1 F1 EN).
    destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
    rewrite EN in EN'. injection EN' as <-.
    destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
    assert (HP1 : PATGz X (mkW s c r1)) by (eapply PATGz_regs; [exact HP| assumption| assumption| assumption| intros E; rewrite HM in E; discriminate E]).
    exact (hcrc_check X s c r1 q1 ms1 HJ E27 XO HREGS1 HP1 HM).
Qed.

(** the HCRC arm from its dispatch entry, at PATGz *)
Lemma arm_HCRC_okz : forall flush, arm_stmtz flush HCRC PC_HCRC arm_HCRC.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  eapply (hcrc_core X s c r (mkSC x5 x6 x7 (wz (-3)) x12 x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
    [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM].
Qed.
