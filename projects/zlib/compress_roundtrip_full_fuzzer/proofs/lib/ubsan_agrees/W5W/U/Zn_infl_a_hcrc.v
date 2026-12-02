(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's HCRC arm on the 1.3.1 UBSan
   round-trip image (ZL2W/RtImageU), at PATGz (W5N's decomposition of        's W5N/P/Zn_infl_a_hcrc.v, restated on
   the U register shapes ILOOP / ILOOPh / iscrh). U code:
   -         lwu flags; and 512; beqz to the              (FHCRC off);
   -        ..       : NEEDBITS(16): li 15; bltu (enough bits:        ); the loop         (beqz have to the leave
     stub        ; the UBSan next + 1 check; one byte); its exit          ;
   -        ..       : wrap & 4 (lbu), hold against the check's low 16 bits (lhu); BAD header crc mismatch        ;
   -        : INITBITS, next / have written back; the             : head is NULL, check = strm->adler =
     crc32(0, Z_NULL, 0) = 0 (the U crc32 contract), mode := TYPE (ra - 18),          .
   The model: W5N/P/Zn_gzh_model (image-free, live). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5N.P.Zn_gzh_model.   (* image-free: hc_ok, arm_HCRC_* *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_infl_loop0.  (* PC_HCRC *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_gz_kit.      (* zx8_lit / zx16_lit / zx32_lit *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(*          W5W's slia back over the W5U / W5V re-definitions (see W5W/U/Zg_infl_a_head.v) *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].

(* kitfix4 alias stage: Module CRK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit expanded *)
(* kitfix4 alias stage: Module CRU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top expanded *)

Definition PC_HC_NB : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x19ac)%Z).   (* FHCRC on: li a2,15 *)
Definition PC_HC_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x19c8)%Z).    (* the NEEDBITS(16) loop head: beqz a2 (have) *)
Definition PC_HC_J : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1a14)%Z).    (* past it: lbu a3,16(s11) (wrap) *)
Definition PC_HC_T : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1a38)%Z).    (* the tail: ld a0,48(s11) (head) *)

(** the loop's registers: a2 have, a3 / t0 next, a7 / a4 bits, s6 hold; s8 / s9 / s2 the loop's start *)
Definition HCL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h12 q = wz (ir_have r) /\ h13 q = wz (il_NI (ix_L X) + ir_next r) /\ h5 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h17 q = wz (ir_bits r) /\ h14 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** at PC_HC_J: a5 next, a2 have, a4 bits, s6 hold *)
Definition HCJ (X : ictx) (r0 r1 : iregs) (q : iscrh) : Prop :=
  h15 q = wz (il_NI (ix_L X) + ir_next r1) /\ h12 q = wz (ir_have r1) /\ h14 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** the canonical registers (ILOOP's, without a1): s1 out + put, a0 -2, s2 bits, s6 hold, s8 have, s9 next *)
Definition HCT (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r).

Lemma hc_loop : forall f X s c r0 r q ms,
  ILOOPh X (mkW s c r) PC_HC_L q ms -> HCL X r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 16 (mkW s c r)) PC_HC_J (HCJ X r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold HCL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E12 & E13 & E5 & E17 & E14 & E22 & E24 & E25 & E18 & E9 & E10). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_HC_L. ix_open XO.
  zs. br_cases K.
  - (* have 0: beqz to the leave stub         *)
    rewrite (NB_dry f 16 s c r) by lia.
    do 11 zs. rewrite land_ones32, shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 2 zs. zs. br_false.   (* add a3,a3,1; li a5,2; bltu a3,a5 (UBSan: next + 1 does not wrap) *)
    do 3 zs. clear RD. do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold HCL; hred; rewrite ?E1, ?E2, ?E5, ?E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold HCJ. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg.
Qed.

(** NEEDBITS(16) from         (FHCRC on) *)
Lemma hc_nb16 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HC_NB q ms -> HCT X r q ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_HC_J (HCJ X r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS Pin Pin1.
  unfold HCT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_HC_NB. ix_open XO. rewrite NB_top.
  zs. zs. br_cases K.   (* li a2,15; bltu a2,s2 *)
  -
    rewrite (NB_done 8 16 s c r) by lia.
    do 3 zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPh_intro; try reflexivity. exact HMEM.
    + unfold HCJ. hred. repeat split; ireg.
  - do 5 zs.
    eapply (hc_loop 8%nat X s c r r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HCL; hred; repeat split; ireg | exact XO
      | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** the tail from         (head NULL; check = strm->adler = crc32(0, Z_NULL, 0); mode TYPE) *)
Lemma hc_tail : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HC_T q ms -> HCT X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt usegs (fun ms' => IPOST X (hc_ok s c r) ms' /\ LINV X (wof (hc_ok s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM.
  unfold HCT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  clear RH Rin PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HC_T. zs. rewrite Phd. zs. br_true.   (* ld a0 head; beqz: head is NULL *)
  do 3 zs. zs.                                      (* li a0..a2 0; jal crc32 *)
  remember (wz (bv_unsigned (ix_sp X) + -256)) as spw eqn:Espw.
  assert (ESP : bv_unsigned spw = bv_unsigned (ix_sp X) + -256) by (rewrite Espw; apply unsigned_lit; lia).
  call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.crc32_null_specU 0 0 (ix_lo X)).
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  1:{ first [lia | eassumption | rewrite ESP; first [exact STK | unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.CRCU_FRAME; lia | lia]]. }
  lazymatch goal with H : stk usegs _ _ (bv_unsigned spw) |- _ => rewrite ESP in H; rename H into STK end.
  subst spw.
  do 10 zs.   (* ld ra; mv a1,a0; li a0,-2; add a2,ra,-18; sw mode; sd check; mv a3,s0; sd strm->adler; ld a1 flush;           *)
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists _, _. unfold hc_ok, icrc32_init. eapply ILOOP_intro; ired; [ireg .. |].
    close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + cbn [wof]. unfold hc_ok. left. eapply PATG_of_PATGz; [exact HP| reflexivity| reflexivity| reflexivity
      | right; split; [exact GZ| cbn; unfold icrc32_init; lia]| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..| exact HISR| bk_keep].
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
Lemma hc_check : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HC_J q ms -> HCJ X r r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt usegs (fun ms' => IPOST X (hc_res s c r) ms' /\ LINV X (wof (hc_res s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM.
  unfold HCJ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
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
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HC_J. rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.            (* lbu a3,16(s11) *)
  zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. br_false.   (* and 4; beqz *)
  rd_sub GA 40%nat 0%nat 2%nat. zs. clear RD.                             (* lhu a3,32(s11) *)
  zs. br_cases K; rewrite ?zx16_lit in K by lia.                          (* bne s6,a3 *)
  - (* BAD header crc mismatch (       ) *)
    replace (ir_hold r =? Z.land (is_check s) 65535) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET2; exact K).
    cbn [negb andb].
    do 10 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity
        | right; left; reflexivity| exact P6| reflexivity..| exact HISR| bk_keep].
  - (* equal: INITBITS, next / have written back (       ), then the tail *)
    replace (ir_hold r =? Z.land (is_check s) 65535) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET2; exact K).
    cbn [negb andb].
    do 4 zs.
    eapply (hc_tail X s c (irset_bits (irset_hold r 0) 0)).
    + eapply ILOOPh_intro; try reflexivity. close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + unfold HCT. hred. ired. repeat split; ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_regs; [exact HP| reflexivity| reflexivity| reflexivity| intros E; rewrite HM in E; discriminate E].
    + exact HM.
Qed.

(** the HCRC arm from         at the canonical registers without a1 (the dispatch's; COMMENT's fall-through leaves the
    mode value in a1), at PATGz *)
Lemma hc_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HCRC q ms -> HCT X r q ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt usegs (fun ms' => IPOST X (arm_HCRC (mkW s c r)) ms' /\ LINV X (wof (arm_HCRC (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP HM.
  unfold HCT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & ->).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PFB & PBK). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r] in *. hred.
  pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
  unfold PC_HCRC. zs. zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [F0|F1].
  - (* FHCRC off: beqz to the              *)
    rewrite (arm_HCRC_skip_run s c r F0).
    rewrite ?F0. zs. br_true.
    eapply (hc_tail X s c r);
      [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HCT; hred; repeat split; ireg | exact XO | exact HREGS | exact HP | exact HM].
  - (* FHCRC on: NEEDBITS 16, then the check *)
    zs. br_false.
    eapply evt_cut.
    { eapply (hc_nb16 X s c r);
        [eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold HCT; hred; repeat split; ireg | exact XO | exact HREGS | exact Pin | exact Pin1]. }
    intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
    2:{ rewrite (arm_HCRC_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
        destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
    rewrite (arm_HCRC_res s c r r1 F1 EN).
    destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
    rewrite EN in EN'. injection EN' as <-.
    destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
    assert (HP1 : PATGz X (mkW s c r1)) by (eapply PATGz_regs; [exact HP| assumption| assumption| assumption| intros E; rewrite HM in E; discriminate E]).
    assert (HQ1 : HCJ X r1 r1 q1) by (unfold HCJ in *; rewrite EPUT; exact HQ).
    exact (hc_check X s c r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 HM).
Qed.

(** the HCRC arm from its dispatch entry, at PATGz *)
Lemma arm_HCRC_okz : forall flush, arm_stmtz flush HCRC PC_HCRC arm_HCRC.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  destruct (ILOOPh_of_ILOOP X (mkW s c r) PC_HCRC _ x12 ms HL) as (q & HLh & _ & _ & HH).
  unfold hhome in HH. cbn [w_r] in HH. destruct HH as (H9 & H10 & _ & _ & H18 & H22 & H24 & H25).
  exact (hc_core X s c r q ms HLh ltac:(unfold HCT; repeat split; assumption) XO HREGS HP HM).
Qed.
