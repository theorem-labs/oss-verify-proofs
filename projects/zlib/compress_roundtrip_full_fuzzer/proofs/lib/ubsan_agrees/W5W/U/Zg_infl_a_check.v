(* W5W at 1.4 (pc-inflate           , DEV, route Z): the world's (r7 w14u8rw) text with its 5 pc Definitions moved
   rt131 -> rt14 by the linked map                                  (                       ; N1EQ / N2EQ pairs only,
   0 unresolved), for the 1.4 W5W kits (u14/ovl-w1). The pcs in the comments below are the 1.3.1 ones. *)
(* W5W (                  , the UBSan bridge, my gzip-header family): inflate's CHECK and LENGTH arms on the 1.3.1
   UBSan round-trip image (ZL2W/RtImageU, ELF         ) at every wrap: raw 0, zlib 5, gzip 6, auto 7 (W5N's N6 / N7
   decomposition of        's W5N/P/Zg_infl_a_check.v md5                                 , restated on the U register
   shapes ILOOP / ILOOPh / iscrh). Replaces frz-w1's text (md5                                 ), whose
   length_loop / length_nb32 / length_gz_tail / length_gz_from_nb / check_mid / check_tail_z / check_tail_gz stated
   the DEV shim's plain ILOOPg.
   U pcs: CHECK         (lw wrap; beqz ->         raw: mode := LENGTH at        , then LENGTH), its NEEDBITS(32) loop
          , past it         (totals; wrap & 4; out == 0; flags: crc32         / adler32        ), the compare        
   (flags: hold / ZSWAP32(hold) against the check), then INITBITS, mode := LENGTH (ra - 2) and LENGTH         (wrap,
   flags:         DONE; else NEEDBITS(32) at         and the length check at        ).
   The walks follow the U walks of the same code in the 1.3.1 UBSan dict tree (grade-infra
                                                U/Zg_infl_a_check.v md5            , inflate relocated -0xd74). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zg_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_LENGTH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_CHECK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_adler32.   (* as frz-w1: adler32_stmt is W5U's (the top's ADLER32) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_gz_pure.   (* [N6] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.FillWinModel.   (* [N6] crc32_upd_range, arr_slice_In; qualified *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.   (* Z_CRC32 =         *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.   (* the U crc32 contract crc32_specU *)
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

(** the U crc32 contract (W5W/GzUW, the gzio UBSan walk moved to RtImageU) in adler32_call's shape: len apart *)
Lemma crc32_callU : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (crc B len lo : Z) (d : list byte),
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at usegs m B d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt usegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.Z_CRC32) fc None m (seg_rom usegs)).
Proof. intros. subst. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.crc32_specU; assumption. Qed.

Definition PC_CHECK_J : Z := (symaddr (Symbols.Ubsan.s_inflate + 0xfa8)%Z).   (* past CHECK's NEEDBITS(32): ld a7,112(sp) *)
Definition PC_CHECK_T : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x15ac)%Z).   (* the compare: lw a4,24(s11) (flags) *)
Definition PC_CHECK_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x4f8)%Z).   (* CHECK's NEEDBITS loop head: bnez s10 *)

(** wraps 5..7 all have bit 2: inflate.c's (state->wrap & 4) *)
Lemma land4_567 : forall w, 5 <= w <= 7 -> Z.land w 4 = 4.
Proof. intros w H. assert (E : w = 5 \/ w = 6 \/ w = 7) by lia. destruct E as [E|[E|E]]; subst w; reflexivity. Qed.

(** the same on the wrap cell's low byte (                                   ) *)
Lemma land4_zx8_567 : forall w, 5 <= w <= 7 -> Z.land (bv_unsigned (zx8 (Z_to_bv 64 w))) 4 = 4.
Proof. intros w H. assert (E : w = 5 \/ w = 6 \/ w = 7) by lia. destruct E as [E|[E|E]]; subst w; reflexivity. Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(** LENGTH *)

(** [N6] the zlib case (flags 0) of LENGTH at every wrap 5..7:         lw wrap, beqz not taken, lw flags, beqz to
            (DONE), then the leave *)
Lemma arm_LENGTH_z : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_LENGTH (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENGTH ->
  is_flags (w_s w) = 0 ->
  is_wrap (w_s w) <> 0 ->   (* [N7] raw is the caller's *)
  evt usegs (fun ms' => IPOST X (arm_LENGTH w) ms' /\ PATG X (wof (arm_LENGTH w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM Pf0 HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  rewrite (arm_LENGTH_skip s c r (or_intror Pf0)). unfold done_w.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. ifine m.
  unfold PC_LENGTH. zs. zs. br_false. zs. rewrite Pf0. zs. br_true.
  do 9 zs.
  itr_groups MUf WMf.
  apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| left; left; exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact HISR| bk_keep]].
  cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
  apply IMEML_intro; inorm.
  + exists (wz (ir_ret r)), j0, jf. exact FRM.
  + exact STK.
  + exact ZS.
  + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
  + exact IN.
  + unfold iout. exact OUT.
  + eassumption.
  + exact MU.
  + exact WM.
Qed.

(** [N7] LENGTH at wrap 0 (raw): `if (state->wrap && state->flags)` takes its first beqz (        to        ), then
    DONE and the leave *)
Lemma arm_LENGTH_raw : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_LENGTH (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENGTH ->
  is_wrap (w_s w) = 0 ->
  evt usegs (fun ms' => IPOST X (arm_LENGTH w) ms' /\ PATG X (wof (arm_LENGTH w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  assert (Pfr : FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENGTH_skip s c r (or_introl HW0)). unfold done_w.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. ifine m.
  unfold PC_LENGTH. zs. rewrite ?HW0. zs. br_true.
  do 9 zs.
  itr_groups MUf WMf.
  apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pfr| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact HISR| bk_keep]].
  cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
  apply IMEML_intro; inorm.
  + exists (wz (ir_ret r)), j0, jf. exact FRM.
  + exact STK.
  + exact ZS.
  + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
  + exact IN.
  + unfold iout. exact OUT.
  + eassumption.
  + exact MU.
  + exact WM.
Qed.

(** [N6] LENGTH at a gzip stream (flags GZS): the trailer's NEEDBITS(32) (       ..       , its loop at        ), then
    the length check against total's low 32 bits (       ..       ): DONE (       ) or BAD (       , incorrect length
    check). The U walk is a unit (DEV stub here). *)
Local Ltac close_mem_L j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

Definition PC_LEN_L : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1640)%Z).   (* LENGTH's NEEDBITS(32) loop head: beqz a2 (have) *)
Definition PC_LEN_J : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x1690)%Z).   (* past it: and a5,a5,4 *)

(** the registers in LENGTH's NEEDBITS(32) loop: a2 have, a1 / t0 next, a7 / a6 bits, s6 hold, a5 the wrap word (read
    again at        ); s8 / s9 / s2 the loop's start (have / next / bits), which the leave stub         reads *)
Definition LNL (X : ictx) (v15 : word) (r0 r : iregs) (q : iscrh) : Prop :=
  h12 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h5 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h17 q = wz (ir_bits r) /\ h16 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h15 q = v15
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

(** at PC_LEN_J: a4 next, a2 have, a6 bits, s6 hold, a5 the wrap word *)
Definition LNJ (X : ictx) (v15 : word) (r0 r1 : iregs) (q : iscrh) : Prop :=
  h14 q = wz (il_NI (ix_L X) + ir_next r1) /\ h12 q = wz (ir_have r1) /\ h16 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1)
  /\ h15 q = v15 /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

Lemma length_loop : forall f X s c r0 r q v15 ms,
  ILOOPh X (mkW s c r) PC_LEN_L q ms -> LNL X v15 r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 32 (mkW s c r)) PC_LEN_J (LNJ X v15 r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] v15 ms HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold LNL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E12 & E11 & E5 & E17 & E16 & E22 & E15 & E24 & E25 & E18 & E9 & E10). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_LEN_L. ix_open XO.
  zs. br_cases K.
  - (* have 0: beqz to the leave stub         *)
    rewrite (NB_dry f 32 s c r) by lia.
    do 11 zs. rewrite land_ones32, shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 2 zs. gT. do 3 zs. clear RD. do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    +
      rewrite (NB_pull f 32 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold LNL; hred; rewrite ?E1, ?E2, ?E5, ?E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 32 s c r) by lia. rewrite (NB_done f 32 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold LNJ. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg.
Qed.

(** LENGTH's trailer NEEDBITS(32) from the arm's entry (any s10: CHECK's tail falls in with s10 = have) at a gzip
    stream:         lw wrap, beqz not taken, lw flags, beqz not taken, then 32 bits or the loop *)
Lemma length_nb32 : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_LENGTH x26 x12 ms -> ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  WRAPOK (is_wrap s) -> GZF (is_flags s) ->
  evt usegs (NBGq X s c (NEEDBITS 32 (mkW s c r)) PC_LEN_J (LNJ X (wz (is_wrap s)) r)) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS Pin Pin1 Pw GF.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct GF as (GF1 & GF2 & GF3).
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & jf & FRM) & _ & [_ ST] & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  open_IST ST. open_isA GA. cbn [w_s] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_LENGTH. ix_open XO. rewrite NB_top.
  zs. zs. br_false.
  zs. zs. br_false.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 32 s c r) by lia.
    do 3 zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPh_intro; ired; [ireg .. |]. exact HMEM.
    + unfold LNJ. hred. repeat split; ireg.
  - do 5 zs.
    eapply (length_loop 8%nat X s c r r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold LNL; hred; repeat split; ireg | exact XO
      | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** the length check against total's low 32 bits (       ..       ): DONE and the leave (       ) or BAD, incorrect
    length check (       ) *)
Lemma length_tail : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_LEN_J q ms -> LNJ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> GZS (is_flags s) (is_check s) -> 32 <= ir_bits r -> WRAPOK (is_wrap s) ->
  evt usegs (fun ms' => IPOST X (lgz_res s c r) ms' /\ PATG X (wof (lgz_res s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP GZ HB32 Pw.
  unfold LNJ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & ->).
  pose proof HP as (Pw' & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WL4 : Z.land (is_wrap s) 4 = 4) by (apply land4_567; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold lgz_res. rewrite WL4. change (negb (4 =? 0)) with true. cbn [andb].
  unfold PC_LEN_J. zs. rewrite ?WLm, ?WL4. zs. zs. br_false.   (* and a5,a5,4; mv a3,s0; beqz a5 *)
  rd_sub GA 48%nat 0%nat 4%nat. zs. clear RD.                    (* [14] total at 48 (1.3.1: 40): its low word *)
  assert (ET : bv_unsigned (wz (is_total s)) mod 2 ^ 32 = Z.land (is_total s) 4294967295).
  { rewrite Z_to_bv_unsigned. change (bv_wrap 64 (is_total s)) with (is_total s mod 2^64).
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    rewrite (Z.mod_eq (is_total s) (2^64)) by lia.
    replace (is_total s - 2 ^ 64 * (is_total s / 2 ^ 64)) with (is_total s + (- (2^32 * (is_total s / 2^64))) * 2^32) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  zs. zs. br_cases K.                                             (* ld a1,136(sp); beq s6,a5 *)
  -
    replace (ir_hold r =? Z.land (is_total s) 4294967295) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET; exact K). cbn [negb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. unfold done_w, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HDR.r00. eapply ILEAVE_intro; ired; [ireg .. |].
      apply IMEML_intro; inorm.
      * eexists _, j0, jf. exact FRM.
      * exact STK.
      * eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
      * constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      * exact IN.
      * unfold iout. exact OUT.
      * eassumption.
      * exact MU.
      * exact WM.
    + cbn [wof]. unfold done_w, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HDR.r00. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold DONE, FLAGS, HCRC; cbn; lia
                                                        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity| | bk_keep]. exact HISR.
  -
    replace (ir_hold r =? Z.land (is_total s) 4294967295) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET; exact K). cbn [negb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem_L j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold BAD, FLAGS, HCRC; cbn; lia
                                     | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity| | bk_keep]. exact HISR.
Qed.

(** [N6] LENGTH at a gzip stream from the arm's entry, any s10 (the arm's -3, or CHECK's tail falling in) *)
Lemma length_gz_any : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_LENGTH x26 x12 ms -> ix_ok X -> REGS c r -> PATG X (mkW s c r) ->
  GZS (is_flags s) (is_check s) -> is_wrap s <> 0 ->
  evt usegs (fun ms' => IPOST X (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS HP GZ HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  rewrite (arm_LENGTH_gz s c r ltac:(lia) ltac:(lia)).
  eapply evt_cut; [exact (length_nb32 X s c r x26 x12 ms HL XO HREGS Pin Pin1 Pw (proj1 GZ))|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN.
  destruct (NEEDBITS_spec c 32 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB32 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (HQ1 : LNJ X (wz (is_wrap s)) r1 r1 q1) by (unfold LNJ in *; rewrite EPUT; exact HQ).
  exact (length_tail X s c r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 GZ HB32 Pw).
Qed.

Lemma arm_LENGTH_gz_ok : forall flush X s c r x12 ms,
  ix_flush X = flush -> ILOOP X (mkW s c r) PC_LENGTH (wz (-3)) x12 ms -> ix_ok X -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) ->
  is_mode s = LENGTH -> GZS (is_flags s) (is_check s) ->
  is_wrap s <> 0 ->   (* [N7] raw is the caller's *)
  evt usegs (fun ms' => IPOST X (arm_LENGTH (mkW s c r)) ms' /\ PATG X (wof (arm_LENGTH (mkW s c r)))) ms.
Proof.
  intros flush X s c r x12 ms _ HL XO HW _ HP HM GZ HW0.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  exact (length_gz_any X s c r _ x12 ms HL XO HREGS HP GZ HW0).
Qed.

(** [N6] LENGTH at every flags value: zlib (0) and gzip (GZF); [N7] and raw *)
Lemma arm_LENGTH_ok : forall flush, arm_stmtg flush LENGTH PC_LENGTH arm_LENGTH.
Proof.
  intros flush X [s c r] x12 ms EF HL XO HW HA HP HM.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|HW0].
  { exact (arm_LENGTH_raw flush X (mkW s c r) x12 ms EF HL XO HW HA HP HM W0). }   (* [N7] raw *)
  pose proof HP as (_ & _ & _ & Pfl & _). cbn [w_s w_r] in Pfl, HM.
  assert (Pf0 : FL0 (is_flags s) (is_check s))   (* [N7] FLW's raw case is wrap 0 *)
    by (destruct Pfl as [[Pf|(W0' & _)]|(Pf & [E|E] & _)]; [exact Pf| exfalso; exact (HW0 W0')| |]; rewrite HM in E; discriminate E).
  destruct Pf0 as [Pf0|GZ].
  - exact (arm_LENGTH_z flush X (mkW s c r) x12 ms EF HL XO HW HA HP HM Pf0 HW0).
  - exact (arm_LENGTH_gz_ok flush X s c r x12 ms EF HL XO HW HA HP HM GZ HW0).
Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(** CHECK *)

(** the registers at PC_CHECK_J: a4 (x14) holds the wrap word v14 (lw of state->wrap at        ) *)
Definition CHKQ (X : ictx) (v14 : word) (r r1 : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h13 q = wz (il_S (ix_L X)) /\ h14 q = v14
  /\ h19 q = wz (il_NI (ix_L X) + ir_next r1) /\ h26 q = wz (ir_have r1) /\ h20 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1).

Definition CKL (X : ictx) (v14 : word) (r0 r : iregs) (q : iscrh) : Prop :=
  h26 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h16 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h20 q = wz (ir_bits r) /\ h15 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h14 q = v14
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2) /\ h13 q = wz (il_S (ix_L X)).

Lemma check_loop : forall f X s c r0 r q v14 ms,
  ILOOPh X (mkW s c r) PC_CHECK_L q ms -> CKL X v14 r0 r q ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 32 (mkW s c r)) PC_CHECK_J (CHKQ X v14 r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] v14 ms HL HQ XO HREGS HPL0 HAV0 HB0 Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). unfold CKL in HQ. hred_in HQ. cbn [w_s w_c w_r] in HMEM.
  destruct HQ as (E26 & E11 & E16 & E20 & E15 & E22 & E14 & E24 & E25 & E18 & E9 & E10 & E13). subst. hred.
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (pulled_eqs r0 r HPL0) as (PE1 & PE2 & PE3 & PE4 & PE5).
  assert (HAV : ir_have r < 2^31) by lia.
  unfold PC_CHECK_L. ix_open XO.
  zs. br_cases K.
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    pose proof (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPL0 HPL1) as HPL01.
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    do 2 zs. gT. do 2 zs. zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    +
      rewrite (NB_pull f 32 s c r) by lia.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity
                 | unfold CKL; hred; rewrite ?E1, ?E2, ?E5, ?E6; repeat split; ireg
                 | exact XO | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 32 s c r) by lia. rewrite (NB_done f 32 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPh_intro; try reflexivity. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * unfold CHKQ. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg.
  -
    rewrite (NB_dry f 32 s c r) by lia.
    do 10 zs. rewrite land_ones32, shl3 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

(** CHECK's NEEDBITS(32) from the arm's entry at wrap 5..7 (        lw wrap, beqz not taken, then 32 bits or the loop) *)
Lemma check_nb32 : forall X s c r x26 x12 ms,
  ILOOP X (mkW s c r) PC_CHECK x26 x12 ms -> ix_ok X -> REGS c r -> PATG X (mkW s c r) -> WRAPOK (is_wrap s) ->
  evt usegs (NBGq X s c (NEEDBITS 32 (mkW s c r)) PC_CHECK_J (CHKQ X (wz (is_wrap s)) r)) ms.
Proof.
  intros X s c r x26 x12 ms HL XO HREGS HP Pw.
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  destruct HL as (x5 & x6 & x7 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & jf & FRM) & _ & [_ ST] & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  open_IST ST. open_isA GA. cbn [w_s] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  unfold PC_CHECK. ix_open XO. rewrite NB_top.
  zs. zs. br_false.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 32 s c r) by lia.
    do 3 zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPh_intro; ired; [ireg .. |]. exact HMEM.
    + unfold CHKQ. hred. repeat split; ireg.
  - do 5 zs.
    eapply (check_loop 8%nat X s c r r);
      [ eapply ILOOPh_intro; try reflexivity; exact HMEM | unfold CKL; hred; repeat split; ireg | exact XO
      | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Definition CHKT (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X))
  /\ h19 q = wz (il_NI (ix_L X) + ir_next r) /\ h26 q = wz (ir_have r) /\ h20 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r).

Definition chk_ov (s : inflate_state) (c : icall) (r : iregs) : option Z :=
  if chk_out r =? 0 then None
  else Some (UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ir_put r - chk_out r) (chk_out r))).

Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** [N7] the model's CHECK at wrap 0: no trailer, mode := LENGTH, then LENGTH's skip *)
Lemma arm_CHECK_raw : forall s c r, is_wrap s = 0 -> arm_CHECK (mkW s c r) = ALeave (done_w (iset_mode s LENGTH) c r).
Proof.
  intros s c r H. unfold arm_CHECK. mstep1 (@gs_eq inflate_state).
  rewrite (proj2 (Z.eqb_eq _ _) H). cbn [negb].
  mstep1 (@aret_eq bool). mstep1 set_mode_eq.
  apply arm_LENGTH_skip. left. exact H.
Qed.

(** [N7] CHECK at wrap 0 (raw):         lw wrap, beqz to         (mv, mv,          : mode := LENGTH, mv, mv), then
    LENGTH's lw wrap, beqz to        : DONE and the leave *)
Lemma arm_CHECK_raw_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_CHECK (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = CHECK ->
  is_wrap (w_s w) = 0 ->
  evt usegs (fun ms' => IPOST X (arm_CHECK w) ms' /\ PATG X (wof (arm_CHECK w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  assert (Pfr : FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_CHECK_raw s c r HW0). unfold done_w.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH HCORE HMF HWF HWB Rin Pfl PL PHD HREGS.
  iarm_open HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. ifine m.
  unfold PC_CHECK. zs. rewrite ?HW0. zs. br_true.
  do 7 zs.
  zs. rewrite ?HW0. zs. br_true.
  do 9 zs.
  itr_groups MUf WMf.
  apply evt_done. split; [| cbn [wof]; eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pfr| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity..| exact HISR| bk_keep]].
  cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
  apply IMEML_intro; inorm.
  + exists (wz (ir_ret r)), j0, jf. exact FRM.
  + exact STK.
  + exact ZS.
  + constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
  + exact IN.
  + unfold iout. exact OUT.
  + eassumption.
  + exact MU.
  + exact WM.
Qed.

Section Check.
Hypothesis ADLER32 : adler32_stmt.

Lemma adler32_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (adler B len lo : Z) (d : list byte),
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at usegs m B d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof. intros. subst. apply ADLER32; assumption. Qed.

(** [N6] CHECK's middle at a zlib stream (flags 0), every wrap 5..7 (       ..       ): the totals, then with output
    written the adler32 update (       ), the wrap byte's bit 2 (       ) and on to the compare *)
Lemma check_mid_z : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_CHECK_J q ms -> CHKQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) -> ir_out r = arr_len (ic_outbuf c) ->
  WRAPOK (is_wrap s) ->
  evt usegs (fun ms' => exists q', ILOOPh X (mkW (chk_s3 s r (chk_ov s c r)) (chk_c3 c r (chk_ov s c r)) r) PC_CHECK_T q' ms' /\ CHKT X r q') ms.
Proof using ADLER32.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP Pf0 HCK HOUT Pw.
  unfold CHKQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof HP as (Pw' & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & [POB POW] & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct HCK as (CK1 & CK2 & CK3).
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r < 2^31) by lia.
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_J. do 3 zs. replace (ir_out r - ir_left r) with (ir_put r) by lia.
  do 4 zs. rewrite !land_u32_small by lia.
  do 5 zs. rewrite ?WLm. rewrite (land4_567 _ WR). zs. br_false. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ov s c r = None) by (unfold chk_ov; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    zs. zs. br_true.
    itr_groups MUf WMf.
    apply evt_done. eexists. split.
    { eapply ILOOPh_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm.
      + exists j0, jf. exact FRM.
      + exact STK.
      + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite wz_wrap64. close_cells ZS.
      + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      + exact IN.
      + unfold iout. exact OUT.
      + eassumption.
      + exact MU.
      + exact WM. }
    unfold CHKT. hred. repeat split; first [reflexivity | ireg].
  -
    assert (EP : 0 < ir_put r) by lia.
    pose proof (iout_prefix_bytes _ (ix_L X) (ix_rest0 X) c (ir_put r) OUT ltac:(lia)) as BY.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (EOV : chk_ov s c r = Some (adler32_z_spec (is_check s) (il_NO (ix_L X)) (av8 (ic_outbuf c) (ir_put r)))).
    { unfold chk_ov. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
      unfold UPDATE_CHECK_bytes. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
      rewrite (adler32_z_spec_any (is_check s) (il_NO (ix_L X)) _ (conj CK1 (conj CK2 CK3))) by lia.
      rewrite bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    zs. rewrite Pf0. do 7 zs.
    replace (il_NO (ix_L X) + ir_put r <? ir_put r) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xor_guard_sub by lia. cbn [Z.b2z]. change (Z.land (Z.lxor 0 18446744073709551615) 1) with 1.
    gT. gT.
    do 2 zs. replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia. zs.
    assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply adler32_call; [lia| lia| rewrite LAV; lia| rewrite LAV; lia| exact BY| eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia
                            | rewrite LAV; lia| rewrite LAV; reflexivity]
      | cbv beta; unfold adler32_postS; rewrite ?E256; post_call usegs mm ] end.
    try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
    do 2 zs. rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite (land4_zx8_567 _ WR).
    do 4 zs. zs. br_false.
    itr_groups MUf WMf.
    apply evt_done. eexists. split.
    { eapply ILOOPh_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm.
      + exists j0, jf. exact FRM.
      + exact STK.
      + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite wz_wrap64. close_cells ZS.
      + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      + exact IN.
      + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
      + eassumption.
      + exact MU.
      + exact WM. }
    unfold CHKT. hred. repeat split; first [reflexivity | ireg].
Qed.

(** [N6] CHECK's middle at a gzip stream (flags GZS): the crc32 update (       ,            ) in place of adler32.
    Needs the U crc32 contract. *)
Lemma check_mid_gz : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_CHECK_J q ms -> CHKQ X (wz (is_wrap s)) r r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> GZS (is_flags s) (is_check s) -> ir_out r = arr_len (ic_outbuf c) ->
  WRAPOK (is_wrap s) ->
  evt usegs (fun ms' => exists q', ILOOPh X (mkW (chk_s3 s r (chk_ov s c r)) (chk_c3 c r (chk_ov s c r)) r) PC_CHECK_T q' ms' /\ CHKT X r q') ms.
Proof using ADLER32.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP GZ HOUT Pw.
  unfold CHKQ in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof HP as (Pw' & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & [POB POW] & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (ECO : chk_out r = ir_put r).
  { unfold chk_out. rewrite HOUT, <- Rpl. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity. }
  assert (RPUT : 0 <= ir_put r < 2^31) by lia.
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_J. do 3 zs. replace (ir_out r - ir_left r) with (ir_put r) by lia.
  do 4 zs. rewrite !land_u32_small by lia.
  do 5 zs. rewrite ?WLm. rewrite (land4_567 _ WR). zs. br_false. zs. br_cases K.
  -
    assert (EP : ir_put r = 0) by lia.
    assert (EOV : chk_ov s c r = None) by (unfold chk_ov; rewrite ECO, EP; reflexivity).
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    zs. zs. br_true.
    itr_groups MUf WMf.
    apply evt_done. eexists. split.
    { eapply ILOOPh_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm.
      + exists j0, jf. exact FRM.
      + exact STK.
      + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite wz_wrap64. close_cells ZS.
      + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      + exact IN.
      + unfold iout. exact OUT.
      + eassumption.
      + exact MU.
      + exact WM. }
    unfold CHKT. hred. repeat split; first [reflexivity | ireg].
  -
    assert (EP : 0 < ir_put r) by lia.
    pose proof (iout_prefix_bytes _ (ix_L X) (ix_rest0 X) c (ir_put r) OUT ltac:(lia)) as BY.
    pose proof (av8_zlength (ic_outbuf c) (ir_put r) ltac:(lia)) as LAV.
    assert (EOV : chk_ov s c r = Some (crc32_upd (is_check s) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZChkAdl.bZ (av8 (ic_outbuf c) (ir_put r))))).
    { unfold chk_ov. rewrite ECO. replace (ir_put r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). f_equal.
      unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      rewrite bZ_av8 by (first [lia | intros i Hi; apply POB; lia]). rewrite Z.sub_diag. reflexivity. }
    rewrite EOV. unfold chk_s3, chk_c3, chk_s2, chk_c2. rewrite ECO.
    zs. do 7 zs.   (* lw a3 (flags); the UBSan guard of put - out: snez, xor, seqz, xor, sltu, not, and *)
    replace (il_NO (ix_L X) + ir_put r <? ir_put r) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite xor_guard_sub by lia. cbn [Z.b2z]. change (Z.land (Z.lxor 0 18446744073709551615) 1) with 1.
    zs. br_false.   (* beqz a3: the flags are set, the crc32 arm *)
    gT.             (* bnez a0: the guard passes *)
    do 2 zs. replace (il_NO (ix_L X) + ir_put r + - ir_put r) with (il_NO (ix_L X)) by lia. zs.   (* ld a0 check; sub a1; jal crc32 *)
    assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply crc32_callU; [lia| lia| rewrite LAV; lia| rewrite LAV; lia| exact BY| eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia
                            | left; rewrite LAV; lia| rewrite LAV; reflexivity]
      | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.adler32_postS; rewrite ?E256; post_call usegs mm ] end.
    try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
    zs.             (*          , the adler32 arm's tail *)
    do 2 zs. rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD. zs. rewrite (land4_zx8_567 _ WR).
    do 4 zs. zs. br_false.
    itr_groups MUf WMf.
    apply evt_done. eexists. split.
    { eapply ILOOPh_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm.
      + exists j0, jf. exact FRM.
      + exact STK.
      + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm. rewrite wz_wrap64. close_cells ZS.
      + constructor; inorm; [unfold isA, isA_cells; inorm; rewrite wz_wrap64; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      + exact IN.
      + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
      + eassumption.
      + exact MU.
      + exact WM. }
    unfold CHKT. hred. repeat split; first [reflexivity | ireg].
Qed.

(** [N6] CHECK's tail at a zlib stream (flags 0), every wrap 5..7: ZSWAP32 (hold) against the adler32 check, then
    INITBITS, mode := LENGTH and LENGTH's zlib skip to DONE *)
Lemma check_tail_z : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_CHECK_T q ms -> CHKT X r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_flags s = 0 -> adler_canon (is_check s) -> WRAPOK (is_wrap s) ->
  evt usegs (fun ms' => IPOST X (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))) ms'
                        /\ PATG X (wof (chk_tail s c r (is_wrap s) (ZSWAP32 (ir_hold r))))) ms.
Proof using ADLER32.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP Pf0 HCK Pw.
  unfold CHKT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  pose proof HP as (Pw' & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  destruct HCK as (CK1 & _).
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_T. zs. rewrite Pf0. zs. zs. br_false.
  do 14 zs. rewrite zswap_clang by lia.
  pose proof (ZSWAP32_range (ir_hold r)) as RZ.
  zs. br_cases K.
  -
    unfold chk_tail. rewrite (land4_567 _ WR). change (4 =? 0) with false.
    replace (ZSWAP32 (ir_hold r) =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3.
    do 10 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; left; exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity| | bk_keep]. exact HISR.
  -
    unfold chk_tail. rewrite (land4_567 _ WR). change (4 =? 0) with false.
    replace (ZSWAP32 (ir_hold r) =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb]. rewrite (arm_LENGTH_skip (iset_mode s LENGTH) c _ (or_intror Pf0)). unfold done_w, chk_r3.
    do 8 zs. zs. zs. br_false. zs. rewrite Pf0. zs. br_true. do 9 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
      apply IMEML_intro; inorm.
      * eexists _, j0, jf. exact FRM.
      * exact STK.
      * eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
      * constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
      * exact IN.
      * unfold iout. exact OUT.
      * eassumption.
      * exact MU.
      * exact WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; left; exact Pf0| unfold DONE, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity| | bk_keep]. exact HISR.
Qed.

(** [N6] CHECK's tail at a gzip stream (flags GZS): hold against the crc32 check, then INITBITS, mode := LENGTH and
    LENGTH's gzip trailer (arm_LENGTH_gz_ok's walk from        ) *)
Lemma check_tail_gz : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_CHECK_T q ms -> CHKT X r q ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> GZS (is_flags s) (is_check s) -> WRAPOK (is_wrap s) ->
  evt usegs (fun ms' => IPOST X (chk_tail s c r (is_wrap s) (ir_hold r)) ms' /\ PATG X (wof (chk_tail s c r (is_wrap s) (ir_hold r)))) ms.
Proof using ADLER32.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO HREGS HP GZ Pw.
  unfold CHKT in HQ. hred_in HQ. destruct HQ as (-> & -> & -> & -> & -> & -> & -> & ->).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  pose proof HP as (Pw' & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
  assert (REGS4 : REGS c (irset_bits (irset_hold (chk_r3 r) 0) 0)).
  { unfold chk_r3, REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  pose proof XO as XO0.
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openh HL. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_CHECK_T. zs. zs. zs. br_true.   (* lw flags; mv a2,s6; bnez a4: the gzip compare, no ZSWAP32 *)
  zs. zs. br_cases K.                        (* ld a4 check; bne a2,a4 *)
  -
    unfold chk_tail. rewrite (land4_567 _ WR). change (4 =? 0) with false.
    replace (ir_hold r =? is_check s) with false by (symmetry; apply Z.eqb_neq; exact K).
    cbn [negb andb]. unfold chk_r3.
    do 10 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| ired; lia| reflexivity| | bk_keep]. exact HISR.
  -
    unfold chk_tail. rewrite (land4_567 _ WR). change (4 =? 0) with false.
    replace (ir_hold r =? is_check s) with true by (symmetry; apply Z.eqb_eq; exact K).
    cbn [negb andb].
    do 8 zs.   (* INITBITS, out := left, mode := LENGTH, mv s9,s3; mv s8,s10: into LENGTH at         *)
    itr_groups MUf WMf.
    eapply (length_gz_any X (iset_mode s LENGTH) c (irset_bits (irset_hold (chk_r3 r) 0) 0)).
    + unfold chk_r3. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + exact XO0.
    + exact REGS4.
    + eapply PATG_step_out; [exact HP| reflexivity| reflexivity| reflexivity| left; right; exact GZ| unfold LENGTH, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| unfold chk_r3; ired; lia| reflexivity| | bk_keep]. exact HISR.
    + exact GZ.
    + cbn [is_wrap iset_mode]. lia.
Qed.

Lemma arm_CHECK_run : forall s c r r1,
  5 <= is_wrap s <= 7 -> NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_CHECK (mkW s c r) = chk_tail (chk_s3 s r1 (chk_ov s c r1)) (chk_c3 c r1 (chk_ov s c r1)) r1 (is_wrap s) (chk_v s r1).
Proof.
  intros s c r r1 Hw HN. unfold chk_ov.
  assert (W4 : Z.land (is_wrap s) 4 <> 0).
  { assert (E : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct E as [E|[E|E]]; rewrite E; discriminate. }
  destruct (Z.eqb_spec (chk_out r1) 0) as [E0|NE0].
  - rewrite (arm_CHECK_run_noupd s c r r1 ltac:(lia) HN (or_intror E0)). reflexivity.
  - rewrite (arm_CHECK_run_upd s c r r1 ltac:(lia) HN W4 NE0). reflexivity.
Qed.

(** CHECK at every wrap: raw 0 (arm_CHECK_raw_ok), and 5..7: NEEDBITS(32), the middle and the tail at flags 0 / GZS *)
Lemma arm_CHECK_of : forall flush, arm_stmtg flush CHECK PC_CHECK arm_CHECK.
Proof.
  intros flush X [s c r] x12 ms EF HL XO HW HA HP HM.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|HW0].
  { exact (arm_CHECK_raw_ok flush X (mkW s c r) x12 ms EF HL XO HW HA HP HM W0). }   (* [N7] raw *)
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB & PBK). cbn [w_s w_c w_r] in *.
  assert (Pf0 : FL0 (is_flags s) (is_check s))   (* [N7] FLW's raw case is wrap 0 *)
    by (destruct Pfl as [[Pf|(W0' & _)]|(Pf & [E|E] & _)]; [exact Pf| exfalso; exact (HW0 W0')| |]; rewrite HM in E; discriminate E).
  assert (PwO : WRAPOK (is_wrap s)) by (destruct Pw as [E|E]; [exfalso; exact (HW0 E)| exact E]).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct PwO as [E|[E|E]]; lia).
  assert (HISR : ISR s) by (split; assumption).
  rewrite HM in HMF, HWF. unfold MF, WF in HMF, HWF. cbn in HMF, HWF. destruct HMF as [_ HCK].

  eapply evt_cut; [exact (check_nb32 X s c r _ x12 ms HL XO HREGS HP PwO)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{
      rewrite (arm_CHECK_dry s c r _ ltac:(lia) EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL' & _). eapply PATG_pulled; [exact HP| exact HPL']. }
  rewrite (arm_CHECK_run s c r r1 WR EN).

  destruct (NEEDBITS_spec c 32 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & EIN & EOUT & ERET).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  assert (HOUT1 : ir_out r1 = arr_len (ic_outbuf c)) by (rewrite EOUT; exact HWF).
  assert (HQ1 : CHKQ X (wz (is_wrap s)) r1 r1 q1) by (unfold CHKQ in *; rewrite EPUT; exact HQ).
  pose proof HP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB1 & _) & _). cbn [w_s w_c w_r] in POB1.
  pose proof HREGS1 as (_ & _ & _ & Rp1 & Rl1 & Rpl1 & _ & _ & _ & Rlo1).
  assert (ECO1 : chk_out r1 = ir_put r1).
  { unfold chk_out. rewrite HOUT1, <- Rpl1. replace (ir_put r1 + ir_left r1 - ir_left r1) with (ir_put r1) by lia. rewrite wrap32_id by lia. reflexivity. }
  destruct (chk_c3_facts c r1 (chk_ov s c r1)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  destruct (chk_s3_eq s r1 (chk_ov s c r1)) as (t & ck & ES3 & Rt & Eck).
  assert (REGS3 : REGS (chk_c3 c r1 (chk_ov s c r1)) r1) by (unfold REGS in *; rewrite F5, F6; exact HREGS1).
  assert (EW3 : is_wrap (chk_s3 s r1 (chk_ov s c r1)) = is_wrap s) by (rewrite ES3; reflexivity).
  destruct Pf0 as [Pz|GZ].
  - eapply evt_cut; [exact (check_mid_z X s c r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 Pz (HCK Pz) HOUT1 PwO)|].
    intros ms2 (q2 & HJ2 & HQ2).
    assert (EV : chk_v s r1 = ZSWAP32 (ir_hold r1)) by (unfold chk_v; rewrite Pz; reflexivity).
    rewrite EV. rewrite <- EW3.
    apply (check_tail_z X _ _ r1 q2 ms2 HJ2 HQ2 XO REGS3).
    + rewrite ES3. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; left; exact Pz| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia
                                    | reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity| exact HISR| bk_keep].
    + rewrite ES3. exact Pz.
    + rewrite ES3. cbn [is_check iset_check]. rewrite Eck. unfold chk_ov. destruct (chk_out r1 =? 0); [exact (HCK Pz)|].
      unfold UPDATE_CHECK_bytes. rewrite Pz. cbn [Z.eqb negb]. apply adler32_model_canon.
    + rewrite EW3. exact PwO.
  - eapply evt_cut; [exact (check_mid_gz X s c r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 GZ HOUT1 PwO)|].
    intros ms2 (q2 & HJ2 & HQ2).
    assert (EV : chk_v s r1 = ir_hold r1).
    { unfold chk_v. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; destruct GZ as ((GZ1 & _) & _); lia). reflexivity. }
    assert (GZ3s : GZS (is_flags s) ck).
    { destruct GZ as (GF & CKR). split; [exact GF|]. rewrite Eck. unfold chk_ov. destruct (chk_out r1 =? 0); cbv beta iota; [exact CKR|].
      unfold UPDATE_CHECK_bytes. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; destruct GF as (GF1 & _); lia). cbn [negb].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb.
      eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.FillWinModel.arr_slice_In; [|exact Hb].
      intros i Hi. apply POB1. lia. }
    rewrite EV. rewrite <- EW3.
    apply (check_tail_gz X _ _ r1 q2 ms2 HJ2 HQ2 XO REGS3).
    + rewrite ES3. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| left; right; exact GZ3s| cbn; rewrite HM; unfold CHECK, FLAGS, HCRC; lia
                                    | reflexivity| exact F5| exact F6| reflexivity| reflexivity| reflexivity| reflexivity| cbn [is_mode iset_check iset_total]; rewrite HM; reflexivity| exact HISR| bk_keep].
    + rewrite ES3. exact GZ3s.
    + rewrite EW3. exact PwO.
Qed.
End Check.
