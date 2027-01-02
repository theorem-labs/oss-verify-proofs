(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_slow_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_slow_kit () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeK47Corelib7Numbers7BinNums1N02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem4sx32C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3oppC45stdpp9bitvector;definitions8bv_swrapC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions7bv_wrapC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions@Z_to_bv_unsignedK46Stdlib9micromega7EnvRing5PExpr06C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC56Stdlib6ZArith6BinInt1Z4lxorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib7ZBridge<zb_lxor_onesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P:Z_slow_kit8dist_reg".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_SLOW_HEAD : Z := 0x19584.
Definition Z_SLOW_LTAIL : Z := 0x19560.
Definition Z_SLOW_TAIL : Z := 0x19a98.
Definition Z_SLOW_EPI : Z := 0x19ce8.

Record sregs : Type := mkSR {
  r_ra : word; r_sp : word; r_gp : word; r_tp : word;
  r_s0 : word; r_s1 : word; r_s2 : word; r_s3 : word; r_s4 : word; r_s5 : word;
  r_s6 : word; r_s7 : word; r_s8 : word; r_s9 : word; r_s10 : word; r_s11 : word }.

Definition slow_post_gen (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (code : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz code) a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
              (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned (r_sp r))
    /\ DREP m' L dF /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).


Definition slow_frame (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz 4097); C8 (wz 4294967295); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition slow_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Definition slowR (L : dlay) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 65535) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) x25 (wz 3) (wz (dl_As L + 2504)) x28 x29 x30 x31.

Record slow_ctx (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkSctx {
  sc_lo : lo <= bv_unsigned (r_sp r) - Z_SLOW_STACK;
  sc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  sc_lay : dlay_ok L;
  sc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  sc_io : dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo;
  sc_relro : relro_clean me;
  sc_din : din me L inp }.

Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P [H]. exact H. Qed.

Lemma dout_munch : forall W m m' L rest0 c, dout m L rest0 c -> Box (length (cs_out_rev c) <= length rest0)%nat ->
  munch W m m' -> wmono psegs m m' -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) -> dout m' L rest0 c.
Proof.
  intros W m m' L rest0 c D [R] MU WM DJ. unfold dout in *. eapply u8arr_transport; [exact D| exact MU| exact WM|].
  rewrite (outv_length rest0 c R). exact DJ.
Qed.

Definition SINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (slow_frame j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition SK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition SKx (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) y25 (wz 3) (wz (dl_As L + 2504)) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition SKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) y25 (wz 3) (wz (dl_As L + 2504)) y28 y29 y30 y31)
                     F (wz Z_SLOW_EPI) fc None m' (seg_rom psegs)).

Definition Z_SLOW_HASH : Z := 0x195d0.
Definition KH (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' -> le4 w13 = le4 (wz (ds_match_start X)) ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 (wz (ds_match_length X)) w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_HASH) fc None m' (seg_rom psegs)).

Definition Z_SLOW_DECIDE : Z := 0x196b4.
Definition KD (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_DECIDE) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma slow_relro : forall m, munch (slow_W L rest0 lo r) me m -> relro_clean m.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  eapply relro_clean_munch; [exact RELRO| exact MU|]. unfold slow_W, RELRO_LO, RELRO_HI. cbn [disjoint_from].
  below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (lo_s L LAY) as (_ & _ & _ & Is). pose proof (lo_w L LAY) as (_ & _ & _ & Iw). pose proof (lo_p L LAY) as (_ & _ & _ & Ip).
  pose proof (lo_h L LAY) as (_ & _ & _ & Ih). pose proof (lo_b L LAY) as (_ & _ & _ & Ib). pose proof (io_img _ _ _ _ IO) as Io.
  repeat split; lia.
Qed.

Lemma slow_din : forall m, munch (slow_W L rest0 lo r) me m -> din m L inp.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold slow_W. cbn [disjoint_from]. rewrite zb8_length.
  below_open BEL. pose proof IO as I0. io_open I0. unfold zlength in *.
  pose proof (io_is _ _ _ _ IO) as J1. pose proof (io_iw _ _ _ _ IO) as J2. pose proof (io_ip _ _ _ _ IO) as J3.
  pose proof (io_ih _ _ _ _ IO) as J4. pose proof (io_ib _ _ _ _ IO) as J5. pose proof (io_io _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma slow_epi : forall (dF : deflate_state) (code : Z), SKret L flush rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
  intros dF code. unfold SKret. intros until m'. intros (DR & DOUT & _ & (j0 & FR) & STK & MU & WM & MI). unfold slow_frame in FR. unfold Z_SLOW_EPI.
  pose proof (slow_din m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.

Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Ltac with_mem k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => k mm end.
Ltac name_mem id := with_mem ltac:(fun mm => rename mm into id).

Lemma le4_sx32_wz : forall v, 0 <= v < 2^32 -> le4 (sx32 (wz v)) = le4 (wz v).
Proof.
  intros v Hv. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 32) with 4294967296 in *. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma toofar_mach : forall ss ms, 0 <= ms < 2^32 ->
  (bv_swrap 32 (ss - bv_unsigned (sx32 (wz ms))) mod 18446744073709551616 < 4097 <-> wrap32 (ss - ms) <= 4096).
Proof.
  intros ss ms Hms. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof. intros w v H. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z8_eqm. exact H. Qed.

Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr psegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr psegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof. intros m A a n i w v ARR Hi Hn E. rewrite (le1_Z8 w v E). apply (av8_write m A a n i _ v ARR Hi Hn eq_refl). Qed.

Ltac pb_store ARR a n A idx v RNG :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok psegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(RNG)) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac ct_store_fc ARR fc dl n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok psegs _ A (avct fc dl n) (2 * idx) (wa (A + 2 * (2 * idx))) ARR ltac:(rewrite avct_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (avct_write_fc m0 A fc dl n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * (2 * idx)) with E in ARR' by lia;
      let LN := fresh "LCT" in pose proof (avct_zlength (arr_set fc idx v) dl n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set fc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok psegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Ltac close_lens_set LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; FillWinModel.dsred; rewrite ?arr_len_set;
  [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].



Ltac ld8ro TAB a n A idx v Ev RNG :=
  let RD := fresh "RD" in
  pose proof (u8ro_read psegs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) TAB (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  let RV := fresh "R" v in
  assert (RV : 0 <= arr_get a idx < 256) by RNG;
  remember (arr_get a idx) as v eqn:Ev;
  zs; cbv beta; rewrite (bv8_small v) by lia; clear RD.

Definition dist_reg (ss pm : Z) : Z :=
  bv_swrap 32 (bv_unsigned (wz ss) + Z.lxor (bv_unsigned (sx32 (wz pm))) 18446744073709551615).

Lemma dist_reg_facts : forall ss pm, 0 <= ss <= 65536 -> 0 <= pm < 2^32 ->
  - 2^31 <= dist_reg ss pm < 2^31 /\ dist_reg ss pm mod 2^32 = (ss - 1 - pm) mod 2^32.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_slow_kit ()) [] "p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14Q12f1g001cS15g002AS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g002fS17O1O1S18O1S19O1O1S1:O1S1;O1O1O1O1O1O1O1O1O1O1S1<O1S1=O2O2Q11Q14g003KS1>f1g003gS1?Q15Q16Q17O1O1S1@Q15Q1:O1S1AO2S1BO2O2g004Dg0057S1CQ1;O1S1Dg005US1Eg006gS1FQ1Df2O2O1S1GO2Q11Q12Q13g007MS1HQ1DQ1GO2S1IO2S1JQ1>Q1Ig0087Q1DO1O2O2g008`S1KQ1@Q1AO2S1LQ1>Q13Q1@O2S1MQ12Q13Q1AO2Q1>Q13Q1BO2pB1000S1NpB1000S1OQ12Q13Q1@O2S1Pg009HS1Qg009dS1RQ1@Q1Af1O3pB0000i202HapB0120S1SQ1PQ1QQ12Q13Q1BO2pB1000pB1120S1TQ1KQ1@Q15Q1;O1S1UO2S1VQ1MQ12Q13Q1UO2Q1>Q13Q1?Q1@Q1UO2S1WO2S1XpB1000S1YpB1000S1ZQ1PQ1QQ1RQ1@Q1Uf1O3pB0000pB0120S1[Q1PQ1QQ12Q13Q1WO2pB1000pB1120S1\f1g00:HS1]g00:bS1^g00;HS1_Q13Q1@O2O2Q1MeS1`O1S1aQ1Yf4Q1`O1S1bQ1NQ10g00;iS1cg00<IS1dO1g00=5S1eQ1dO1g00=US1fQ10f1O2S1gg00>3S1hQ10O1g00>QS1ig00?5S1jQ10O1g00?`S1kg00@?S1lQ1lg00@_S1mg00A?S1nQ1jQ10O1Q1kQ1lQ1lQ1mg00AcS1oQ1jQ10O1Q1kQ1lQ1lQ1mg00BGS1pQ10g00C2S1qQ10Q13O2S1rg00CUS1sg00D<S1tQ10Q17O2S1uO4g00D_S1vO7S1wQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1ug00E?S1xg00EfQ10Q1qQ10Q1@O2S1yQ1DO3S1zO4Q1vO7O7S1{g00FIS1|Q1lO1Q1{O8g00FkQ1jQ10O1Q1mO2S1}g00GMf0f2Q1]g00H?S1~g00H_S20O2g00I?S21Q1~g00IYf0f2O2Q20O3dg00JEQ10Q13f1O3O4S22i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q10Q11Q12Q13f0O2S23Q1>f0Q1WO2O2S24Q11Q14Q1>f1Q1WO2O2S25pB1000pB1124f0Q1HQ1DQ1EQ1FQ1Df:O2O1O2f7O2i257__arithpB2125i266__sat3pB2126i276__sat1pB2127i286__sat0pB2128pB2127i296__sat2pB2129pB2126i2:1RpB212:Q11Q1JQ1>Q1IQ1WO2O2g00JdS26Q10g00KBS27Q15g00K_S28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q28Q17O1O1S29O1S2:O1S2;O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2<Q1HQ1DQ1EQ1FQ1Df3O2S2=O1O2S2>O2Q10Q11Q11Q12g00LDS2?Q1?Q1@Q15Q2;O1O2S2@O1S2Ag00LaS2BQ1CQ1:O1S2Cg00MHS2DQ1HQ1DQ1FQ1Df5O2S2EO2f0O2O2S2FO2Q1>Q2FQ2@O2O2Q21Q10g00MeS2GQ2FQ1BO2Q2GQ27Q27f5Q15Q17O1O2f4O2Q1BO2S2HO3O2i2;1zpB012;Q26Q10f4Q10Q11Q11Q12Q2AQ2BQ2CQ2Df0Q27Q2<Q1HQ1DQ1EQ1FQ1Df4O2S2IO1O2S2JO2O2O2S2KO2Q1>Q2KQ2@O2O2Q21Q10Q2GQ2KQ1BO2Q2HO3O2pB012;Q26Q10g00NES2LQ1DQ2BQ2CQ1HQ1DQ2=O2S2MO2S2NO2Q10Q21Q10Q2Gf0Q1BO2Q2Gf4Q1BO2S2OO3pB012;Q26Q10Q2LQ1Df3O2S2PQ10Q21Q10Q2GQ2LQ1DQ2BQ2Cf0O2O2Q1BO2Q2OO3pB012;g00NkS2QQ15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q1<O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2RO1O1S2SQ1@O2S2Tg00OLS2UQ21Q10Q1@Q13O3S2VO1Q21Q10Q2SQ2Dg00OeS2WQ1@g00PBS2XQ2SQ1@O2S2YO2Q2GQ2SQ1@O2S2ZO2O3pB1000S2[g00P_S2\Q2SQ1@O2S2]Q1MQ11Q12Q13Q2ZO2Q1>Q2ZQ1@O2O2pB1000S2^g00QFS2_Q2SQ1@O2S2`Q1>Q1@Q13O2Q11Q1>Q1@Q2ZO2Q12Q2ZQ13O2O2pB1000S2ag00QmS2bQ2SQ1@O2S2cQ2VQ21Q10Q2YQ13O3pB1000S2dg00RSS2eQ2SQ1@O2S2fQ2VQ21Q10Q2ZQ2SO3pB1000S2gQ2YQ10Q2ZQ10Q2QQ2GQ27Q2GQ2DQ2Gf:Q1WO2f1O2Q2SO2f1O2Q1WO2Q2SO2Q2UQ21Q10Q2SQ13O3S2hO1S2iQ21Q10Q2GQ27Q2GQ2DQ2Gf;Q1WO2f2O2Q2SO2f2O2Q1WO2S2jQ2DQ2WQ2SQ2XQ2jQ2SO2O2Q2GQ2jQ2SO2O2O3pB1000Q2\Q2jQ2SO2Q1>Q13Q2SO2S2kQ11Q12Q13Q2GQ2GQ27Q2GQ2DQ2Gf<Q1WO2f3O2Q2SO2f3O2Q1WO2S2lQ2SO2S2mO2Q1>Q2mQ2SO2O2pB1000Q2_Q2lQ2SO2Q1>Q2SQ13O2S2nQ11Q1>Q2SQ2GQ2GQ27Q2GQ2DQ2Gf=Q1WO2f4O2Q2SO2f4O2Q1WO2S2oQ2SO2S2pO2Q12Q2pQ13O2O2pB1000Q2bQ2oQ2SO2Q2hQ21Q10Q2XQ2GQ27Q2GQ2DQ2Gf>Q1WO2f5O2Q2SO2f5O2Q1WO2S2qQ2SO2Q13O3pB1000Q2eQ2qQ2SO2Q2hQ21Q10Q2GQ2GQ27Q2GQ2DQ2Gf?Q1WO2f6O2Q2SO2f6O2Q1WO2S2rQ2SO2Q2rO3pB1000Q2XQ2rQ2SO2Q10Q2GQ2GQ27Q2GQ2DQ2Gf@Q1WO2f7O2Q2SO2f7O2Q1WO2Q2SO2Q10Q2QfAQ2SO2Q2iQ21Q10fBQ2DQ2WQ2SQ2XfBQ2SO2O2Q2GfBQ2SO2O2O3pB1000Q2\fBQ2SO2Q2kQ11Q12Q13Q2GfCQ2SO2S2sO2Q1>Q2sQ2SO2O2pB1000Q2_fCQ2SO2Q2nQ11Q1>Q2SQ2GfDQ2SO2S2tO2Q12Q2tQ13O2O2pB1000Q2bfDQ2SO2Q2hQ21Q10Q2XfEQ2SO2Q13O3pB1000Q2efEQ2SO2Q2hQ21Q10Q2GfFQ2SO2fFO3pB1000Q2XfFQ2SO2Q10Q2GfGQ2SO2Q10Q2QQ27Q2GQ2DQ2GfHQ1WO2f?O2Q2SO2f?O2Q1WO2Q2UQ21Q10Q1WQ13O3S2uO1S2vQ21Q10Q27Q2GQ2DQ2GfIQ1WO2f@O2Q2SO2f@O2S2wQ2DQ2WQ1WQ2XQ2wQ1WO2O2Q2GQ2wQ1WO2O2O3pB1000Q2\Q2wQ1WO2Q1XQ11Q12Q13Q2GQ27Q2GQ2DQ2GfJQ1WO2fAO2Q2SO2fAO2S2xQ1WO2S2yO2Q1>Q2yQ1WO2O2pB1000Q2_Q2xQ1WO2Q1>Q1WQ13O2S2zQ11Q1>Q1WQ2GQ27Q2GQ2DQ2GfKQ1WO2fBO2Q2SO2fBO2S2{Q1WO2S2|O2Q12Q2|Q13O2O2pB1000Q2bQ2{Q1WO2Q2uQ21Q10Q2XQ27Q2GQ2DQ2GfLQ1WO2fCO2Q2SO2fCO2S2}Q1WO2Q13O3pB1000Q2eQ2}Q1WO2Q2uQ21Q10Q2GQ27Q2GQ2DQ2GfMQ1WO2fDO2Q2SO2fDO2S2~Q1WO2Q2~O3pB1000Q2XQ2~Q1WO2Q10Q2GQ27Q2GQ2DQ2GfNQ1WO2fEO2Q2SO2fEO2Q1WO2Q10Q2QQ2DQ2GfOQ1WO2fFO2Q2SO2Q2iQ21Q10Q2DQ2GfPQ1WO2fGO2S30Q2DQ2WQ2SQ2XQ30Q2SO2O2Q2GQ30Q2SO2O2O3pB1000Q2\Q30Q2SO2Q2kQ11Q12Q13Q2GQ2DQ2GfQQ1WO2fHO2S31Q2SO2S32O2Q1>Q32Q2SO2O2pB1000Q2_Q31Q2SO2Q2nQ11Q1>Q2SQ2GQ2DQ2GfRQ1WO2fIO2S33Q2SO2S34O2Q12Q34Q13O2O2pB1000Q2bQ33Q2SO2Q2hQ21Q10Q2XQ2DQ2GfSQ1WO2fJO2S35Q2SO2Q13O3pB1000Q2eQ35Q2SO2Q2hQ21Q10Q2GQ2DQ2GfTQ1WO2fKO2S36Q2SO2Q36O3pB1000Q2XQ36Q2SO2Q10Q2GQ2DQ2GfUQ1WO2fLO2Q2SO2Q10Q2QfVQ1WO2Q2vQ21Q10fWQ2DQ2WQ1WQ2XfWQ1WO2O2Q2GfWQ1WO2O2O3pB1000Q2\fWQ1WO2Q1XQ11Q12Q13Q2GfXQ1WO2S37O2Q1>Q37Q1WO2O2pB1000Q2_fXQ1WO2Q2zQ11Q1>Q1WQ2GfYQ1WO2S38O2Q12Q38Q13O2O2pB1000Q2bfYQ1WO2Q2uQ21Q10Q2XfZQ1WO2Q13O3pB1000Q2efZQ1WO2Q2uQ21Q10Q2Gf[Q1WO2f[O3pB1000Q2Xf[Q1WO2Q10Q2Gf\Q1WO2Q10f5Q1]Q1^Q1_Q13Q1WO2O2Q1XeS39O1Q24f=Q1]Q1^Q1_Q13Q2SO2O2Q2keS3:O1S3;Q11Q12Q13f8O2Q1>f8Q2SO2O2S3<fEQ39O1Q11Q12Q13f@O2S3=Q1>f@Q1WO2O2fMQ3:O1S3>Q11Q12Q13fHO2Q1>fHQ2SO2O2S3?fUQ3:O1S3@Q11Q12Q13fPO2Q1>fPQ2SO2O2S3Af]Q1`O1S3BQ11Q12Q13fXO2Q1>fXQ1@O2O2S3CQ1VQ1ZQ1[Q1\Q1aQ1YQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g00S9S3DQ1dg00SYS3Eg00TES3FQ10g00TnS3GQ10g00UWQ10g00V8Q17O1O2S3Hg00VVS3IQ10g00W?S3JQ3JQ3JQ3JQ3JQ3JQ3JQ3JQ3Jg00W^S3KO1O1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO2S3TO3S3UQ3FQ10Q3GQ10Q3HQ3IQ10Q3RO2S3VO3S3WQ3FQ10Q3GQ10Q3HQ3IQ10Q3QO2S3XO3Q3FQ10Q3IQ10Q3NO2S3YQ3FQ10Q3GQ10Q3HQ3IQ10Q3JQ3KO1O2S3ZO3Q3IQ10Q3KO2S3[O3S3\O3O3O3O3g00X=S3]Q3FQ10g00XiS3^Q10g00YRS3_Q10Q2SO2Q3[O3S3`Q3FQ10Q3IQ10Q3JQ3SO1S3aO2S3bQ3FQ10Q3TQ3FQ10Q3VQ3FQ10Q3XQ3FQ10Q3GQ10Q3HQ3IQ10Q3OO2S3cO3S3dQ3FQ10Q3IQ10Q3MO2Q3IQ10Q3LO2S3eO3S3fO3O3O3O3O3O3g00Z;S3gO2O2Q3DQ1dQ3EQ3FQ10Q3TQ3FQ10Q3VQ3FQ10Q3XQ3FQ10Q3GQ10Q3HQ3YO3Q3FQ10Q3ZQ3[O3S3hO3O3O3O3Q3]Q3FQ10Q3`Q3FQ10Q3GQ10Q3HQ3bO3Q3FQ10Q3UQ3FQ10Q3WQ3FQ10Q3IQ10Q3PO2S3iQ3FQ10Q3cQ3FQ10Q3YQ3GQ10Q3HQ3eO3S3jO3O3O3O3O3O3O3Q3gO2O2Q1cQ1dO1O3O3Q1eQ1dO1g00ZgS3kQ10Q3kQ10Q3kQ10Q1fQ10f5O2f3Q1fQ10f9O2S3lO4f2Q3kQ10Q1fQ10f7O2f4Q1fQ10f;O2S3mO4O4f1Q3kQ10Q3kQ10Q1fQ10f6O2f<Q1fQ10f:O2S3nO4f<Q3kQ10Q1fQ10f8O2S3of<Q1fQ10f<O2S3pO4O4O4Q1hQ10O1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mg00[ES3qQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1zg00[iS3rQ1rO4Q1vO7O6S3sQ1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1tQ10Q18O2S3tQ3rg00\PS3uQ10g00]3S3vQ10Q1zQ1tQ10Q2:O2S3wO3Q1tQ10Q28Q16Q28Q17O1O1S3xO1O2S3yO3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3qQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1qQ10Q2SO2S3zQ3rQ1rO4Q1vO7O6S3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q3uQ10Q3yQ1tQ10Q3xO2S3|O3Q3rQ3uQ10Q3vQ10Q3zQ1tQ10Q16Q29O1O2O3S3}Q1tQ10Q28Q28Q16Q17O1O1S3~O1O2S40O3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3sQ1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10g00]VS41Q10Q40Q3|O3Q3rQ3uQ10Q3vQ10Q1zQ1tQ10Q16Q3xO1O2S42O3Q1tQ10Q19O2S43O3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1rQ1sQ1tQ10Q16Q17O1O2S44O4Q1vO7Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q44Q1xQ3zO4Q1vO7O7Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q3tQ3rQ3uQ10Q3vQ10Q3zQ1tQ10Q16Q3~O1O2S45O3Q44O3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1wQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1uQ1xQ3zO4Q1vO7O7S46Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q43Q3rQ3uQ10Q3vQ10Q3zQ1tQ10Q28Q18O1O2S47O3Q1uO3O4Q1vO7O8Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1uQ3rQ44O4Q1vO7O8O8O8O8O8O8O8Q1}Q22pB2121pB2122pB2123pB0124i2<4__x2pB012<i2=4__x3pB012=i2>4__x4pB012>i2?4__x5pB012?i2@4__x6pB012@i2A4__x7pB012Ai2B4__x8pB012Bi2C4__x9pB012Ci2D5__x10pB012Di2E5__x11pB012Ei2F5__x12pB012FQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q2ug00^9S48pB1000S49Q21Q10f3Q2DQ2WQ1Wf<O2f:O2O3pB1000Q2hQ48pB1000S4:Q21Q10Q2Df;f5O2Q2DQ2WQ2Sf<O2S4;f9O2O3pB1000Q49Q21Q10Q27f:f6O2Q2DQ2WQ1Wf;O2f7O2O3pB1000Q11Q12Q13f4O2Q1>f4Q2SO2O2Q4:Q21Q10f7Q2DQ2WQ2Sf;O2f6O2O3pB1000Q11Q12Q13f5O2Q1>f5Q2SO2O2S4<Q4:Q21Q10f;Q2DQ4;f7O2O3pB1000Q21Q10f7f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112Ff0f;fBf:fIfAfPfWfHf^fgfOfVf@fGfNf6fUf5f\OCpB2125i2G7__sat30pB212Gi2H7__sat29pB212HpB212Gi2I2H0pB212Ii2J2H5pB212Ji2K3H10pB212Ki2L3H15pB212Li2M3H20pB212Mi2N3H25pB212Ni2O2r4pB212Oi2P2q4pB212Pi2Q3H28pB212Qi2R3H27pB212Ri2S3H26pB212SpB212Ni2T3H24pB212Ti2U2r3pB212Ui2V2q3pB212Vi2W3H23pB212Wi2X3H22pB212Xi2Y3H21pB212YpB212Mi2Z3H19pB212Zi2[2r2pB212[i2\2q2pB212\i2]3H18pB212]i2^3H17pB212^i2_3H16pB212_pB212Li2`3H14pB212`i2a2r1pB212ai2b2q1pB212bi2c3H13pB212ci2d3H12pB212di2e3H11pB212epB212Ki2f2H9pB212fi2g2r0pB212gi2h2q0pB212hi2i2H8pB212ii2j2H7pB212ji2k2H6pB212kpB212Ji2l2H4pB212li2m1rpB212mi2n1qpB212ni2o2H3pB212oi2p2H2pB212pi2q2H1pB212qpB212Ii2r1HpB212rQ21Q10Q2GQ2GQ27Q2GQ2DQ2Gf3Q1?Q1@g00^VS4=Q1DO1O2S4>O2Q2XQ1?Q1@Q4=Q2CO1O2S4?Q1@O2S4@O2Q4?O2Q4@O2Q4>O2Q1BO2Q2Gf3Q1BO2S4AO3eQ21Q10Q2GQ2LQ1DQ2BQ2CQ2PO2O2Q1BO2Q4AO3eQ2Mg00_4S4BQ1Df3O2O6Q1HQ1DQ1FQ1DQ2NO2O2Q4BQ1DQ2NO2O6Q21Q10Q2GQ2>Q1BO2Q4AO3S4CeQ4CQ2JQ10Q1]Q10f0O2Q21Q10f0Q1HQ1DQ1EQ2EO1O2O3Q2TQ2[Q2]Q2^Q2`Q2aQ2cQ2dQ2fQ2gQ2YQ10Q2ZQ10Q2QQ2DQ2Df>Q27Q2<f8O2O2f1O2Q2SO2Q2iQ21Q10Q2DQ2Df?Q27Q2<f9O2O2f2O2S4DQ2DQ2WQ2SQ2XQ4DQ2SO2O2Q2GQ4DQ2SO2O2O3pB1000Q2\Q4DQ2SO2Q2kQ11Q12Q13Q2GQ2DQ2Df@Q27Q2<f:O2O2f3O2S4EQ2SO2S4FO2Q1>Q4FQ2SO2O2pB1000Q2_Q4EQ2SO2Q2nQ11Q1>Q2SQ2GQ2DQ2DfAQ27Q2<f;O2O2f4O2S4GQ2SO2S4HO2Q12Q4HQ13O2O2pB1000Q2bQ4GQ2SO2Q2hQ21Q10Q2XQ2DQ2DfBQ27Q2<f<O2O2f5O2S4IQ2SO2Q13O3pB1000Q2eQ4IQ2SO2Q2hQ21Q10Q2GQ2DQ2DfCQ27Q2<f=O2O2f6O2S4JQ2SO2Q4JO3pB1000Q2XQ4JQ2SO2Q10Q2GQ2DQ2DfDQ27Q2<f>O2S4KO2f7O2Q2SO2Q10Q2QQ27f0f8O2Q2SO2Q2iQ21Q10Q27f1f9O2S4LQ2DQ2WQ2SQ2XQ4LQ2SO2O2Q2GQ4LQ2SO2O2O3pB1000Q2\Q4LQ2SO2Q2kQ11Q12Q13Q2GQ27f2f:O2S4MQ2SO2S4NO2Q1>Q4NQ2SO2O2pB1000Q2_Q4MQ2SO2Q2nQ11Q1>Q2SQ2GQ27f3f;O2S4OQ2SO2S4PO2Q12Q4PQ13O2O2pB1000Q2bQ4OQ2SO2Q2hQ21Q10Q2XQ27f4f<O2S4QQ2SO2Q13O3pB1000Q2eQ4QQ2SO2Q2hQ21Q10Q2GQ27f5f=O2S4RQ2SO2Q4RO3pB1000Q2XQ4RQ2SO2Q10Q2GQ27f6f>O2Q2SO2Q10Q2QQ27Q27fLQ15Q17O1O2fKO2Q2SO2Q2iQ21Q10Q27Q27fMQ15Q17O1O2fLO2S4SQ2DQ2WQ2SQ2XQ4SQ2SO2O2Q2GQ4SQ2SO2O2O3pB1000Q2\Q4SQ2SO2Q2kQ11Q12Q13Q2GQ27Q27fNQ15Q17O1O2fMO2S4TQ2SO2S4UO2Q1>Q4UQ2SO2O2pB1000Q2_Q4TQ2SO2Q2nQ11Q1>Q2SQ2GQ27Q27fOQ15Q17O1O2fNO2S4VQ2SO2S4WO2Q12Q4WQ13O2O2pB1000Q2bQ4VQ2SO2Q2hQ21Q10Q2XQ27Q27fPQ15Q17O1O2fOO2S4XQ2SO2Q13O3pB1000Q2eQ4XQ2SO2Q2hQ21Q10Q2GQ27Q27fQQ15Q17O1O2fPO2S4YQ2SO2Q4YO3pB1000Q2XQ4YQ2SO2Q10Q2GQ27Q27fRQ15Q17O1O2fQO2Q2SO2Q10Q2QfMQ2SO2Q2iQ21Q10fNQ2DQ2WQ2SQ2XfNQ2SO2O2Q2GfNQ2SO2O2O3pB1000Q2\fNQ2SO2Q2kQ11Q12Q13Q2GfOQ2SO2S4ZO2Q1>Q4ZQ2SO2O2pB1000Q2_fOQ2SO2Q2nQ11Q1>Q2SQ2GfPQ2SO2S4[O2Q12Q4[Q13O2O2pB1000Q2bfPQ2SO2Q2hQ21Q10Q2XfQQ2SO2Q13O3pB1000Q2efQQ2SO2Q2hQ21Q10Q2GfRQ2SO2fRO3pB1000Q2XfRQ2SO2Q10Q2GfSQ2SO2Q10Q2QfYQ2SO2Q2iQ21Q10fZQ2DQ2WQ2SQ2XfZQ2SO2O2Q2GfZQ2SO2O2O3pB1000Q2\fZQ2SO2Q2kQ11Q12Q13Q2Gf[Q2SO2S4\O2Q1>Q4\Q2SO2O2pB1000Q2_f[Q2SO2Q2nQ11Q1>Q2SQ2Gf\Q2SO2S4]O2Q12Q4]Q13O2O2pB1000Q2bf\Q2SO2Q2hQ21Q10Q2Xf]Q2SO2Q13O3pB1000Q2ef]Q2SO2Q2hQ21Q10Q2Gf^Q2SO2f^O3pB1000Q2Xf^Q2SO2Q10Q2Gf_Q2SO2Q10f5Q3:O1Q11Q23Q1>f0Q2SO2O2Q3;Q3<fEQ3:O1Q11Q3=Q1>f@Q2SO2O2Q3>Q3?Q3@Q3AQ3BQ3CQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q3DQ1dQ3EQ3FQ10Q3IQ10Q3JQ3JQ3JQ3JQ3JQ3aO1S4^O1S4_O1S4`O1S4aO1S4bO2S4cQ3FQ10Q3GQ10Q3HQ3IQ10Q4aO2S4dO3Q3FQ10Q3IQ10Q4^O2S4eQ3FQ10Q3WQ3FQ10Q3dQ3\O3O3O3O3O3Q3]Q3FQ10Q3`Q3FQ10Q3GQ10Q3HQ3IQ10Q3JQ4bO1O2S4fO3Q3FQ10Q4cQ3FQ10Q4dQ3FQ10Q3GQ10Q3HQ3IQ10Q4_O2S4gO3Q3FQ10Q3bQ3FQ10Q3TQ3FQ10Q3iQ3eO3O3O3O3O3O3O3O3Q3gO2O2Q3DQ1dQ3EQ3FQ10Q3GQ10Q3HQ4cO3S4hQ3FQ10Q4dQ3FQ10Q3GQ10Q3HQ4eO3Q3FQ10Q3VQ3FQ10Q3cQ3hO3O3O3O3O3Q3]Q3FQ10Q3`Q3FQ10Q4fQ3FQ10Q4hQ3FQ10Q3IQ10Q4`O2Q3FQ10Q4gQ3FQ10Q4eQ3FQ10Q3UQ3FQ10Q3GQ10Q3HQ3iO3Q3jO3O3O3O3O3O3O3O3Q3gO2O2Q3DQ1dQ3]Q3FQ10Q3^Q10Q3_Q10Q1@O2S4iQ3XO3Q3FQ10Q3YQ3FQ10Q3jQ3^Q10Q4iQ3[O3O3O3O3Q3gO2Q3DQ1dQ3EQ3fQ3]Q3FQ10Q3[Q3FQ10Q3XQ3ZO3O3Q3gO2O2Q1cQ1dO1O3O3O3O3Q1eQ1dO1Q3kQ10Q3kQ10Q3kQ10Q3of4Q3pO4f2Q3kQ10Q3nf6Q1fQ10f>O2O4O4f1Q3kQ10Q3kQ10Q3lf5Q1fQ10f=O2O4f3Q3kQ10Q3mf7Q1fQ10f?O2O4O4O4Q1hQ10O1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q3|Q3rQ3uQ10Q3vQ10Q3zQ3wO3Q47O3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1tQ10Q29O2S4jQ3rQ3uQ10Q3}Q43O3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1rQ1sQ3tO4Q1vO7Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q3tQ1xQ3zO4Q1vO7O7Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q41Q10Q41Q10Q1tQ10Q3~O2S4kQ1qQ10Q15Q17O1O2O3Q3|O3Q3rQ3uQ10Q3vQ10Q3zQ3yO3Q3tO3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1rQ1sQ1tQ10Q28Q17O1O2S4lO4Q1vO7Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q4lQ1xQ3zO4Q1vO7O7Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q41Q10Q1uQ44O3S4mQ3rQ3uQ10Q3vQ10Q3zQ42O3Q4lO3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ46Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3{Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q3uQ10Q3uQ10Q4kQ41Q10Q1qQ10Q2<O2Q4jO3O3Q44O3Q3rQ3uQ10Q3vQ10Q3zQ40O3Q1uO3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1rQ1sQ45O4Q1vO7Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q45Q1xQ1yO4Q1vO7O7Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1iQ1jQ10O1Q1kQ1lQ1lQ1mQ3qQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1yQ3rQ1rO4Q1vO7O6Q1|Q1lO1Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q3zQ3rQ3uQ10Q3vQ10Q1yQ44O3Q45O3O4Q1vO7O8Q1|Q1lO1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q43Q3rQ47O4Q1vO7Q1|Q1lO1Q1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10g00_cQ10Q1qQ10Q15Q2RO1S4nO2S4oO2Q1sQ4mO4Q1vO7Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q4mQ1xQ4oO4Q1vO7O7Q1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q4lQ3rQ3tO4Q1vO7O7O8O8O8O8O8O8O8O8O8O8O8Q1}Q22pB2121pB2122pB2123pB0124pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DpB012EpB012Fi2s5__x13pB012si2t5__x14pB012ti2u5__x15pB012uQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q4:Q21Q10f6Q2DQ2WQ2Sf?O2f9O2S4pO3pB1000Q4:Q21Q10f8Q4pO3pB1000Q4<Q4:Q21Q10Q27Q27f8Q15Q17O1O2f9O2Q2DQ2WQ2Sf@O2f7O2O3pB1000Q11Q12Q13f6O2Q1>f6Q2SO2O2S4qQ4:Q21Q10Q27f6f7O2Q2DQ2WQ2SfAO2f8O2O3pB1000Q4qQ4:Q21Q10Q2DQ2Df<Q4KO2f9O2Q2DQ2WQ2SfBO2f8O2O3pB1000Q11Q12Q13fAO2Q1>fAQ1@O2O2Q2VQ48pB1000Q21Q10Q2SQ2DQ2WQ1@f;O2fCO2O3pB1000Q21Q10fAfBO3Q11Q11Q12Q2?Q4nO1Q27f;f<O2S4rO2Q1>Q4rQ4nO2O2Q21Q10f=f>O3O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112spB112tpB112uf0f8f?fFfMfTfZf7f>fbfgfhfEfLf[fSf=fDf4fKf3fRf2fYf1f`fcOJpB2125pB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212NpB212TpB212UpB212VpB212WpB212XpB212YpB212MpB212ZpB212[pB212\pB212]pB212^pB212_pB212LpB212`pB212apB212bpB212cpB212dpB212epB212KpB212fpB212gpB212hpB212ipB212jpB212kpB212JpB212lpB212mpB212npB212opB212ppB212qpB212IpB212rQ11Q11Q12Q2AQ27Q2GQ2DQ2Df7Q27Q2<f1O2O2S4sQ4@O2Q4?O2Q4@O2S4tO2Q1>Q4tQ2@O2O2Q21Q10Q2GQ4tQ1BO2Q2GQ27Q27f7Q15Q17O1O2f6O2Q1BO2S4uO3O2eQ11Q11Q12Q2AQ2BQ2CQ4sO2S4vO2Q1>Q4vQ2@O2O2Q21Q10Q2GQ4vQ1BO2Q4uO3O2ei2v2EupB212vi2w1upB212wi2x1EpB212xQ1HQ1DQ2IO2g00`Ff4Q1LQ1OQ1SQ1TQ1VQ1ZQ1[Q1\Q1aQ1YQ1bQ1NQ10Q1cQ1dO1Q1eQ1dO1Q1gQ1hQ10O1Q1iQ1jQ10O1Q1kQ1lQ1lQ1mQ1nQ1jQ10O1Q1kQ1lQ1lQ1mQ1wQ1oQ1jQ10O1Q1kQ1lQ1lQ1mQ1pQ10Q1uQ1sQ1qQ10Q1=O2O4Q1vO7O7Q1|Q1lO1Q1{O8Q1}Q22pB2121pB2122pB2123pB0124Q10Q11Q23Q12f0Q1=O2O2Q25pB1000pB1124f0f;f9O2pB2125pB2126pB2127pB2128pB2127pB2129pB2126O2O6g00acQ2>Q2<O2g00bAQ2>f0O2O6i2y2RxpB212yQ11Q11Q12Q2Ag00c_f3f2O2S4wO2Q1>Q4wQ2@O2O2Q21Q10Q2GQ4wQ1BO2Q2GQ27Q27f3Q15Q17O1O2f2O2Q1BO2O3O2ei2z3HpmpB012zi2{3HsspB012{i2|2pmpB012|i2}2sspB012}o").
Qed.

Lemma tally_b0 : forall dv e, dv mod 2^32 = e mod 2^32 -> bv_unsigned (wz dv) mod 2^8 = wrap8 (wrap16 (wrap32 e)) mod 2^8.
Proof.
  intros dv e E. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. unfold wrap8, wrap16, wrap32.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  change (2^64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1 : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (Z.shiftr (Z.land dv 18446744073709551615) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. unfold wrap8, wrap16, wrap32.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2^64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_dd : forall dv e, dv mod 2^32 = e mod 2^32 ->
  Z.land (Z.land (dv + -1) 18446744073709551615) 65535 = (e + -1) mod 2^16.
Proof.
  intros dv e E. change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_sx16_inc : forall v, 0 <= v < 65536 -> le2 (wz (bv_unsigned (sx16 (wz v)) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_swrap16_inc : forall v, 0 <= v < 65536 ->
  le2 (wz (bv_swrap 16 (Z.land v 18446744073709551615) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. apply le2_wz_mod. rewrite Z_to_bv_unsigned. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_sx16_wz : forall v, 0 <= v < 65536 -> le2 (sx16 (wz v)) = le2 (wz v).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1_mod : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (Z.shiftr (dv mod 18446744073709551616) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E. rewrite <- (tally_b1 dv e E). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma tally_dd_mod : forall dv e, dv mod 2^32 = e mod 2^32 ->
  Z.land ((dv + -1) mod 18446744073709551616) 65535 = (e + -1) mod 2^16.
Proof.
  intros dv e E. rewrite <- (tally_dd dv e E). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma le2_swrap16_inc_mod : forall v, 0 <= v < 65536 ->
  le2 (wz (bv_swrap 16 (v mod 18446744073709551616) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. rewrite <- (le2_swrap16_inc v Hv). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.
