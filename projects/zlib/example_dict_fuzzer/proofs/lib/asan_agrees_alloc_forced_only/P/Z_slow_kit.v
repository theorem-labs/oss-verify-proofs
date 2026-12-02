(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_slow_kit () := "i99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit3Box00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z6moduloI45stdpp9bitvector;definitions2bv00I47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqK47Corelib7Numbers7BinNums1N02C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions@Z_to_bv_unsignedC47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1N00I47Corelib4Init5Logic3and00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4list01K47Corelib4Init5Logic2eq01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit6Z8_eqmC35stdpp7tactics<f_equal_helpK47Corelib4Init9Datatypes3nat02C4ELinuxProcessSemantics?LinuxProcessSem6BvBase=Z_to_le_bytesC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le1K47Corelib4Init9Datatypes3nat01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview3av8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Arr5u8arrC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_lenC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics<write_to_memC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P7Z_dview9av8_writec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P:Z_slow_kit6le1_Z8C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z6ZIface3arrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Image5psegsK47Corelib7Numbers7BinNums1Z01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_SLOW_HEAD : Z := 0x19b44.
Definition Z_SLOW_LTAIL : Z := 0x19b20.
Definition Z_SLOW_TAIL : Z := 0x1a058.
Definition Z_SLOW_EPI : Z := 0x1a2a8.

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

Definition slow_frame (flush : Z) (r : sregs) : list cell :=
  [C8 (wz 4097); C8 (wz 4294967295); C8 (wz flush); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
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
Proof.
ltac2:(KReplay.run1 (kr_t_Z_slow_kit ()) [] "h01Hh12H0h21Pp;1g0000R0j10Tp-0f0R1#0P0f1f2R0P1P1X00P1O1n101000000110000W1W2o"). Qed.

Definition SINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells psegs m (bv_unsigned (r_sp r) + -128) (slow_frame flush r)
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition SK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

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

Definition Z_SLOW_HASH : Z := 0x19b90.
Definition KH (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' -> le4 w13 = le4 (wz (ds_match_start X)) ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 y9 y10 y11 (wz (ds_match_length X)) w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_HASH) fc None m' (seg_rom psegs)).

Definition Z_SLOW_DECIDE : Z := 0x19c74.
Definition KD (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 y9 (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_DECIDE) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

End KIT.

Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Ltac with_mem k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => k mm end.
Ltac name_mem id := with_mem ltac:(fun mm => rename mm into id).

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_slow_kit ()) [] "h02b1h12b2h21nh31zh41Hh52H0h61xh71yp;1p;2p;3p;6g001Qj14Tg0026j1:Tg002Tj2=Tg0031j26Tg003Qj12Tg0044j33Tg004Nj20Tg0058j3<Tg005\j1;Tg006:j28Tg006`j25Tg007Fj27Tg0085j69Tg008SR0f1R1f0R233p=1g0091#4R3#:%43#4R3#:'=R4,611624'1g009VR4%22R5%21R6g00:4f2R7#2?312f3R8/071081'1R9[10711072'1%28?371[R:f4R;#2?387\9A<712P2n2001000000120000000W1W0W2P:^16^05^24P2%;3R31838R41837R5P01538R61034R4,12X30P01537R:153;/12X30P1116:e10351737E9P41738E9O4b5W4X70X60o"). Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof.
ltac2:(KReplay.run1 (kr_t_Z_slow_kit ()) [] "h01Hh11vh21wp;1p;2p;3p;8g001Qj10Tg005\j1:Tg003Qj13Tg004Nj28Tg0026j15Tg002Tj2BTg0031j24Tg0044j31Tg00:Oj1=Tg006:j26Tg00:oj22j1;j3?Tg00;Oj1<Tg00;oj29Tg00<Ij3CTg00=kj87Tg00>Hj1ATg00>gj2@Tg00?dj1>Tg0091#0R0#0#0R1#0#0#0#:R2#3g008SR3f1R4,82%50%51'BR0'4f0R5/40513%:1R1#3R3#=R0P0f2R6,82R2,61R7,231614R1,23%<3R8P8P3P0\0R9%;3R:P:P7P1P9\3/9:AC245G71908G7g00A>#A/@2A?318R8510e%>6=108eW0W1W2o"). Qed.

Lemma av8_write_le1 : forall m A a n i (w : word) v,
  u8arr psegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> bv_unsigned w mod 2^8 = v mod 2^8 ->
  u8arr psegs (write_to_mem m (wa (A + i)) (le1 w)) A (av8 (arr_set a i v) n).
Proof.
ltac2:(KReplay.run1 (kr_t_Z_slow_kit ()) [] "h01Ah13ARRh21Eh32Hih42Hnh51ah61ih71lh81mh91nh:1vh;1wp;1p;2p;4p;3p;;p;6g001Qj10Tg005\j11Tg003Qj13Tg00A]j19Tg00B?j26Tg00C[j42Tg00E7j25Tg00ESj2>Tg00:4j2<Tg00Eoj2;Tg004Nj28Tg0026j14Tg002Tj2:Tg0031j27Tg0044j3KTg00:Oj1JTg006:j2ITg00;Oj1HTg00:oj3BTg00GNj2?Tg00Gkj1@Tg00IDj3ATg00JHj4=Tg00;oj2CTg00Kgl;DTg00?dj1ETg00MIj3FTg0085j6GTg0091#0R0#0#0R1#0#0#0#1R2#3R3%11R4#3R5#9[g008SR6g00Nkg00PFR7f6R8f5R9f4R:f3R;'6C2g00Qd/5;1>;:'<1;68,59182:%40%41':R1'717;15K6%J5R11I4:R4%H55B5P7f;f:R7f7R0'?#@f0R23AP7P6f9R<P0P9C=f8R='6C2X71P7P<P=P0P8P4P:P;f2f11C54M;D%E9AF9:2EGW2W4W3W1X:6X;3X66X96W5W0W8o"). Qed.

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

Definition Z_GOT_LENGTH_CODE : Z := 0x29620.

Ltac ld8ro TAB a n A idx v Ev RNG :=
  let RD := fresh "RD" in
  pose proof (u8ro_read psegs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) TAB (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD;
  let RV := fresh "R" v in
  assert (RV : 0 <= arr_get a idx < 256) by RNG;
  remember (arr_get a idx) as v eqn:Ev;
  zs; cbv beta; rewrite (bv8_small v) by lia; clear RD.

Definition dist_reg (ss pm : Z) : Z :=
  bv_swrap 32 (bv_unsigned (wz ss) + Z.lxor (bv_unsigned (sx32 (wz pm))) 18446744073709551615).

