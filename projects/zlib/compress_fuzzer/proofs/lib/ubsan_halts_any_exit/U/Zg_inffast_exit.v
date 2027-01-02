(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_ukit Z_infl_pure Z_infl_c_pure Z_infl_c_tab Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem RefInffast_run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_inffast_exit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition brk_s (s : inflate_state) (mm : option (Z * option Z)) : inflate_state :=
  match mm with Some (md, _) => iset_mode s md | None => s end.
Definition brk_c (c : icall) (mm : option (Z * option Z)) : icall :=
  match mm with Some (_, Some g) => icset_msg c g | _ => c end.

Definition TPOST (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (me : mem) (res : fstep) : machine_state -> Prop :=
  match res with
  | FCont f' => fun ms' => exists x1 x5 x6 x7 x9 x13 x23 x27 x29 m',
      ms' = FFL X s c r f' PC_FF_COND x1 x5 x6 x7 x9 x13 x23 x27 x29 m'
      /\ munch (ffWb X) me m' /\ wmono usegs me m' /\ mem_inv usegs m' /\ FFM X s c r sv f' m' /\ FINV X s c f'
  | FBreak f' md g => fun ms' => exists x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
      ms' = FFX X s c r f' x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m'
      /\ munch (ffWb X) me m' /\ wmono usegs me m' /\ mem_inv usegs m'
      /\ FFMg X s c r sv (brk_s s (Some (md, g))) (brk_c c (Some (md, g))) f' m' /\ FINV X s c f'
  end.

















Lemma land7_mod8 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma shiftr3_div8 : forall b, 0 <= b -> Z.shiftr b 3 = b / 8.
Proof. intros b Hb. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma ff_giveback_bits : forall b, 0 <= b <= 63 -> wrap32 (b - Z.shiftl (Z.shiftr b 3) 3) = Z.land b 7.
Proof.
  intros b Hb. rewrite land7_mod8, Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^3) with 8.
  rewrite wrap32_id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.
Lemma ff_avail_if : forall a l k, (if a <? l then k + (l - a) else k - (a - l)) = l - a + k.
Proof. intros a l k. destruct (a <? l); lia. Qed.

Lemma lxor_zero_eq : forall a b, Z.lxor a b = 0 -> a = b.
Proof.
  intros a b H. apply (f_equal (fun x => Z.lxor x b)) in H. cbn beta in H.
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r, Z.lxor_0_l in H. exact H.
Qed.
Lemma chk_false : forall a q, 0 <= q -> q < a ->
  bv_eqb (wz (Z.lxor (Z.b2z (0 <? a)) (Z.b2z (Z.lxor a q <? 1)))) (wz 0) = false.
Proof.
  intros a q Hq Ha.
  assert (E1 : (0 <? a) = true) by (apply Z.ltb_lt; lia).
  assert (NZ : Z.lxor a q <> 0) by (intro H; apply lxor_zero_eq in H; lia).
  assert (NN : 0 <= Z.lxor a q) by (apply Z.lxor_nonneg; lia).
  assert (E2 : (Z.lxor a q <? 1) = false) by (apply Z.ltb_nlt; lia).
  rewrite E1, E2. vm_compute. reflexivity.
Qed.

Lemma ffx_land63 : forall x, 0 <= x < 2^63 -> Z.land x (2^63) = 0.
Proof.
  intros x Hx. apply Z.bits_inj_0. intros n. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases n 63) as [Hn|Hn].
  - rewrite Z.pow2_bits_eqb by lia. replace (63 =? n) with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
  - destruct (Z.eq_dec n 63) as [->|Hne].
    + replace (Z.testbit x 63) with false by (symmetry; rewrite Z.testbit_false by lia; rewrite Z.div_small by lia; reflexivity).
      apply andb_false_l.
    + rewrite Z.pow2_bits_eqb by lia. replace (63 =? n) with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
Qed.
Lemma ffx_lx63 : forall x, 0 <= x < 9223372036854775808 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x Hx. change 9223372036854775808 with (2^63) in *. symmetry. apply Z.add_nocarry_lxor. apply ffx_land63. lia.
Qed.
Lemma ffx_lx63h : forall y, 0 <= y < 9223372036854775808 -> Z.lxor (y + 9223372036854775808) 9223372036854775808 = y.
Proof.
  intros y H. rewrite <- (ffx_lx63 y H). rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.
Lemma ffx_landM : forall x, 0 <= x < 18446744073709551616 -> Z.land x 18446744073709551615 = x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
Lemma ffx_landM_neg : forall x, -18446744073709551616 <= x < 0 -> Z.land x 18446744073709551615 = x + 18446744073709551616.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite <- (Z.mod_add x 1 18446744073709551616) by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma ffx_trap_eq : forall E, -4611686018427387904 < E < 4611686018427387904 ->
  Z.b2z (9223372036854775808 <? Z.lxor (Z.land E 18446744073709551615) 9223372036854775808)
  = Z.b2z (Z.lxor (Z.land (5 + - Z.land E 18446744073709551615) 18446744073709551615) 9223372036854775808 <? 9223372036854775813).
Proof.
  intros E HE.
  destruct (Z.le_gt_cases 0 E) as [HE0|HE0].
  - rewrite (ffx_landM E) by lia.
    destruct (Z.le_gt_cases E 5) as [H5|H5].
    + rewrite (ffx_landM (5 + - E)) by lia.
      rewrite (ffx_lx63 E) by lia. rewrite (ffx_lx63 (5 + - E)) by lia.
      destruct (9223372036854775808 <? E + 9223372036854775808) eqn:H1; destruct (5 + - E + 9223372036854775808 <? 9223372036854775813) eqn:H2.
      all: cbn [Z.b2z]; try reflexivity.
      all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
      all: try (exfalso; lia).
    + rewrite (ffx_landM_neg (5 + - E)) by lia.
      replace (5 + - E + 18446744073709551616) with ((9223372036854775808 + (5 - E)) + 9223372036854775808) by lia.
      rewrite ffx_lx63h by lia. rewrite (ffx_lx63 E) by lia.
      destruct (9223372036854775808 <? E + 9223372036854775808) eqn:H1; destruct (9223372036854775808 + (5 - E) <? 9223372036854775813) eqn:H2.
      all: cbn [Z.b2z]; try reflexivity.
      all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
      all: try (exfalso; lia).
  - rewrite (ffx_landM_neg E) by lia.
    replace (5 + - (E + 18446744073709551616)) with (5 + - E - 18446744073709551616) by lia.
    rewrite (ffx_landM_neg (5 + - E - 18446744073709551616)) by lia.
    replace (5 + - E - 18446744073709551616 + 18446744073709551616) with (5 - E) by lia.
    replace (E + 18446744073709551616) with ((9223372036854775808 + E) + 9223372036854775808) by lia.
    rewrite ffx_lx63h by lia. rewrite (ffx_lx63 (5 - E)) by lia.
    destruct (9223372036854775808 <? 9223372036854775808 + E) eqn:H1; destruct (5 - E + 9223372036854775808 <? 9223372036854775813) eqn:H2.
    all: cbn [Z.b2z]; try reflexivity.
    all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
    all: try (exfalso; lia).
Qed.
Lemma ffx_trap_nn : forall E, 0 <= E < 4611686018427387904 ->
  negb (bv_eqb (wz (Z.b2z (9223372036854775808 <? Z.lxor E 9223372036854775808)))
               (wz (Z.b2z (Z.lxor (Z.land (5 + - E) 18446744073709551615) 9223372036854775808 <? 9223372036854775813))))
  = false.
Proof.
  intros E HE.
  assert (EQ : Z.b2z (9223372036854775808 <? Z.lxor E 9223372036854775808)
             = Z.b2z (Z.lxor (Z.land (5 + - E) 18446744073709551615) 9223372036854775808 <? 9223372036854775813)).
  { destruct (Z.le_gt_cases E 5) as [H5|H5].
    + rewrite (ffx_landM (5 + - E)) by lia.
      rewrite (ffx_lx63 E) by lia. rewrite (ffx_lx63 (5 + - E)) by lia.
      destruct (9223372036854775808 <? E + 9223372036854775808) eqn:H1; destruct (5 + - E + 9223372036854775808 <? 9223372036854775813) eqn:H2.
      all: cbn [Z.b2z]; try reflexivity.
      all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
      all: try (exfalso; lia).
    + rewrite (ffx_landM_neg (5 + - E)) by lia.
      replace (5 + - E + 18446744073709551616) with ((9223372036854775808 + (5 - E)) + 9223372036854775808) by lia.
      rewrite ffx_lx63h by lia. rewrite (ffx_lx63 E) by lia.
      destruct (9223372036854775808 <? E + 9223372036854775808) eqn:H1; destruct (9223372036854775808 + (5 - E) <? 9223372036854775813) eqn:H2.
      all: cbn [Z.b2z]; try reflexivity.
      all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
      all: try (exfalso; lia). }
  rewrite EQ. rewrite bv_eqb_refl. reflexivity.
Qed.
Lemma ffx_lts_small : forall a b : Z, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_lts. rewrite !signed_wz by lia. reflexivity. Qed.
Lemma ffx_lts_nt : forall a, 0 <= a < 4611686018427387904 -> negb (bv_lts (wz (a + 5)) (wz a)) = true.
Proof.
  intros a H. rewrite ffx_lts_small by lia.
  replace ((a + 5) <? a) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma ffx_trap_nn257 : forall E, 0 <= E < 4611686018427387904 ->
  negb (bv_eqb (wz (Z.b2z (9223372036854775808 <? Z.lxor E 9223372036854775808)))
               (wz (Z.b2z (Z.lxor (Z.land (257 + - E) 18446744073709551615) 9223372036854775808 <? 9223372036854776065))))
  = false.
Proof.
  intros E HE.
  assert (EQ : Z.b2z (9223372036854775808 <? Z.lxor E 9223372036854775808)
             = Z.b2z (Z.lxor (Z.land (257 + - E) 18446744073709551615) 9223372036854775808 <? 9223372036854776065)).
  { destruct (Z.le_gt_cases E 257) as [H5|H5].
    + rewrite (ffx_landM (257 + - E)) by lia.
      rewrite (ffx_lx63 E) by lia. rewrite (ffx_lx63 (257 + - E)) by lia.
      destruct (9223372036854775808 <? E + 9223372036854775808) eqn:H1; destruct (257 + - E + 9223372036854775808 <? 9223372036854776065) eqn:H2.
      all: cbn [Z.b2z]; try reflexivity.
      all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
      all: try (exfalso; lia).
    + rewrite (ffx_landM_neg (257 + - E)) by lia.
      replace (257 + - E + 18446744073709551616) with ((9223372036854775808 + (257 - E)) + 9223372036854775808) by lia.
      rewrite ffx_lx63h by lia. rewrite (ffx_lx63 E) by lia.
      destruct (9223372036854775808 <? E + 9223372036854775808) eqn:H1; destruct (9223372036854775808 + (257 - E) <? 9223372036854776065) eqn:H2.
      all: cbn [Z.b2z]; try reflexivity.
      all: (try rewrite Z.ltb_lt in H1); (try rewrite Z.ltb_ge in H1); (try rewrite Z.ltb_lt in H2); (try rewrite Z.ltb_ge in H2).
      all: try (exfalso; lia). }
  rewrite EQ. rewrite bv_eqb_refl. reflexivity.
Qed.
Lemma ffx_lts_nt257 : forall a, 0 <= a < 4611686018427387904 -> negb (bv_lts (wz (a + 257)) (wz a)) = true.
Proof.
  intros a H. rewrite ffx_lts_small by lia.
  replace ((a + 257) <? a) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma ffx_trap_false : forall E, -4611686018427387904 < E < 4611686018427387904 ->
  negb (bv_eqb (wz (Z.b2z (9223372036854775808 <? Z.lxor (Z.land E 18446744073709551615) 9223372036854775808)))
               (wz (Z.b2z (Z.lxor (Z.land (5 + - Z.land E 18446744073709551615) 18446744073709551615) 9223372036854775808 <? 9223372036854775813))))
  = false.
Proof. intros E HE. rewrite (ffx_trap_eq E HE). rewrite bv_eqb_refl. reflexivity. Qed.

Definition ff_exit_post (X : ictx) (r : iregs) (w : iw) (sv : ffsave) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m',
    ms' = MS (mkR (fs_ra sv) (wz (bv_unsigned (ix_sp X) + -256)) (ix_gp X) (ix_tp X) x5 x6 x7 (fs_x8 sv) (fs_x9 sv) x10 x11 x12 x13 x14 x15 x16 x17
                 (fs_x18 sv) (fs_x19 sv) (fs_x20 sv) (fs_x21 sv) (fs_x22 sv) (fs_x23 sv) (fs_x24 sv) (fs_x25 sv) (fs_x26 sv) (fs_x27 sv) x28 x29 x30 x31)
             (ix_F X) (ret_pc (fs_ra sv)) (ix_fc X) None m' (seg_rom usegs)
    /\ munch [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ IMEMg (fun X' _ m0 => iframe X' r m0) X (LOAD w) m'.

Lemma ff_exit : forall (X : ictx) s c r sv f mm (x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) m,
  ix_ok X -> ff_restored s c r -> ff_typed X s c r -> FINV X s c f -> exit_ok f = true ->
  FFMg X s c r sv (brk_s s mm) (brk_c c mm) f m ->
  iframe X r m -> stk usegs m (ix_lo X) (ff_sp X) -> ilens m (ix_L X) s -> iwork m (ix_L X) s ->
  munch (ix_W X) (ix_m0 X) m -> wmono usegs (ix_m0 X) m ->
  evt usegs (ff_exit_post X r (LOAD (ff_post s c r (ffx_of s c r) (ff_fin f) mm)) sv m)
    (FFX X s c r f x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m).
Proof.
  intros X s c r sv f mm x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m XO HRS HT FI XOK HM FRM STK Gl Gw MU WM.
  ffx_pose HRS HT.
  destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas).
  destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes).
  assert (NIN : arr_len (ic_input c) = arr_len (ix_input X)) by (rewrite Pin; reflexivity).
  unfold exit_ok in XOK. apply Z.leb_le in XOK. rewrite shiftr3_div8 in XOK by lia.
  destruct HM as (FR & GA & GT & ZS & Gc & Gwin & IN & OUT & MI & ARRS & LAY).
  destruct FRM as (j0 & j & FRM). unfold iframe_cells in FRM. unfold ix_W in MU. unfold iin in IN. unfold iout in OUT.
  ix_open XO. unfold FFX, PC_FF_EXIT, ff_sp in *. unfold ff_frame_cells in FR.
  assert (RH64 : 0 <= f_hold f < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Fh)|]. apply Z.pow_le_mono_r; lia. }
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 40); (il_As (ix_L X) + 96, il_As (ix_L X) + 108)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  (* Kept folded, so that lia does not split it: the step tactics derive this separation themselves, and a split
     into its two block orders doubles the paths below. *)
  pose proof (xo_os _ XO) as SEPOS.
  assert (SEPO : il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= il_S (ix_L X)) by (pose proof (xo_stack _ XO) as P1; pose proof (xo_no _ XO) as P2; destruct P1 as (A & B & C & D & E); destruct P2 as (F & G); lia).
  assert (LOBP : 0 <= f_out f <= Z.of_nat (length (ix_rest0 X))) by lia.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) LOBP) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  destruct mm as [[md [g|]]|]; cbn [brk_s brk_c] in GA, ZS; open_isA GA; open_izs ZS;
    (zs; rewrite srliw3_small by lia; pose proof (conj (Z.div_pos (f_bits f) 8 ltac:(lia) ltac:(lia)) (Z.div_lt_upper_bound (f_bits f) 8 8 ltac:(lia) ltac:(lia))) as RQ;
     set (q := f_bits f / 8) in *;
     zs; br_false; zs; zs; zs; zs; zs; rewrite (chk_false (il_NI (ix_L X) + f_in f) q ltac:(lia) ltac:(lia)); cbn iota; zs; zs; zs; zs; br_cases K1;
     [ zs; zs; zs; zs; zs; zs; rewrite (ffx_trap_nn (il_NI (ix_L X) + f_in f + - q + - (il_NI (ix_L X) + x_last (ffx_of s c r))) ltac:(lia)); cbn iota
     | zs; zs; zs; rewrite (ffx_lts_nt (il_NI (ix_L X) + x_last (ffx_of s c r) + - (il_NI (ix_L X) + f_in f + - q)) ltac:(lia)); cbn iota ];
     zs; zs; br_cases K2;
     first [ (zs; zs; zs; zs; zs; zs; rewrite (ffx_trap_nn257 (il_NO (ix_L X) + f_out f + - (il_NO (ix_L X) + x_end (ffx_of s c r))) ltac:(lia)); cbn iota) | (zs; zs; zs; rewrite (ffx_lts_nt257 (il_NO (ix_L X) + x_end (ffx_of s c r) + - (il_NO (ix_L X) + f_out f)) ltac:(lia)); cbn iota) ]
  ).
  all: (do 22 zs;
     release_frame FR STK (bv_unsigned (ix_sp X) + -256); zs;
     itr_groups MUf WMf;
     apply evt_done; unfold ff_exit_post; do 16 eexists; split; [reflexivity|];
     split; [exact MUf|]; split; [exact WMf|]; split; [assumption|];
     unfold ff_post, LOAD; cbn [w_s w_c w_r];
     unfold ff_fin; cbn [f_in f_out f_hold f_bits f_ob fset_in fset_bits fset_hold];
     rewrite ff_giveback_bits, zmask_ones, shiftr3_div8, !ff_avail_if by (rewrite ?land7_mod8 by lia; Z.div_mod_to_equations; lia); fold q;
     apply IMEMg_intro; inorm;
     [ exists j0, j; unfold iframe_cells; inorm; exact FRM
     | exact STK
     | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
     | constructor; inorm;
       [ unfold isA, isA_cells; inorm; close_cells GA
       | unfold isT, isT_cells; inorm; exact GT
       | unfold ilens; inorm; exact Gl | unfold iwork; inorm; exact Gw | unfold icodes; inorm; exact Gc
       | unfold iwin; inorm; unfold iwin in Gwin; exact Gwin
       | unfold iarrs; inorm; exact ARRS | unfold ilay_ok; inorm; exact LAY ]
     | exact IN
     | unfold iout; erewrite iout_bytes_ext by reflexivity; exact OUT
     | assumption | exact MU | exact WM ]).
  all: (rewrite clang_mask32 by (rewrite land7_mod8 by lia; Z.div_mod_to_equations; lia); reflexivity).
Qed.

Definition ff_brk_post (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (f : ffs) (mm : option (Z * option Z)) (m : mem)
  : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
    ms' = FFX X s c r f x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 m'
    /\ munch [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ FFMg X s c r sv (brk_s s mm) (brk_c c mm) f m'.

Local Ltac brk_open XO HT HM c f :=
  let ARRS := fresh "ARRS" in let LAY := fresh "LAY" in let LIN := fresh "LIN" in let LOB := fresh "LOB" in
  destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas);
  destruct HM as (FR & GA & GT & ZS & Gc & Gwin & IN & OUT & MI & ARRS & LAY);
  unfold iin in IN; unfold iout in OUT; ix_open XO; unfold FFL, ff_sp in *; unfold ff_frame_cells in FR; open_isA GA; open_izs ZS;
  lazymatch goal with X : ictx |- _ =>
    pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN;
    pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (f_ob f)) (f_out f) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB;
    apply (f_equal Z.of_nat) in LOB
  end.

Local Ltac brk_close FR GA GT ZS Gc Gwin IN OUT ARRS LAY MUf WMf :=
  itr_groups MUf WMf; apply evt_done; unfold ff_brk_post; do 21 eexists; split; [eapply FFX_intro; reflexivity|];
  split; [exact MUf|]; split; [exact WMf|]; split; [assumption|];
  unfold FFMg; cbn [brk_s brk_c]; inorm;
  split; [unfold ff_frame_cells; exact FR|]; split; [unfold isA, isA_cells; inorm; close_cells GA|]; split; [exact GT|];
  split; [eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS|];
  split; [exact Gc|]; split; [exact Gwin|]; split; [exact IN|]; split; [exact OUT|]; split; [assumption|]; split; [exact ARRS| exact LAY].

Lemma ff_brk1 : forall (X : ictx) s c r sv f here (x1 x5 x6 x7 x9 x23 x27 x29 : word) m,
  ix_ok X -> ff_restored s c r -> ff_typed X s c r -> FINV X s c f -> FFM X s c r sv f m ->
  evt usegs (ff_brk_post X s c r sv f (if negb (Z.land (code_op here) 32 =? 0) then Some (TYPE, None)
                                      else Some (BAD, Some MSG_ff_invalid_literal_length_code)) m)
    (FFL X s c r f PC_FF_BRK1 x1 x5 x6 x7 x9 (wz (code_op here)) x23 x27 x29 m).
Proof.
  intros X s c r sv f here x1 x5 x6 x7 x9 x23 x27 x29 m XO HRS HT FI HM. ffx_pose HRS HT. destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes). brk_open XO HT HM c f.
  pose proof (code_op_range here) as ROP.
  pose proof (munch_refl [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  unfold PC_FF_BRK1. do 2 zs. br_cases K.
  - replace (Z.land (code_op here) 32 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    do 3 zs. brk_close FR GA GT ZS Gc Gwin IN OUT ARRS LAY MUf WMf.
  - replace (Z.land (code_op here) 32 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    do 8 zs. brk_close FR GA GT ZS Gc Gwin IN OUT ARRS LAY MUf WMf.
Qed.

Lemma ff_brk2 : forall (X : ictx) s c r sv f (x1 x5 x6 x7 x9 x13 x23 x27 x29 : word) m,
  ix_ok X -> ff_restored s c r -> ff_typed X s c r -> FINV X s c f -> FFM X s c r sv f m ->
  evt usegs (ff_brk_post X s c r sv f (Some (BAD, Some MSG_ff_invalid_distance_code)) m)
    (FFL X s c r f PC_FF_BRK2 x1 x5 x6 x7 x9 x13 x23 x27 x29 m).
Proof.
  intros X s c r sv f x1 x5 x6 x7 x9 x13 x23 x27 x29 m XO HRS HT FI HM. ffx_pose HRS HT. destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes). brk_open XO HT HM c f.
  pose proof (munch_refl [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  unfold PC_FF_BRK2. do 7 zs. brk_close FR GA GT ZS Gc Gwin IN OUT ARRS LAY MUf WMf.
Qed.

Lemma ff_brk3 : forall (X : ictx) s c r sv f (x1 x5 x6 x7 x9 x13 x23 x27 x29 : word) m,
  ix_ok X -> ff_restored s c r -> ff_typed X s c r -> FINV X s c f -> FFM X s c r sv f m ->
  evt usegs (ff_brk_post X s c r sv f (Some (BAD, Some MSG_ff_invalid_distance_too_far_back)) m)
    (FFL X s c r f PC_FF_BRK3 x1 x5 x6 x7 x9 x13 x23 x27 x29 m).
Proof.
  intros X s c r sv f x1 x5 x6 x7 x9 x13 x23 x27 x29 m XO HRS HT FI HM. ffx_pose HRS HT. destruct FI as (Fb & Fh & Fin & Fout & Fob & Fbytes). brk_open XO HT HM c f.
  pose proof (munch_refl [(il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  unfold PC_FF_BRK3. do 8 zs. brk_close FR GA GT ZS Gc Gwin IN OUT ARRS LAY MUf WMf.
Qed.
