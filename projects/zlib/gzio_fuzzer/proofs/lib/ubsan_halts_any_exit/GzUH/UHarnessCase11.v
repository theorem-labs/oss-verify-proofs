(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Lib/FP.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 1063 of its 1114 lines of code are new or changed and 340 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFP.Spec Require Import FpWiden.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import F32Widen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUH Require Import UHarnessDefs UHarnessKit UHarnessCaseFr UHarnessPct.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

(** The harness's four gzprintf formats in the UBSan build's rodata. *)
Lemma fmt_d_at : fmt_at usegs 67568 FMT_D.
Proof.
  split; [unfold gz_bytes, FMT_D; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_D; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_D, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

(** "%f" is the one format whose [fmt_at] is not proved here: the U stage's Spec/PrintfModel (the base's) has no
    double conversion, so printf's first pass rejects it; the FP-capable model (GzFP/Spec/PrintfModel, U6's
    printf chain at U) accepts it.  Its bytes and bounds hold ([fmt_f_bytes]); the section takes [FMTF]. *)

(** "%c" likewise: the U stage's printf model has no char conversion (the ASan side's projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzFPA model has it); the section takes [FMTC]. *)

Lemma fmt_s_at : fmt_at usegs 67580 FMT_S.
Proof.
  split; [unfold gz_bytes, FMT_S; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_S; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_S, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

(** Powers of 2 with literal exponents, as literals (for lia). *)
Ltac pow_lits :=
  repeat match goal with |- context [2 ^ ?k] => is_Zlit k; let v := eval vm_compute in (2 ^ k) in change (2 ^ k) with v end.

(** The four-byte loads (shifted and or-ed): their low 32 bits are the little-endian int (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCase11's
    text). *)
Lemma land_mul_pow2_small : forall x b k, 0 <= k -> 0 <= b < 2 ^ k -> Z.land (x * 2 ^ k) b = 0.
Proof.
  intros x b k Hk Hb. rewrite <- Z.shiftl_mul_pow2 by lia.
  apply Z.bits_inj_0. intros n. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases n 0) as [Hn|Hn]; [rewrite Z.testbit_neg_r by lia; reflexivity|].
  destruct (Z.lt_ge_cases n k) as [H|H].
  - rewrite Z.shiftl_spec_low by lia. reflexivity.
  - destruct (Z.eq_dec b 0) as [->|Hb0]; [rewrite Z.testbit_0_l; apply andb_false_r|].
    assert (L : Z.log2 b < k) by (apply (proj1 (Z.log2_lt_pow2 b k ltac:(lia))); lia).
    rewrite (Z.bits_above_log2 b n) by lia. apply andb_false_r.
Qed.

Lemma lor_mul_add : forall x b k, 0 <= k -> 0 <= b < 2 ^ k -> Z.lor (x * 2 ^ k) b = x * 2 ^ k + b.
Proof.
  intros x b k Hk Hb. pose proof (land_mul_pow2_small x b k Hk Hb) as L.
  rewrite (Z.add_nocarry_lxor _ _ L). symmetry. apply Z.lxor_lor. exact L.
Qed.

Lemma mod32_wz : forall z, bv_unsigned (Z_to_bv 64 z) mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 64) with 64.
  rewrite (Z.mod_eq z (2 ^ 64)) by lia. replace (2 ^ 64) with (2 ^ 32 * 2 ^ 32) by reflexivity.
  replace (z - 2 ^ 32 * 2 ^ 32 * (z / (2 ^ 32 * 2 ^ 32))) with (z + (- (2 ^ 32 * (z / (2 ^ 32 * 2 ^ 32)))) * 2 ^ 32)
    by ring.
  apply Z.mod_add. lia.
Qed.

Lemma mod32_lor : forall a b, Z.lor a b mod 2 ^ 32 = Z.lor (a mod 2 ^ 32) (b mod 2 ^ 32).
Proof. intros a b. rewrite <- !Z.land_ones by lia. apply Z.land_lor_distr_l. Qed.

Lemma mod32_swrap : forall z, bv_swrap 32 z mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with 2147483648.
  change (bv_modulus 32) with 4294967296. change (2 ^ 32) with 4294967296.
  rewrite Zminus_mod. rewrite Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma s32_mod : forall v, 0 <= v < 2 ^ 32 -> in_int (s32 v) /\ s32 v mod 2 ^ 32 = v.
Proof.
  intros v Hv. unfold in_int, s32. destruct (Z.ltb_spec v 2147483648).
  - split; [lia|]. apply Z.mod_small. lia.
  - split; [lia|]. replace (v - 4294967296) with (v + (-1) * 2 ^ 32) by (pow_lits; lia).
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

(** A word's low 32 bits, through any chain of [Z_to_bv 64], 32-bit sign wraps and ors (11/0's slliw / or and
    11/1's slli / or loads). *)
Ltac mod32_simpl :=
  repeat first [rewrite mod32_wz | rewrite mod32_lor | rewrite mod32_swrap].

Lemma le32_mod_parts : forall x0 x1 x2 x3, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  Z.lor (Z.lor (Z.shiftl x3 24 mod 2 ^ 32) (Z.shiftl x2 16 mod 2 ^ 32)) (Z.lor (Z.shiftl x1 8 mod 2 ^ 32) (x0 mod 2 ^ 32))
  = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3.
Proof.
  intros x0 x1 x2 x3 H0 H1 H2 H3.
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (x3 * 2 ^ 24)), (Z.mod_small (x2 * 2 ^ 16)), (Z.mod_small (x1 * 2 ^ 8)), (Z.mod_small x0)
    by (pow_lits; lia).
  rewrite (lor_mul_add x1 x0 8) by (pow_lits; lia).
  rewrite (lor_mul_add x3 (x2 * 2 ^ 16) 24) by (pow_lits; lia).
  replace (x3 * 2 ^ 24 + x2 * 2 ^ 16) with ((x3 * 2 ^ 8 + x2) * 2 ^ 16) by (pow_lits; lia).
  rewrite (lor_mul_add (x3 * 2 ^ 8 + x2) (x1 * 2 ^ 8 + x0) 16) by (pow_lits; lia).
  pow_lits. lia.
Qed.

(** 11/4's zero extension of s10 into s6 (sll 32; srl 32). *)
Lemma zext32_word : forall x, 0 <= x < 2 ^ 32 ->
  bv_unsigned (Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl x 32))) 32)) = x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (unsigned_lit (x * 2 ^ 32)) by (pow_lits; lia).
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by (pow_lits; lia).
  apply unsigned_lit. pow_lits. lia.
Qed.

Lemma zext32_inner : forall x, 0 <= x < 2 ^ 32 -> Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl x 32))) 32 = x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (unsigned_lit (x * 2 ^ 32)) by (pow_lits; lia).
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_mul. pow_lits. lia.
Qed.

(** The bytes after a cell string's NUL, to the cell's end, reach the aligned word holding the NUL. *)
Lemma cell_str_slack : forall m A (cb : list byte) (str suf : list Z) (k : nat),
  bytes_at usegs m A cb -> length cb = 16%nat -> A mod 16 = 0 -> firstn k cb = gz_bytes (str ++ 0 :: suf) ->
  exists sl, bytes_at usegs m (A + zlen str + 1) sl /\ (- (A + zlen str + 1)) mod 8 <= Z.of_nat (length sl).
Proof.
  intros m A cb str suf k H L AL E.
  assert (LS : (S (length str) <= 16)%nat).
  { pose proof (f_equal (@length byte) E) as LE. unfold gz_bytes in LE.
    rewrite length_map, length_app, length_firstn in LE. cbn [length] in LE. lia. }
  rewrite <- (firstn_skipn (S (length str)) cb) in H. apply bytes_at_app in H as [_ H].
  rewrite length_firstn in H.
  exists (skipn (S (length str)) cb). split.
  - replace (A + zlen str + 1) with (A + Z.of_nat (Nat.min (S (length str)) (length cb))) by (unfold zlen; lia).
    exact H.
  - rewrite length_skipn. unfold zlen. Z.div_mod_to_equations. lia.
Qed.

(** The harness's five gzprintf calls are vsnprintf's five shapes (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCase11's text). *)
Lemma vsh_d : forall v, vsn_shape FMT_D [GaInt v].
Proof. intros v. left. split; [left; reflexivity | exists v; reflexivity]. Qed.
Lemma vsh_c : forall v, vsn_shape FMT_C [GaInt v].
Proof. intros v. left. split; [right; reflexivity | exists v; reflexivity]. Qed.
Lemma vsh_s : forall s, vsn_shape FMT_S [GaStr s].
Proof. intros s. right; right; left. split; [reflexivity | exists s; reflexivity]. Qed.
Lemma vsh_f : forall b, 0 <= b < 2 ^ 32 -> vsn_shape FMT_F [GaDouble (f32_to_f64 b)].
Proof.
  intros b Hb. right; left. split; [reflexivity|]. exists RNE, b. rewrite (convert_f32_to_f64 RNE b Hb). reflexivity.
Qed.
Lemma vsh_text : forall fmt, Forall (fun c => 0 < c < 256 /\ c <> 37) fmt -> vsn_shape fmt [].
Proof.
  intros fmt H. right; right; right. split; [| reflexivity]. eapply Forall_impl; [| exact H]. intros c [_ Hc]. exact Hc.
Qed.

(** fcvt.d.s's operand from a NaN-boxed single (GzFP/Lib/FP's [unbox_nan_box]). *)
Lemma unbox_nan_box : forall v : bv 32, unbox_s (nan_box v) = v.
Proof.
  intros v. unfold unbox_s, nan_box, low32.
  pose proof (bv_unsigned_in_range 32 v) as Hv. unfold bv_modulus in Hv.
  assert (E : bv_unsigned (bv_concat 64 (Z_to_bv 32 (-1)) v) = (Z.lor (Z.shiftl (2^32 - 1) 32) (bv_unsigned v))%Z).
  { rewrite bv_concat_unsigned by reflexivity. reflexivity. }
  assert (Hhi : bv_unsigned (bv_extract 32 32 (bv_concat 64 (Z_to_bv 32 (-1)) v)) = Z.ones 32).
  { rewrite bv_extract_unsigned, E. apply Z.bits_inj'. intros i Hi.
    change (bv_wrap 32 ?x) with (x mod 2^32)%Z. change (Z.of_N 32) with 32%Z.
    destruct (Z.lt_ge_cases i 32).
    - rewrite testbit_mod_pow2_low, Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec, Z.ones_spec_low by lia.
      replace (i + 32 - 32)%Z with i by lia. change (2^32 - 1)%Z with (Z.ones 32). rewrite Z.ones_spec_low by lia.
      reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite <- Z.land_ones, Z.land_spec, Z.ones_spec_high by lia.
      apply andb_false_r. }
  rewrite Hhi, Z.eqb_refl.
  apply bv_eq. rewrite bv_extract_unsigned, E, Z.shiftr_0_r. change (bv_wrap 32 ?x) with (x mod 2^32)%Z.
  apply Z.bits_inj'. intros i Hi. destruct (Z.lt_ge_cases i 32).
  - rewrite testbit_mod_pow2_low, Z.lor_spec, Z.shiftl_spec_low by lia. reflexivity.
  - rewrite <- Z.land_ones, Z.land_spec, Z.ones_spec_high, andb_false_r by lia.
    symmetry. destruct (Z.eq_dec (bv_unsigned v) 0) as [->|]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 32%Z; [apply Z.log2_lt_pow2; lia|lia].
Qed.

Set Default Proof Using "All".

Section Case11.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @UHarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @UHarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @UHarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @UHarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @UHarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_spill := @UHarnessCaseFr.hw_spill St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE L_cframe L_fdrop.

Variable wr_ok : St -> Z -> Prop.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf11 : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

Hypothesis GZPRINTF :
  gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.

(** The input lies below 2^47: UBSan's pointer checks on it ([p + 1 = 0]) never fire. *)
Lemma hw_dp_bound : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> 0 < dp /\ dp + zlen rest <= 2 ^ 47.
Proof.
  intros until rest. intros (_ & _ & ENV & _ & _ & _ & _ & _ & _ & _ & DPOS & DLO & _ & LO & _ & SPB).
  pose proof LAWS as (_ & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  lia.
Qed.

(** Case 11's call from 0x17350, for a static format in a1 and one argument word in a2: a0 <- file;
    gzprintf(file, fmt, w), its result dropped; its return is the join. *)
Lemma c11_call : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z)
    (fmt : list Z) (Fm : Z) (args : list gz_arg) (out : list Z) (w : word)
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc -> croom k r ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> fmt_at usegs Fm fmt ->
  vargs_ok usegs m (bv_unsigned sp0 + -192) [w; a3; a4; a5; a6; a7] args ->
  implM usegs (gbind gops (gzprintf gops gfuel r fmt args) (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz Fm) w a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17460) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM HGVS VSH HOUT HFMT HVA.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & AL0 & SPB).
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzprintf HW) as (ENV & GZF & STKB & AL).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzprintf) as STK0.
  assert (SP192 : bv_unsigned (wz (bv_unsigned sp0 + -192)) = bv_unsigned sp0 + -192) by (apply unsigned_lit; lia).
  assert (ROOMS : gz_room r SN_TEXT_MAX).
  { eapply gz_room_mono; [| exact (proj1 ROOM)].
    assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
    assert (2 ^ 32 = 4294967296) by reflexivity. unfold SN_TEXT_MAX. lia. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZPRINTF r file Fm fmt args out HGVS VSH HOUT ROOMS (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [left; exact HFMT |];
                 split; [reflexivity |];
                 split; [rewrite SP192; exact HVA | exact (env_wr_okf11 _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 95336)) with (wz 95336) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  apply evt_done.
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                           ltac:(unfold SN_TEXT_MAX; split; lia) ROOM)].
Qed.

(** The five texts the harness's gzprintf calls make exist and are at most 80 bytes (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCase11's text). *)
Definition pf_some : Prop :=
  (forall v, in_int v -> exists out, gvsnprintf gops FMT_D [GaInt v] = Some out /\ zlen out <= SN_TEXT_MAX)
  /\ (forall b, 0 <= b < 2 ^ 32 ->
        exists out, gvsnprintf gops FMT_F [GaDouble (f32_to_f64 b)] = Some out /\ zlen out <= SN_TEXT_MAX)
  /\ (forall c, 0 <= c < 256 -> exists out, gvsnprintf gops FMT_C [GaInt c] = Some out /\ zlen out <= SN_TEXT_MAX)
  /\ (forall s, zlen s <= 16 -> Forall (fun c => 0 < c < 256) s ->
        exists out, gvsnprintf gops FMT_S [GaStr s] = Some out /\ zlen out <= SN_TEXT_MAX)
  /\ (forall s, zlen s <= 16 -> Forall (fun c => 0 <= c < 256) s ->
        exists out, gvsnprintf gops (upto_nul (no_percent s)) [] = Some out /\ zlen out <= SN_TEXT_MAX).

Hypothesis PFS : pf_some.

(** "%f"'s and "%c"'s static formats (see [fmt_f_bytes], [fmt_c_bytes]): printf's first pass accepts them under
    U6's model. *)
Hypothesis FMTF : fmt_at usegs 67572 FMT_F.
Hypothesis FMTC : fmt_at usegs 67576 FMT_C.

(** 11/2 from 0x17214: gzprintf(file, "%c", the next byte, or 1 with no input left). *)
Lemma c11_2 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b b1 (d1 : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: b1 :: d1) -> frm0 fc -> croom k r ->
  implM usegs (gbind gops (gzprintf gops gfuel r FMT_C [GaInt (if 1 <=? zlen d1 then nth 0 d1 0 else 1)])
                 (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; b1]) d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 2)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d1)) s10v s11v t3 t4 t5 t6)
        F (wz 0x17308) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof PFS as (_ & _ & PFC & _).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d1 as [|c1 d2].
  - change (zlen (@nil Z)) with 0.
    run_until 0x17460. apply evt_done.
    destruct (PFC 1 ltac:(lia)) as (out & HO & HL).
    pose proof (vsh_c 1) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] FMT_C 67576 [GaInt 1] out);
      try eassumption.
    cbn [vargs_ok varg_ok]. split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
  - pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as CR. cbv beta in CR.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: c1 :: d2)) 2 (Z_to_bv 8 c1) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD2.
    assert (ZL : zlen (c1 :: d2) = zlen d2 + 1) by apply zlen_cons1.
    assert (ZL2 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZLA : zlen (b :: b1 :: c1 :: d2) = zlen d2 + 3) by (rewrite !zlen_cons1; lia).
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x17460. apply evt_done.
    rewrite (zxb_wz c1) by lia.
    replace (1 <=? zlen (c1 :: d2)) with true by (symmetry; apply Z.leb_le; lia). cbn [nth].
    destruct (PFC c1 CR) as (out & HO & HL).
    pose proof (vsh_c c1) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] (c1 :: d2) FMT_C 67576 [GaInt c1] out);
      try eassumption.
    cbn [vargs_ok varg_ok]. split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
Qed.

(** 11/0 from 0x171e0: gzprintf(file, "%d", the next four bytes as a little-endian int, or 1 with fewer left). *)
Lemma c11_0 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b b1 (d1 : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: b1 :: d1) -> frm0 fc -> croom k r ->
  implM usegs (gbind gops (gzprintf gops gfuel r FMT_D [GaInt (if 4 <=? zlen d1 then s32 (le32 d1) else 1)])
                 (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; b1]) d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 2)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d1)) s10v s11v t3 t4 t5 t6)
        F (wz 0x172d4) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof PFS as (PFD & _).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZLA : zlen (b :: b1 :: d1) = zlen d1 + 2) by (rewrite !zlen_cons1; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  step. step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* fewer than four bytes left: 1 *)
    replace (4 <=? zlen d1) with false by (symmetry; apply Z.leb_gt; lia).
    run_until 0x17460. apply evt_done.
    destruct (PFD 1 ltac:(unfold in_int; lia)) as (out & HO & HL).
    pose proof (vsh_d 1) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 FMT_D 67568 [GaInt 1] out);
      try eassumption.
    + exact fmt_d_at.
    + cbn [vargs_ok varg_ok]. split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
  - destruct d1 as [|x0 [|x1 [|x2 [|x3 d5]]]]; try (exfalso; unfold zlen in K; cbn [length] in K; lia).
    pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as XR.
    pose proof (Forall_inv XR) as X0. pose proof (Forall_inv (Forall_inv_tail XR)) as X1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail XR))) as X2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail XR)))) as X3.
    cbv beta in X0, X1, X2, X3.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 2 (Z_to_bv 8 x0) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD2.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 3 (Z_to_bv 8 x1) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD3.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 4 (Z_to_bv 8 x2) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD4.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 5 (Z_to_bv 8 x3) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD5.
    run_until 0x17460. apply evt_done.
    rewrite (zxb_wz x0), (zxb_wz x1), (zxb_wz x2), (zxb_wz x3) by lia.
    rewrite ?(unsigned_lit x0), ?(unsigned_lit x1), ?(unsigned_lit x2), ?(unsigned_lit x3) by lia.
    replace (4 <=? zlen (x0 :: x1 :: x2 :: x3 :: d5)) with true by (symmetry; apply Z.leb_le; lia).
    assert (LE : le32 (x0 :: x1 :: x2 :: x3 :: d5) = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) by reflexivity.
    rewrite LE.
    destruct (s32_mod (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) ltac:(pow_lits; lia)) as [II IM].
    destruct (PFD _ II) as (out & HO & HL).
    pose proof (vsh_d (s32 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] (x0 :: x1 :: x2 :: x3 :: d5) FMT_D 67568
              [GaInt (s32 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))] out); try eassumption.
    + exact fmt_d_at.
    + cbn [vargs_ok varg_ok]. split; [split; [exact II | rewrite IM] | exact I].
      mod32_simpl. apply le32_mod_parts; lia.
Qed.

(** 11/1 from 0x16c60, fa5 already 1.0 (the default): gzprintf(file, "%f", the next four bytes as a float widened
    to double, or 1.0 with fewer left).  The load goes through the frame's local word at sp0 - 152. *)
Lemma c11_1 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b b1 (d1 : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: b1 :: d1) -> frm0 fc -> croom k r ->
  implM usegs (gbind gops (gzprintf gops gfuel r FMT_F
                             [GaDouble (f32_to_f64 (if 4 <=? zlen d1 then le32 d1 else F32_ONE))])
                 (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; b1]) d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 2)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d1)) s10v s11v t3 t4 t5 t6)
        (bvmap_set 15 (wz 4607182418800017408) F) (wz 0x16d70) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK HW FRM ROOM.
  pose proof PFS as (_ & PFF & _).
  pose proof HW as (_ & _ & ENV & _ & _ & _ & CELLS & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZLA : zlen (b :: b1 :: d1) = zlen d1 + 2) by (rewrite !zlen_cons1; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  step. step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* fewer than four bytes left: 1.0 *)
    replace (4 <=? zlen d1) with false by (symmetry; apply Z.leb_gt; lia).
    run_until 0x17460. apply evt_done.
    destruct (PFF F32_ONE ltac:(unfold F32_ONE; lia)) as (out & HO & HL).
    pose proof (vsh_f F32_ONE ltac:(unfold F32_ONE; lia)) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 FMT_F 67572
              [GaDouble (f32_to_f64 F32_ONE)] out); try eassumption.
    cbn [vargs_ok varg_ok]. split; [vm_compute; reflexivity | exact I].
  - destruct d1 as [|x0 [|x1 [|x2 [|x3 d5]]]]; try (exfalso; unfold zlen in K; cbn [length] in K; lia).
    pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as XR.
    pose proof (Forall_inv XR) as X0. pose proof (Forall_inv (Forall_inv_tail XR)) as X1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail XR))) as X2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail XR)))) as X3.
    cbv beta in X0, X1, X2, X3.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 2 (Z_to_bv 8 x0) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD2.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 3 (Z_to_bv 8 x1) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD3.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 4 (Z_to_bv 8 x2) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD4.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 5 (Z_to_bv 8 x3) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD5.
    destruct CELLS as ((z0 & j1 & FR0) & _).
    pose proof LAWS as (L_mi & _). pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
    pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
    pose proof (munch_refl [(bv_unsigned sp0 + -152, bv_unsigned sp0 + -120)] m) as MUS.
    pose proof (wmono_refl usegs m) as WMS.
    lazymatch type of FR0 with rw_cells _ _ _ [?c0; ?c1; ?c2; CB 32 _] =>
      pose proof (rw_cells_split_CB usegs m (bv_unsigned sp0 + -176) [c0; c1; c2] 32 j1 [] [4%nat; 28%nat] FR0
                    ltac:(cbn [sum_nat]; lia)) as FRS
    end.
    clear FR0. cbn [app mk_CB_cells] in FRS.
    run_until 0x17460. apply evt_done.
    (* the world over the frame word's new bytes *)
    lazymatch type of FRS with rw_cells _ ?m1 _ [?c0; ?c1; ?c2; ?c3; ?c4] =>
      pose proof (rw_cells_merge usegs m1 _ [c0; c1; c2] [c3; c4] [] FRS) as FR16
    end.
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in FR16.
    lazymatch type of FR16 with rw_cells _ ?m1 _ _ =>
      assert (HW0 : hworld c s0st m00 lo sp0 tp rsav s m1 r file dp (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5))
        by (eapply hw_spill; [exact ZRDK | exact ZRIK | exact HW | exact MUS | exact WMS | exact MI | exact FR16
                             | reflexivity | reflexivity])
    end.
    replace (4 <=? zlen (x0 :: x1 :: x2 :: x3 :: d5)) with true by (symmetry; apply Z.leb_le; lia).
    assert (LE : le32 (x0 :: x1 :: x2 :: x3 :: d5) = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) by reflexivity.
    rewrite LE.
    assert (FB : 0 <= x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 < 2 ^ 32) by (pow_lits; lia).
    destruct (PFF _ FB) as (out & HO & HL).
    pose proof (vsh_f _ FB) as VSH.
    eapply (c11_call k c s0st m00 s _ lo sp0 gp tp rsav r file dp [b; b1] (x0 :: x1 :: x2 :: x3 :: d5) FMT_F 67572
              [GaDouble (f32_to_f64 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))] out); try eassumption.
    cbn [vargs_ok varg_ok]. split; [| exact I].
    rewrite (zxb_wz x0), (zxb_wz x1), (zxb_wz x2), (zxb_wz x3) by lia.
    rewrite ?(unsigned_lit x0), ?(unsigned_lit x1), ?(unsigned_lit x2), ?(unsigned_lit x3) by lia.
    unfold fcvt_d_s. rewrite unbox_nan_box.
    rewrite bv_extract_unsigned, Z.shiftr_0_r, le_bytes_to_word_le4.
    unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32. rewrite Z.mod_mod by lia.
    mod32_simpl. rewrite le32_mod_parts by lia.
    destruct (widen_range RNE (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3)) as [WR _].
    rewrite unsigned_lit by exact WR.
    apply convert_f32_to_f64. exact FB.
Qed.

(** musl's memset at U. *)
Hypothesis MEMSET : memset_z_stmt.

(** 11/3 from 0x172b8 (sz in s4): case 1's cell walk (the cell of [sz] bytes, 16 on the stack, zeroed by harness
    patch 03, the copy of the input at [S], the overflow check, the NUL), then gzprintf(file, "%s", cell), the
    cell's end; the result is dropped. *)
Lemma c11_3 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s3v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM usegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzprintf gops gfuel r FMT_S [GaStr (upto_nul s)])
                   (fun x => let (f, _) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             s3v (wz sz) s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d1)) s10v s11v t3 t4 t5 t6)
        F (wz 0x173c8) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK HW FRM ROOM HK SZ A16 HS HD.
  pose proof PFS as (_ & _ & _ & PFSS & _).
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzprintf) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -192)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d1) = zlen pre + zlen d1) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD1 : Z.of_nat (length (gz_bytes d1)) = zlen d1) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d1 <= lo) by lia.
  clear DATA.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 6 step.
  rewrite (unsigned_lit (sz + 15)) by lia. rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  rewrite (unsigned_lit 16) by lia.
  replace (bv_unsigned sp0 + -192 - 4096) with (bv_unsigned sp0 + -4288) by lia.
  replace (bv_unsigned sp0 + -192 - 16) with (bv_unsigned sp0 + -208) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB usegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4288 + 4080) with (bv_unsigned sp0 + -208) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (MEMSET (bv_unsigned sp0 + -208) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB usegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -208) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge usegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro usegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells usegs mm A _ _
                       (rw_cells_merge usegs mm A [] [c1; c2] [] (rw_cells_app_intro usegs mm A [c1] [c2] CPY REST)))
           as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  (* the UBSan check on the cell, the format's address, the NUL, the format's check *)
  all: step. all: step. all: if_cases K4; zify_cond K4.
  all: [> exfalso; rewrite ?zb_lxor_ones in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia | idtac
       | exfalso; rewrite ?zb_lxor_ones in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia | idtac ].
  all: do 3 step.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok usegs mm A bs (sz + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write usegs mm A bs (sz + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: step. all: br_lit.
  all: do 3 step.
  all: apply evt_done.
  (* the model learns the cell, then gzprintf(file, "%s", cell) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (sz + -1)) with (Z.to_nat (sz - 1)) in U' by lia;
         destruct (cell_vla_bytes d1 sz nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat sz) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (sz - 1) - nn) jr)) in *
       end.
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -208));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst szn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek sz d1) J) in *.
  all: assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
         by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  all: destruct BV as [suf BV].
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
         assert (CSTR : bytes_at usegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: assert (LUB : 0 <= zlen (upto_nul bs) <= 16) by (unfold zlen; pose proof (upto_nul_length bs); lia).
  all: pose proof (cell_str_slack _ _ _ (upto_nul bs) suf (Z.to_nat sz) UB
                     ltac:(rewrite upd_length, length_app, LSRC, LREST; lia) ltac:(Z.div_mod_to_equations; lia)
                     (eq_trans VB1 (f_equal gz_bytes BV))) as SLK.
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r SN_TEXT_MAX).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; unfold SN_TEXT_MAX; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; unfold SN_TEXT_MAX; lia | idtac ].
  all: assert (USR : Forall (fun c => 0 < c < 256) (upto_nul bs)) by (apply upto_nul_range; exact BSR).
  all: destruct (PFSS (upto_nul bs) ltac:(lia) USR) as (out & HO & HL).
  all: destruct SLK as (sl & SLB & SLL).
  all: lazymatch type of CSTR with bytes_at _ ?mm _ _ =>
         assert (CSL : bytes_at usegs mm (bv_unsigned sp0 + -208) (gz_bytes (upto_nul bs ++ [0]) ++ sl))
       end.
  all: [> apply bytes_at_app; split; [exact CSTR | replace (bv_unsigned sp0 + -208 + Z.of_nat (length (gz_bytes (upto_nul bs ++ [0]))))
                    with (bv_unsigned sp0 + -208 + zlen (upto_nul bs) + 1)
                    by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia); exact SLB] | idtac
       | apply bytes_at_app; split; [exact CSTR | replace (bv_unsigned sp0 + -208 + Z.of_nat (length (gz_bytes (upto_nul bs ++ [0]))))
                    with (bv_unsigned sp0 + -208 + zlen (upto_nul bs) + 1)
                    by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia); exact SLB] | idtac ].
  all: eapply igb; [eapply (GZPRINTF r file 67580 FMT_S [GaStr (upto_nul bs)] out HO (vsh_s _) HL ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [split; [exact GZF1 | reflexivity] |];
                  split; [left; exact fmt_s_at |];
                  split; [reflexivity |];
                  split; [| exact (env_wr_okf11 _ _ _ _ _ _ _ _ ENV)];
                  cbn [vargs_ok varg_ok]; split; [| exact I];
                  exists sl; rewrite !unsigned_lit by lia;
                  split; [exact CSL |]; split; [exact USR |]; split; [unfold zlen in SLL |- *; lia | lia]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzprintf's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(unfold SN_TEXT_MAX; split; lia) ROOM) as HR'.
  all: pose proof (rw_cells_of_u8arr usegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU)
                       WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -208 + 16) with (bv_unsigned sp0 + -192) in K1 by lia; exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -208 + 16) with (bv_unsigned sp0 + -192) in K1 by lia; exact K1 | idtac ].
  (* the cell's end, the stack pointer back, the join *)
  all: replace (ret_pc (wz 95300)) with (wz 95300) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: do 2 step. all: apply evt_done.
  all: eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                        | exact HR'].
Qed.

(** 11/4 from 0x17234 (sz in s4): the cell of [sz] bytes (16 on the stack), zeroed (harness patch 03), the copy of
    the input at [S]; every '%' among its first [sz - 1] bytes made '!' (the loop at 0x1724c); gzprintf(file,
    cell), the cell's end; the result is dropped. *)
Lemma c11_4 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s3v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM usegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzprintf gops gfuel r (upto_nul (no_percent s)) [])
                   (fun x => let (f, _) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             s3v (wz sz) s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d1)) s10v s11v t3 t4 t5 t6)
        F (wz 0x17328) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK HW FRM ROOM HK SZ A16 HS HD.
  pose proof PFS as (_ & _ & _ & _ & PFP).
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzprintf) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -192)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d1) = zlen pre + zlen d1) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD1 : Z.of_nat (length (gz_bytes d1)) = zlen d1) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d1 <= lo) by lia.
  clear DATA.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 6 step.
  rewrite (unsigned_lit (sz + 15)) by lia. rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  rewrite (unsigned_lit 16) by lia.
  replace (bv_unsigned sp0 + -192 - 4096) with (bv_unsigned sp0 + -4288) by lia.
  replace (bv_unsigned sp0 + -192 - 16) with (bv_unsigned sp0 + -208) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB usegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4288 + 4080) with (bv_unsigned sp0 + -208) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (MEMSET (bv_unsigned sp0 + -208) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB usegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  (* s10 = sz - 1 and its zero extension in s6: the copy length is min(dataLen, sz - 1) *)
  do 5 step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -208) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  all: try (rewrite (unsigned_lit (sz + -1)) by lia; rewrite zext32_word by lia; rewrite NN; subst nz;
            rewrite ?Z.mod_small in K3 by lia; rewrite ?unsigned_lit in K3 by lia;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge usegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro usegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells usegs mm A _ _
                       (rw_cells_merge usegs mm A [] [c1; c2] [] (rw_cells_app_intro usegs mm A [c1] [c2] CPY REST)))
           as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  (* the cell as Z values: the copy, the memset's zeros, the slack *)
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: lazymatch type of U with u8arr _ ?mm ?A (gz_bytes (firstn _ _) ++ (?zs ++ ?jr)) =>
         assert (UC : u8arr usegs mm A (gz_bytes (firstn nn d1 ++ map bv_unsigned (zs ++ jr))))
           by (rewrite gz_bytes_app, gz_bytes_unsigned; exact U);
         assert (BS0 : firstn szn (firstn nn d1 ++ map bv_unsigned (zs ++ jr)) = vla_bytes (vla_peek sz d1) [])
           by (apply cell_zero_vla; [lia | subst szn; lia | rewrite NN; reflexivity]);
         assert (LCZ : length (firstn nn d1 ++ map bv_unsigned (zs ++ jr)) = 16%nat)
           by (rewrite length_app, length_map, LREST; unfold gz_bytes in LSRC; rewrite length_map in LSRC;
               rewrite LSRC; lia);
         assert (CZR : Forall (fun x => 0 <= x < 256) (firstn nn d1 ++ map bv_unsigned (zs ++ jr)))
           by (apply Forall_app; split; [exact D1R | apply unsigned_bytes_range]);
         set (cz := firstn nn d1 ++ map bv_unsigned (zs ++ jr)) in *
       end.
  all: clear U.
  all: assert (BSR : Forall (fun x => 0 <= x < 256) (vla_bytes (vla_peek sz d1) []))
         by (rewrite <- BS0; apply Forall_firstn_l; exact CZR).
  all: lazymatch type of UC with u8arr _ ?mm ?A _ =>
         assert (UB0 : bytes_at usegs mm A (gz_bytes (vla_bytes (vla_peek sz d1) [])))
           by (rewrite <- BS0; unfold gz_bytes; rewrite <- firstn_map; apply bytes_at_firstn_b; exact (proj1 UC))
       end.
  (* the model learns the cell before the loop changes it *)
  all: apply evt_done.
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -208) (vla_bytes (vla_peek sz d1) []));
         [ exact UB0 | split; [cbv beta iota; reflexivity | exact BSR] | ].
  all: cbv beta.
  all: eapply implM_evt; [| intros ms' HP; exact HP].
  all: set (bs := vla_bytes (vla_peek sz d1) []) in *.
  (* the '%' loop over the first sz - 1 bytes (none for sz = 1) *)
  all: rewrite <- (pct_upto_0 cz) in UC.
  all: step. all: if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  all: [> (assert (SZ1 : szn = 1%nat) by (subst szn; lia);
            replace (pct_upto 0 cz) with (pct_upto (szn - 1) cz) in UC by (rewrite SZ1; reflexivity);
            rename UC into UL; rename MI into MIL; rename MU into MUL; rename WM into WML) | (step; step; step;
            rewrite ?(unsigned_lit (bv_unsigned sp0 + -208)) by lia;
            rewrite (unsigned_lit (sz + -1)) by lia; rewrite zext32_inner by lia;
            replace (sz + -1) with (Z.of_nat (szn - 1)) by (subst szn; lia);
            eapply (pct_loop0 (szn - 2) (szn - 1) _ m _ (bv_unsigned sp0 + -208) lo (bv_unsigned sp0 + -192) cz);
            [ subst szn; lia | rewrite LCZ; subst szn; lia | exact CZR | lia | subst szn; lia | lia | lia
            | subst szn; lia
            | first [ rewrite zb_lxor_ones by lia; rewrite unsigned_lit by lia; lia
                    | rewrite unsigned_lit by (rewrite zb_lxor_ones by lia; lia); rewrite zb_lxor_ones by lia; lia
                    | let T := type of ms' in idtac ]
            | rewrite pct_upto_0 in UC; exact UC | exact MI | exact MU | exact WM | ];
            intros mL a3L a4L UL MIL MUL WML) | (assert (SZ1 : szn = 1%nat) by (subst szn; lia);
            replace (pct_upto 0 cz) with (pct_upto (szn - 1) cz) in UC by (rewrite SZ1; reflexivity);
            rename UC into UL; rename MI into MIL; rename MU into MUL; rename WM into WML) | (step; step; step;
            rewrite ?(unsigned_lit (bv_unsigned sp0 + -208)) by lia;
            rewrite (unsigned_lit (sz + -1)) by lia; rewrite zext32_inner by lia;
            replace (sz + -1) with (Z.of_nat (szn - 1)) by (subst szn; lia);
            eapply (pct_loop0 (szn - 2) (szn - 1) _ m _ (bv_unsigned sp0 + -208) lo (bv_unsigned sp0 + -192) cz);
            [ subst szn; lia | rewrite LCZ; subst szn; lia | exact CZR | lia | subst szn; lia | lia | lia
            | subst szn; lia
            | first [ rewrite zb_lxor_ones by lia; rewrite unsigned_lit by lia; lia
                    | rewrite unsigned_lit by (rewrite zb_lxor_ones by lia; lia); rewrite zb_lxor_ones by lia; lia
                    | let T := type of ms' in idtac ]
            | rewrite pct_upto_0 in UC; exact UC | exact MI | exact MU | exact WM | ];
            intros mL a3L a4L UL MIL MUL WML) ].
  (* gzprintf(file, cell): the cell, cut at the model's size, is the format with no '%' *)
  all: do 3 step. all: apply evt_done.
  all: assert (LBS : length bs = szn /\ nth (szn - 1) bs 0 = 0)
         by (subst bs szn; destruct (vla_bytes_last (vla_peek sz d1) ltac:(cbn [vla_peek v_size]; lia)) as [VL1 VL2];
             change (v_size (vla_peek sz d1)) with sz in VL1, VL2; split; assumption).
  all: assert (LAST : nth (szn - 1) cz 0 = 0)
         by (rewrite <- (nth_firstn_lt (szn - 1) szn cz) by lia; rewrite BS0; exact (proj2 LBS)).
  all: assert (FP : firstn szn (pct_upto (szn - 1) cz) = no_percent bs)
         by (rewrite firstn_pct_upto by (try rewrite LCZ; first [exact LAST | lia]); rewrite BS0; reflexivity).
  all: assert (IN0 : In 0 (no_percent bs))
         by (unfold no_percent; apply in_map_iff; exists 0; split; [reflexivity|];
             rewrite <- (proj2 LBS); apply nth_In; lia).
  all: destruct (upto_nul_prefix (no_percent bs) IN0) as [suf BV].
  all: set (fmt := upto_nul (no_percent bs)) in *.
  all: lazymatch type of UL with u8arr _ ?mm _ _ =>
         assert (FMB : bytes_at usegs mm (bv_unsigned sp0 + -208) (gz_bytes (fmt ++ [0])))
           by (pose proof (bytes_at_firstn_b _ _ _ szn (proj1 UL)) as UB; unfold gz_bytes in UB;
               rewrite firstn_map, FP, BV in UB;
               change (fmt ++ 0 :: suf) with (fmt ++ [0] ++ suf) in UB; rewrite app_assoc, map_app in UB;
               apply bytes_at_app in UB as [UB3 _]; exact UB3)
       end.
  all: assert (FMR : Forall (fun c => 0 < c < 256 /\ c <> 37) fmt)
         by (subst fmt; apply upto_nul_nopct; apply no_percent_range; exact BSR).
  all: assert (FML : zlen fmt <= 16)
         by (subst fmt; unfold zlen; pose proof (upto_nul_length (no_percent bs)) as UN;
             assert (LNP : length (no_percent bs) = szn)
               by (unfold no_percent; rewrite length_map; exact (proj1 LBS));
             rewrite LNP in UN; subst szn; lia).
  all: destruct (PFP bs ltac:(unfold zlen; rewrite (proj1 LBS); subst szn; lia) BSR) as (out & HO & HL).
  all: fold fmt in HO.
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MUL WML ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r SN_TEXT_MAX)
         by (eapply gz_room_mono; [| exact (proj1 ROOM)];
             assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
             assert (2 ^ 32 = 4294967296) by reflexivity; unfold SN_TEXT_MAX; lia).
  all: eapply igb; [eapply (GZPRINTF r file (bv_unsigned sp0 + -208) fmt [] out HO (vsh_text fmt FMR) HL ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | exact MUL]
                  | exact WML | exact MIL]].
  all: try solve [split; [split; [exact GZF1 | reflexivity] |];
                  split; [right; split; [exact FMB |];
                          split; [eapply Forall_impl; [| exact FMR]; intros ? [? ?]; lia |];
                          split; [unfold FMT_LO; lia |];
                          split; [rewrite !unsigned_lit by lia; lia |];
                          split; [lia | apply pass1_nopct; [exact FMR | lia]] |];
                  split; [reflexivity |];
                  split; [cbn [vargs_ok]; exact I | exact (env_wr_okf11 _ _ _ _ _ _ _ _ ENV)]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzprintf's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(unfold SN_TEXT_MAX; split; lia) ROOM) as HR'.
  all: pose proof (rw_cells_of_u8arr usegs _ _ _ UL) as CELL.
  all: unfold gz_bytes in CELL. all: rewrite length_map, pct_upto_length, LCZ in CELL.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MUL)
                       WML ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo)
         by (eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
             rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
             cbn [cells_size csize Nat.add] in K1; nat_lits K1;
             replace (bv_unsigned sp0 + -208 + 16) with (bv_unsigned sp0 + -192) in K1 by lia; exact K1).
  (* the cell's end, the stack pointer back, the join *)
  all: replace (ret_pc (wz 95168)) with (wz 95168) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: do 3 step. all: apply evt_done.
  all: eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                        | exact HR'].
Qed.

(** Case 11, gzprintf: the selector byte mod 5 picks "%d", "%f", "%c", "%s" or the input as the format. *)
Lemma case11 :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 11.
Proof.
  intros ZRDK ZRIK.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof PFS as (_ & PFF & _).
  pose proof HW as (_ & _ & ENV & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  pose proof LAWS as (L_mi & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  change (wz (jt 11)) with (wz 93472).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - (* no selector byte: "%f" of 1.0f *)
    cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x17460. apply evt_done.
    replace (4 <=? 0) with false by reflexivity.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    destruct (PFF F32_ONE ltac:(unfold F32_ONE; lia)) as (out & HO & HL).
    pose proof (vsh_f F32_ONE ltac:(unfold F32_ONE; lia)) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] FMT_F 67572
              [GaDouble (f32_to_f64 F32_ONE)] out); try eassumption.
    cbn [vargs_ok varg_ok]. split; [vm_compute; reflexivity | exact I].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: b1 :: d1) = zlen d1 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    assert (ZL1 : zlen (b1 :: d1) = zlen d1 + 1) by apply zlen_cons1.
    step. step. step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    do 9 step.
    rewrite (zxb_byte b1) by lia.
    match goal with |- context [Z.land ?t 255] =>
      assert (IDX : Z.land t 255 = b1 mod 5);
      [ clear - ER; revert ER; generalize b1;
        refine (byte_all_eq (fun x => _) (fun x => x mod 5) _); vm_compute; reflexivity | rewrite IDX ]
    end.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    assert (DP2 : dp + zlen (b :: b1 :: d1) - zlen d1 = dp + zlen [b; b1])
      by (rewrite ZL; change (zlen [b; b1]) with 2; lia).
    assert (Hm : b1 mod 5 = 0 \/ b1 mod 5 = 1 \/ b1 mod 5 = 2 \/ b1 mod 5 = 3 \/ b1 mod 5 = 4)
      by (pose proof (Z.mod_pos_bound b1 5 ltac:(lia)); lia).
    destruct Hm as [Hm|[Hm|[Hm|[Hm|Hm]]]]; rewrite Hm; cbn [fst snd run_op_p run_op].
    + (* 11/0, "%d" *)
      run_until 0x172d4. apply evt_done. rewrite DP2.
      eapply (c11_0 k c s0st m00 s m lo sp0 gp tp rsav r file dp b b1 d1); eassumption.
    + (* 11/1, "%f" *)
      run_until 0x16d70. apply evt_done. rewrite DP2.
      eapply (c11_1 k c s0st m00 s m lo sp0 gp tp rsav r file dp b b1 d1); eassumption.
    + (* 11/2, "%c" *)
      run_until 0x17308. apply evt_done. rewrite DP2.
      eapply (c11_2 k c s0st m00 s m lo sp0 gp tp rsav r file dp b b1 d1); eassumption.
    + (* 11/3, "%s" of a cell *)
      run_until 0x1717c.
      destruct d1 as [|b2 d2].
      * cbn [size16_or8 byte_map fst snd run_op_p run_op]. change (zlen (@nil Z)) with 0.
        run_until 0x173c8. apply evt_done.
        replace (dp + zlen [b; b1] - 0) with (dp + zlen [b; b1]) by lia.
        eapply (c11_3 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] _ 8 (dp + 2)); try assumption;
          try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
      * cbn [size16_or8 byte_map fst snd run_op_p run_op].
        pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
        pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                      eq_refl) as RD2.
        assert (ZL2 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (rewrite !zlen_cons1; lia).
        assert (ZL3 : 0 <= zlen d2) by (unfold zlen; lia).
        assert (ZL4 : zlen (b2 :: d2) = zlen d2 + 1) by apply zlen_cons1.
        step. if_cases KS; zify_cond KS; try (exfalso; rewrite ?unsigned_lit in KS by lia; lia).
        step. step. if_cases K5; zify_cond K5.
        { exfalso. rewrite ?Z.mod_small in K5 by lia. lia. }
        run_until 0x173c8. apply evt_done.
        rewrite (zxb_byte b2) by lia.
        replace (zlen (b :: b1 :: b2 :: d2) + -3) with (zlen d2) by lia.
        destruct (sz_facts b2 BR2) as (SZ & A16).
        replace (dp + zlen (b :: b1 :: b2 :: d2) - zlen d2) with (dp + zlen [b; b1; b2])
          by (rewrite ZL2; unfold zlen; cbn [length]; lia).
        eapply (c11_3 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1; b2] d2 _ (Z.land b2 15 + 1) (dp + 3));
          try assumption; try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
    + (* 11/4, the input as the format *)
      run_until 0x172b0.
      destruct d1 as [|b2 d2].
      * cbn [size16_or8 byte_map fst snd run_op_p run_op]. change (zlen (@nil Z)) with 0.
        run_until 0x17328. apply evt_done.
        replace (dp + zlen [b; b1] - 0) with (dp + zlen [b; b1]) by lia.
        eapply (c11_4 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] _ 8 (dp + 2)); try assumption;
          try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
      * cbn [size16_or8 byte_map fst snd run_op_p run_op].
        pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
        pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                      eq_refl) as RD2.
        assert (ZL2 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (rewrite !zlen_cons1; lia).
        assert (ZL3 : 0 <= zlen d2) by (unfold zlen; lia).
        assert (ZL4 : zlen (b2 :: d2) = zlen d2 + 1) by apply zlen_cons1.
        step. if_cases KS; zify_cond KS; try (exfalso; rewrite ?unsigned_lit in KS by lia; lia).
        step. step. if_cases K5; zify_cond K5.
        { exfalso. rewrite ?Z.mod_small in K5 by lia. lia. }
        run_until 0x17328. apply evt_done.
        rewrite (zxb_byte b2) by lia.
        replace (zlen (b :: b1 :: b2 :: d2) + -3) with (zlen d2) by lia.
        destruct (sz_facts b2 BR2) as (SZ & A16).
        replace (dp + zlen (b :: b1 :: b2 :: d2) - zlen d2) with (dp + zlen [b; b1; b2])
          by (rewrite ZL2; unfold zlen; cbn [length]; lia).
        eapply (c11_4 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1; b2] d2 _ (Z.land b2 15 + 1) (dp + 3));
          try assumption; try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
Qed.

End Case11.
