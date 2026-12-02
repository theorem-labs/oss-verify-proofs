(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSeal HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import HarnessKit HarnessCaseR HarnessCase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import FpWiden.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import F32Widen HarnessPct.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The harness's four gzprintf formats in rodata (unmoved by the patches), and 11/1's default double 1.0. *)
Lemma fmt_d_at : fmt_at psegs 67588 FMT_D.
Proof.
  split; [unfold gz_bytes, FMT_D; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_D; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_D, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_f_at : fmt_at psegs 67592 FMT_F.
Proof.
  split; [unfold gz_bytes, FMT_F; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_F; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_F, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_c_at : fmt_at psegs 67596 FMT_C.
Proof.
  split; [unfold gz_bytes, FMT_C; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_C; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_C, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_s_at : fmt_at psegs 67600 FMT_S.
Proof.
  split; [unfold gz_bytes, FMT_S; cbn [app map ro_bytes]; unfold ro_byte; repeat split; vm_compute; reflexivity|].
  split; [unfold FMT_S; repeat constructor; lia|].
  split; [unfold FMT_LO; lia|]. split; [unfold FMT_S, FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

(** Powers of 2 with literal exponents, as literals (for lia). *)
Ltac pow_lits :=
  repeat match goal with |- context [2 ^ ?k] => is_Zlit k; let v := eval vm_compute in (2 ^ k) in change (2 ^ k) with v end.

(** 11/0's patched load (four bytes, shifted and or-ed): its low 32 bits are the little-endian int. *)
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

Lemma le32_word_mod : forall x0 x1 x2 x3, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bv_unsigned (Z_to_bv 64
    (Z.lor (bv_unsigned (Z_to_bv 64 (Z.lor (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (Z.shiftl x3 24))))
                                           (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (Z.shiftl x2 16)))))))
           (bv_unsigned (Z_to_bv 64 (Z.lor (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (Z.shiftl x1 8)))) x0)))))
  mod 2 ^ 32 = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3.
Proof.
  intros x0 x1 x2 x3 H0 H1 H2 H3.
  repeat first [rewrite mod32_wz | rewrite mod32_lor | rewrite mod32_swrap].
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (x3 * 2 ^ 24)), (Z.mod_small (x2 * 2 ^ 16)), (Z.mod_small (x1 * 2 ^ 8)), (Z.mod_small x0)
    by (pow_lits; lia).
  rewrite (lor_mul_add x1 x0 8) by (pow_lits; lia).
  rewrite (lor_mul_add x3 (x2 * 2 ^ 16) 24) by (pow_lits; lia).
  replace (x3 * 2 ^ 24 + x2 * 2 ^ 16) with ((x3 * 2 ^ 8 + x2) * 2 ^ 16) by (pow_lits; lia).
  rewrite (lor_mul_add (x3 * 2 ^ 8 + x2) (x1 * 2 ^ 8 + x0) 16) by (pow_lits; lia).
  pow_lits. lia.
Qed.

(** 11/1's patched load: the same bytes with 64-bit shifts. *)
Lemma le32_word64_mod : forall x0 x1 x2 x3, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bv_unsigned (Z_to_bv 64
    (Z.lor (bv_unsigned (Z_to_bv 64 (Z.lor (bv_unsigned (Z_to_bv 64 (Z.shiftl x3 24)))
                                           (bv_unsigned (Z_to_bv 64 (Z.shiftl x2 16))))))
           (bv_unsigned (Z_to_bv 64 (Z.lor (bv_unsigned (Z_to_bv 64 (Z.shiftl x1 8))) x0)))))
  mod 2 ^ 32 = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3.
Proof.
  intros x0 x1 x2 x3 H0 H1 H2 H3.
  repeat first [rewrite mod32_wz | rewrite mod32_lor].
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (x3 * 2 ^ 24)), (Z.mod_small (x2 * 2 ^ 16)), (Z.mod_small (x1 * 2 ^ 8)), (Z.mod_small x0)
    by (pow_lits; lia).
  rewrite (lor_mul_add x1 x0 8) by (pow_lits; lia).
  rewrite (lor_mul_add x3 (x2 * 2 ^ 16) 24) by (pow_lits; lia).
  replace (x3 * 2 ^ 24 + x2 * 2 ^ 16) with ((x3 * 2 ^ 8 + x2) * 2 ^ 16) by (pow_lits; lia).
  rewrite (lor_mul_add (x3 * 2 ^ 8 + x2) (x1 * 2 ^ 8 + x0) 16) by (pow_lits; lia).
  pow_lits. lia.
Qed.

(** 11/4's zero extension of s9 into s6 (sll 32; srl 32). *)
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

Lemma s32_mod : forall v, 0 <= v < 2 ^ 32 -> in_int (s32 v) /\ s32 v mod 2 ^ 32 = v.
Proof.
  intros v Hv. unfold in_int, s32. destruct (Z.ltb_spec v 2147483648).
  - split; [lia|]. apply Z.mod_small. lia.
  - split; [lia|]. replace (v - 4294967296) with (v + (-1) * 2 ^ 32) by (pow_lits; lia).
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

(** The harness's five gzprintf calls are vsnprintf's five shapes (GzC3/GzPrintf's [vsn_shape]): "%d" / "%c" of an
    int, "%s" of a string, "%f" of a widened float (fcvt.d.s, F32Widen), a text with no '%'. *)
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
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Let igb := @HarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @HarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @HarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @HarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @HarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @HarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @HarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @HarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @HarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_spill := @HarnessKit.hw_spill St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @HarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @HarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

Variable wr_ok : St -> Z -> Prop.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf11 : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

Hypothesis GZPRINTF :
  gzprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.

(** Case 11's call from 0x16a60, for a static format in a1 and one argument word in a2: a0 <- file;
    gzprintf(file, fmt, w), its result dropped; the join. *)
Lemma c11_call : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z)
    (fmt : list Z) (Fm : Z) (args : list gz_arg) (out : list Z) (w : word)
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s3v s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc -> croom k r ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> fmt_at psegs Fm fmt ->
  vargs_ok psegs m (bv_unsigned sp0 + -160) [w; a3; a4; a5; a6; a7] args ->
  implM psegs (gbind gops (gzprintf gops gfuel r fmt args) (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz Fm) w a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s6v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16adc) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ROOM HGVS VSH HOUT HFMT HVA.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & AL0 & SPB).
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzprintf HW) as (ENV & GZF & STKB & AL).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzprintf) as STK0.
  assert (SP160 : bv_unsigned (wz (bv_unsigned sp0 + -160)) = bv_unsigned sp0 + -160) by (apply unsigned_lit; lia).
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
                 split; [rewrite SP160; exact HVA | exact (env_wr_okf11 _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 92900)) with (wz 92900) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                           ltac:(unfold SN_TEXT_MAX; split; lia) ROOM)].
Qed.

(** The five texts the harness's gzprintf calls make exist and are at most 80 bytes (MRowsInst's [pf80], with its
    texts' existence). *)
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

(** 11/2 from 0x16f34: gzprintf(file, "%c", the next byte, or 1 with no input left). *)
Lemma c11_2 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b b1 (d1 : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: b1 :: d1) -> frm0 fc -> croom k r ->
  implM psegs (gbind gops (gzprintf gops gfuel r FMT_C [GaInt (if 1 <=? zlen d1 then nth 0 d1 0 else 1)])
                 (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; b1]) d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 2)) s3v s4v (wz 26) s6v (wz (zlen d1)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16fb0) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof PFS as (_ & _ & PFC & _).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d1 as [|c1 d2].
  - change (zlen (@nil Z)) with 0.
    run_until 0x16adc. apply evt_done.
    destruct (PFC 1 ltac:(lia)) as (out & HO & HL).
    pose proof (vsh_c 1) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] FMT_C 67596 [GaInt 1] out);
      try eassumption.
    + exact fmt_c_at.
    + cbn [vargs_ok varg_ok]. split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
  - pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as CR. cbv beta in CR.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: c1 :: d2)) 2 (Z_to_bv 8 c1) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD2.
    assert (ZL : zlen (c1 :: d2) = zlen d2 + 1) by apply zlen_cons1.
    assert (ZL2 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZLA : zlen (b :: b1 :: c1 :: d2) = zlen d2 + 3) by (rewrite !zlen_cons1; lia).
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16adc. apply evt_done.
    rewrite (zxb_wz c1) by lia.
    replace (1 <=? zlen (c1 :: d2)) with true by (symmetry; apply Z.leb_le; lia). cbn [nth].
    destruct (PFC c1 CR) as (out & HO & HL).
    pose proof (vsh_c c1) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] (c1 :: d2) FMT_C 67596 [GaInt c1] out);
      try eassumption.
    + exact fmt_c_at.
    + cbn [vargs_ok varg_ok]. split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
Qed.

(** 11/0 from 0x16ec8: gzprintf(file, "%d", the next four bytes as a little-endian int, or 1 with fewer left). *)
Lemma c11_0 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b b1 (d1 : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: b1 :: d1) -> frm0 fc -> croom k r ->
  implM psegs (gbind gops (gzprintf gops gfuel r FMT_D [GaInt (if 4 <=? zlen d1 then s32 (le32 d1) else 1)])
                 (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; b1]) d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 2)) s3v s4v (wz 26) s6v (wz (zlen d1)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16f7c) fc None m (seg_rom psegs)).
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
    run_until 0x16adc. apply evt_done.
    destruct (PFD 1 ltac:(unfold in_int; lia)) as (out & HO & HL).
    pose proof (vsh_d 1) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 FMT_D 67588 [GaInt 1] out);
      try eassumption.
    + exact fmt_d_at.
    + cbn [vargs_ok varg_ok]. split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
  - destruct d1 as [|x0 [|x1 [|x2 [|x3 d5]]]]; try (exfalso; unfold zlen in K; cbn [length] in K; lia).
    pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as XR.
    pose proof (Forall_inv XR) as X0. pose proof (Forall_inv (Forall_inv_tail XR)) as X1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail XR))) as X2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail XR)))) as X3.
    cbv beta in X0, X1, X2, X3.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 2 (Z_to_bv 8 x0) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD2.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 3 (Z_to_bv 8 x1) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD3.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 4 (Z_to_bv 8 x2) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD4.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 5 (Z_to_bv 8 x3) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD5.
    run_until 0x16adc. apply evt_done.
    rewrite (zxb_wz x0), (zxb_wz x1), (zxb_wz x2), (zxb_wz x3) by lia.
    rewrite (unsigned_lit x0), (unsigned_lit x1), (unsigned_lit x2), (unsigned_lit x3) by lia.
    replace (4 <=? zlen (x0 :: x1 :: x2 :: x3 :: d5)) with true by (symmetry; apply Z.leb_le; lia).
    assert (LE : le32 (x0 :: x1 :: x2 :: x3 :: d5) = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) by reflexivity.
    rewrite LE.
    destruct (s32_mod (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) ltac:(pow_lits; lia)) as [II IM].
    destruct (PFD _ II) as (out & HO & HL).
    pose proof (vsh_d (s32 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] (x0 :: x1 :: x2 :: x3 :: d5) FMT_D 67588
              [GaInt (s32 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))] out); try eassumption.
    + exact fmt_d_at.
    + cbn [vargs_ok varg_ok]. split; [split; [exact II | rewrite IM; apply le32_word_mod; lia] | exact I].
Qed.

(** 11/1 from 0x16a18, fa5 already 1.0 (the default): gzprintf(file, "%f", the next four bytes as a float widened
    to double, or 1.0 with fewer left).  The patched load goes through the frame's word at sp0 - 136. *)
Lemma c11_1 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b b1 (d1 : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: b1 :: d1) -> frm0 fc -> croom k r ->
  implM psegs (gbind gops (gzprintf gops gfuel r FMT_F
                             [GaDouble (f32_to_f64 (if 4 <=? zlen d1 then le32 d1 else F32_ONE))])
                 (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; b1]) d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 2)) s3v s4v (wz 26) s6v (wz (zlen d1)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        (bvmap_set 15 (wz 4607182418800017408) F) (wz 0x16a94) fc None m (seg_rom psegs)).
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
    run_until 0x16adc. apply evt_done.
    destruct (PFF F32_ONE ltac:(unfold F32_ONE; lia)) as (out & HO & HL).
    pose proof (vsh_f F32_ONE ltac:(unfold F32_ONE; lia)) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 FMT_F 67592
              [GaDouble (f32_to_f64 F32_ONE)] out); try eassumption.
    + exact fmt_f_at.
    + cbn [vargs_ok varg_ok]. split; [vm_compute; reflexivity | exact I].
  - destruct d1 as [|x0 [|x1 [|x2 [|x3 d5]]]]; try (exfalso; unfold zlen in K; cbn [length] in K; lia).
    pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as XR.
    pose proof (Forall_inv XR) as X0. pose proof (Forall_inv (Forall_inv_tail XR)) as X1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail XR))) as X2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail XR)))) as X3.
    cbv beta in X0, X1, X2, X3.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 2 (Z_to_bv 8 x0) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD2.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 3 (Z_to_bv 8 x1) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD3.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 4 (Z_to_bv 8 x2) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD4.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5)) 5 (Z_to_bv 8 x3) _ DATA eq_refl
                  ltac:(lia) eq_refl) as RD5.
    destruct CELLS as ((z0 & j1 & FR0) & _).
    pose proof LAWS as (L_mi & _). pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
    pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
    pose proof (munch_refl [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -120)] m) as MUS.
    pose proof (wmono_refl psegs m) as WMS.
    pose proof (rw_cells_split_CB psegs m (bv_unsigned sp0 + -144) [C8 z0] 16 j1 [] [4%nat; 12%nat] FR0
                  ltac:(cbn [sum_nat]; lia)) as FRS.
    clear FR0. cbn [app mk_CB_cells] in FRS.
    run_until 0x16adc. apply evt_done.
    (* the world over the frame word's new bytes *)
    pose proof (rw_cells_merge psegs _ _ [C8 z0] [_; _] [] FRS) as FR16.
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in FR16.
    assert (HW0 : hworld c s0st m00 lo sp0 tp rsav s m0 r file dp (b :: b1 :: x0 :: x1 :: x2 :: x3 :: d5))
      by (eapply hw_spill; [exact ZRDK | exact ZRIK | exact HW | exact MUS | exact WMS | exact MI | exact FR16]).
    replace (4 <=? zlen (x0 :: x1 :: x2 :: x3 :: d5)) with true by (symmetry; apply Z.leb_le; lia).
    assert (LE : le32 (x0 :: x1 :: x2 :: x3 :: d5) = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) by reflexivity.
    rewrite LE.
    assert (FB : 0 <= x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 < 2 ^ 32) by (pow_lits; lia).
    destruct (PFF _ FB) as (out & HO & HL).
    pose proof (vsh_f _ FB) as VSH.
    eapply (c11_call k c s0st m00 s m0 lo sp0 gp tp rsav r file dp [b; b1] (x0 :: x1 :: x2 :: x3 :: d5) FMT_F 67592
              [GaDouble (f32_to_f64 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))] out); try eassumption.
    + exact fmt_f_at.
    + cbn [vargs_ok varg_ok]. split; [| exact I].
      rewrite (zxb_wz x0), (zxb_wz x1), (zxb_wz x2), (zxb_wz x3) by lia.
      rewrite (unsigned_lit x0), (unsigned_lit x1), (unsigned_lit x2), (unsigned_lit x3) by lia.
      unfold fcvt_d_s. rewrite OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.FP.unbox_nan_box.
      rewrite bv_extract_unsigned, Z.shiftr_0_r, le_bytes_to_word_le4.
      unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32. rewrite Z.mod_mod by lia.
      rewrite (le32_word64_mod x0 x1 x2 x3) by lia.
      destruct (widen_range RNE (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3)) as [WR _].
      rewrite unsigned_lit by exact WR.
      apply convert_f32_to_f64. exact FB.
Qed.

(** 11/3 from 0x16fec (sz in s3): case 1's cell walk (the cell of [sz] bytes, 16 on the stack, zeroed by harness
    patch 03, the copy of the input at [S], the NUL), then gzprintf(file, "%s", cell), the cell's end; the
    result is dropped. *)
Lemma c11_3 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzprintf gops gfuel r FMT_S [GaStr (upto_nul s)])
                   (fun x => let (f, _) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz sz) s4v (wz 26) s6v (wz (zlen d1)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x17068) fc None m (seg_rom psegs)).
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
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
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
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  replace (bv_unsigned sp0 + -160 - 16) with (bv_unsigned sp0 + -176) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, sz - 1) *)
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the cell's [sz] bytes (zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4256 + 4080) with (bv_unsigned sp0 + -176) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -176) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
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
         call (memcpy_z (bv_unsigned sp0 + -176) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  (* the cell as one byte array, then the harness's NUL at [sz - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (sz + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (sz + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 5 step.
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
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -176));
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
         assert (CSTR : bytes_at psegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: assert (LUB : 0 <= zlen (upto_nul bs) <= 16) by (unfold zlen; pose proof (upto_nul_length bs); lia).
  (* the string's slack to the aligned word, in the cell *)
  all: pose proof (cell_str_slack _ _ _ (upto_nul bs) suf (Z.to_nat sz) UB
                     ltac:(rewrite upd_length, length_app, LSRC, LREST; lia) ltac:(Z.div_mod_to_equations; lia)
                     (eq_trans VB1 (f_equal gz_bytes BV))) as SLK.
  (* the handle is untouched by the cell's writes *)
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
         assert (CSL : bytes_at psegs mm (bv_unsigned sp0 + -176) (gz_bytes (upto_nul bs ++ [0]) ++ sl))
       end.
  all: [> apply bytes_at_app; split; [exact CSTR | replace (bv_unsigned sp0 + -176 + Z.of_nat (length (gz_bytes (upto_nul bs ++ [0]))))
                    with (bv_unsigned sp0 + -176 + zlen (upto_nul bs) + 1)
                    by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia); exact SLB] | idtac
       | apply bytes_at_app; split; [exact CSTR | replace (bv_unsigned sp0 + -176 + Z.of_nat (length (gz_bytes (upto_nul bs ++ [0]))))
                    with (bv_unsigned sp0 + -176 + zlen (upto_nul bs) + 1)
                    by (unfold gz_bytes, zlen; rewrite length_map, length_app; cbn [length]; lia); exact SLB] | idtac ].
  all: eapply igb; [eapply (GZPRINTF r file 67600 FMT_S [GaStr (upto_nul bs)] out HO (vsh_s _) HL ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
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
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac ].
  (* the cell's end, the stack pointer back, s5 back to 26, the join *)
  all: replace (ret_pc (wz 94420)) with (wz 94420) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: do 4 step. all: apply evt_done.
  all: eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                        | exact HR'].
Qed.

(** 11/4 from 0x16f54 (sz in s4): the cell of [sz] bytes (16 on the stack), zeroed (harness patch 03), the copy of
    the input at [S]; every '%' among its first [sz - 1] bytes made '!'; gzprintf(file, cell), the cell's end; the
    result is dropped. *)
Lemma c11_4 : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s3v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzprintf gops gfuel r (upto_nul (no_percent s)) [])
                   (fun x => let (f, _) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             s3v (wz sz) (wz 26) s6v (wz (zlen d1)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16fd0) fc None m (seg_rom psegs)).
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
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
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
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  replace (bv_unsigned sp0 + -160 - 16) with (bv_unsigned sp0 + -176) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, sz - 1) *)
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the cell's [sz] bytes (zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4256 + 4080) with (bv_unsigned sp0 + -176) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -176) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  (* s9 = sz - 1 and its zero extension in s6: the copy length is min(dataLen, sz - 1) *)
  do 5 step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -176) S nn (gz_bytes (firstn nn d1)) jk) end.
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
  (* the zeroed rest of the cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  (* the cell as Z values: the copy, the memset's zeros, the slack *)
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: lazymatch type of U with u8arr _ ?mm ?A (gz_bytes (firstn _ _) ++ (?zs ++ ?jr)) =>
         assert (UC : u8arr psegs mm A (gz_bytes (firstn nn d1 ++ map bv_unsigned (zs ++ jr))))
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
         assert (UB0 : bytes_at psegs mm A (gz_bytes (vla_bytes (vla_peek sz d1) [])))
           by (rewrite <- BS0; unfold gz_bytes; rewrite <- firstn_map; apply bytes_at_firstn_b; exact (proj1 UC))
       end.
  (* the model learns the cell before the loop changes it *)
  all: apply evt_done.
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -176) (vla_bytes (vla_peek sz d1) []));
         [ exact UB0 | split; [cbv beta iota; reflexivity | exact BSR] | ].
  all: cbv beta.
  all: eapply implM_evt; [| intros ms' HP; exact HP].
  all: set (bs := vla_bytes (vla_peek sz d1) []) in *.
  (* the '%' loop over the first sz - 1 bytes (none for sz = 1) *)
  all: rewrite <- (pct_upto_0 cz) in UC.
  all: step. all: if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  all: [> (assert (SZ1 : szn = 1%nat) by (subst szn; lia);
            replace (pct_upto 0 cz) with (pct_upto (szn - 1) cz) in UC by (rewrite SZ1; reflexivity);
            rename UC into UL; rename MI into MIL; rename MU into MUL; rename WM into WML) | (step; step;
            rewrite ?(unsigned_lit (bv_unsigned sp0 + -176)) by lia;
            rewrite (unsigned_lit (sz + -1)) by lia; rewrite zext32_inner by lia;
            replace (bv_unsigned sp0 + -176 + (sz + -1)) with (bv_unsigned sp0 + -176 + Z.of_nat (szn - 1))
              by (subst szn; lia);
            eapply (pct_loop0 (szn - 2) (szn - 1) _ m _ (bv_unsigned sp0 + -176) lo (bv_unsigned sp0 + -160) cz);
            [ subst szn; lia | rewrite LCZ; subst szn; lia | exact CZR | lia | subst szn; lia | lia | lia
            | rewrite pct_upto_0 in UC; exact UC | exact MI | exact MU | exact WM | ];
            intros mL a2L a3L UL MIL MUL WML) | (assert (SZ1 : szn = 1%nat) by (subst szn; lia);
            replace (pct_upto 0 cz) with (pct_upto (szn - 1) cz) in UC by (rewrite SZ1; reflexivity);
            rename UC into UL; rename MI into MIL; rename MU into MUL; rename WM into WML) | (step; step;
            rewrite ?(unsigned_lit (bv_unsigned sp0 + -176)) by lia;
            rewrite (unsigned_lit (sz + -1)) by lia; rewrite zext32_inner by lia;
            replace (bv_unsigned sp0 + -176 + (sz + -1)) with (bv_unsigned sp0 + -176 + Z.of_nat (szn - 1))
              by (subst szn; lia);
            eapply (pct_loop0 (szn - 2) (szn - 1) _ m _ (bv_unsigned sp0 + -176) lo (bv_unsigned sp0 + -160) cz);
            [ subst szn; lia | rewrite LCZ; subst szn; lia | exact CZR | lia | subst szn; lia | lia | lia
            | rewrite pct_upto_0 in UC; exact UC | exact MI | exact MU | exact WM | ];
            intros mL a2L a3L UL MIL MUL WML) ].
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
         assert (FMB : bytes_at psegs mm (bv_unsigned sp0 + -176) (gz_bytes (fmt ++ [0])))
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
  (* the handle is untouched by the cell's writes *)
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MUL WML ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r SN_TEXT_MAX)
         by (eapply gz_room_mono; [| exact (proj1 ROOM)];
             assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
             assert (2 ^ 32 = 4294967296) by reflexivity; unfold SN_TEXT_MAX; lia).
  all: eapply igb; [eapply (GZPRINTF r file (bv_unsigned sp0 + -176) fmt [] out HO (vsh_text fmt FMR) HL ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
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
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ UL) as CELL.
  all: unfold gz_bytes in CELL. all: rewrite length_map, pct_upto_length, LCZ in CELL.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MUL) WML
                       ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo)
         by (eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
             rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
             cbn [cells_size csize Nat.add] in K1; nat_lits K1;
             replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1).
  (* the cell's end, the stack pointer back, s9 back to 79, s5 back to 26, the join *)
  all: replace (ret_pc (wz 94300)) with (wz 94300) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: do 5 step. all: apply evt_done.
  all: eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                        | exact HR'].
Qed.

(** Case 11, gzprintf: the selector byte mod 5 picks "%d", "%f", "%c", "%s" or the input as the format. *)
Lemma case11 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 11.
Proof.
  intros ZRDK ZRIK.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof PFS as (_ & PFF & _).
  pose proof HW as (_ & _ & ENV & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof LAWS as (L_mi & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  change (wz (jt 11)) with (wz 92748).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - (* no selector byte: "%f" of 1.0f *)
    cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16adc. apply evt_done.
    replace (4 <=? 0) with false by reflexivity.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    destruct (PFF F32_ONE ltac:(unfold F32_ONE; lia)) as (out & HO & HL).
    pose proof (vsh_f F32_ONE ltac:(unfold F32_ONE; lia)) as VSH.
    eapply (c11_call k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] FMT_F 67592
              [GaDouble (f32_to_f64 F32_ONE)] out); try eassumption.
    + exact fmt_f_at.
    + cbn [vargs_ok varg_ok]. split; [vm_compute; reflexivity | exact I].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: b1 :: d1) = zlen d1 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    assert (ZL1 : zlen (b1 :: d1) = zlen d1 + 1) by apply zlen_cons1.
    step. step. step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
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
      run_until 0x16f7c. apply evt_done. rewrite DP2.
      eapply (c11_0 k c s0st m00 s m lo sp0 gp tp rsav r file dp b b1 d1); eassumption.
    + (* 11/1, "%f" *)
      run_until 0x16a94. apply evt_done. rewrite DP2.
      eapply (c11_1 k c s0st m00 s m lo sp0 gp tp rsav r file dp b b1 d1); eassumption.
    + (* 11/2, "%c" *)
      run_until 0x16fb0. apply evt_done. rewrite DP2.
      eapply (c11_2 k c s0st m00 s m lo sp0 gp tp rsav r file dp b b1 d1); eassumption.
    + (* 11/3, "%s" of a cell *)
      run_until 0x16e2c.
      destruct d1 as [|b2 d2].
      * cbn [size16_or8 byte_map fst snd run_op_p run_op]. change (zlen (@nil Z)) with 0.
        run_until 0x17068. apply evt_done.
        replace (dp + zlen [b; b1] - 0) with (dp + zlen [b; b1]) by lia.
        eapply (c11_3 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] _ 8 (dp + 2)); try assumption;
          try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
      * cbn [size16_or8 byte_map fst snd run_op_p run_op].
        pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
        pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                      eq_refl) as RD2.
        assert (ZL2 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (rewrite !zlen_cons1; lia).
        assert (ZL3 : 0 <= zlen d2) by (unfold zlen; lia).
        assert (ZL4 : zlen (b2 :: d2) = zlen d2 + 1) by apply zlen_cons1.
        step. if_cases KS; zify_cond KS; try (exfalso; rewrite ?unsigned_lit in KS by lia; lia).
        run_until 0x17068. apply evt_done.
        rewrite (zxb_byte b2) by lia.
        replace (zlen (b :: b1 :: b2 :: d2) + -3) with (zlen d2) by lia.
        destruct (sz_facts b2 BR2) as (SZ & A16).
        replace (dp + zlen (b :: b1 :: b2 :: d2) - zlen d2) with (dp + zlen [b; b1; b2])
          by (rewrite ZL2; unfold zlen; cbn [length]; lia).
        eapply (c11_3 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1; b2] d2 _ (Z.land b2 15 + 1) (dp + 3));
          try assumption; try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
    + (* 11/4, the input as the format *)
      run_until 0x16f60.
      destruct d1 as [|b2 d2].
      * cbn [size16_or8 byte_map fst snd run_op_p run_op]. change (zlen (@nil Z)) with 0.
        run_until 0x16fd0. apply evt_done.
        replace (dp + zlen [b; b1] - 0) with (dp + zlen [b; b1]) by lia.
        eapply (c11_4 k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] _ 8 (dp + 2)); try assumption;
          try lia; try reflexivity.
        all: unfold zlen; cbn [length]; lia.
      * cbn [size16_or8 byte_map fst snd run_op_p run_op].
        pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
        pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                      eq_refl) as RD2.
        assert (ZL2 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (rewrite !zlen_cons1; lia).
        assert (ZL3 : 0 <= zlen d2) by (unfold zlen; lia).
        assert (ZL4 : zlen (b2 :: d2) = zlen d2 + 1) by apply zlen_cons1.
        step. if_cases KS; zify_cond KS; try (exfalso; rewrite ?unsigned_lit in KS by lia; lia).
        run_until 0x16fd0. apply evt_done.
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
