(* [comment removed for export]


 *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc AdlerModel ZChkAdl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.
Module ZC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZChecksum.
Module ZI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.

(* ================================================================= *)
(** ** multmodp / x2nmodp / the combine family *)
(* ================================================================= *)
Lemma bstep_agree : forall b, bstep b = ZA.c_bstep b.
Proof. intros b. reflexivity. Qed.

Lemma mm_loop_agree : forall i a b p, mm_loop i a b p = ZA.mm_loop_m i a b p.
Proof.
  induction i as [|i IH]; intros a b p; cbn [mm_loop ZA.mm_loop_m]; [reflexivity|].
  rewrite bstep_agree, IH. reflexivity.
Qed.

Lemma multmodp_agree : forall a b, multmodp a b = ZA.multmodp_m a b.
Proof. intros. unfold multmodp, ZA.multmodp_m. apply mm_loop_agree. Qed.

Lemma x2n_agree : forall i, x2n i = ZA.x2n_m i.
Proof. intros i. reflexivity. Qed.

Lemma x2n_loop_agree : forall f n k p, x2n_loop f n k p = ZA.x2n_loop_m f n k p.
Proof.
  induction f as [|f IH]; intros n k p; cbn [x2n_loop ZA.x2n_loop_m]; [reflexivity|].
  rewrite IH, multmodp_agree, x2n_agree. reflexivity.
Qed.

Lemma x2nmodp_agree : forall n k, x2nmodp n k = ZA.x2nmodp_m n k.
Proof. intros. unfold x2nmodp, ZA.x2nmodp_m. apply x2n_loop_agree. Qed.

Lemma land_M32_small : forall x, 0 <= x < 2^32 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma crc32_combine_agree : forall crc1 crc2 len2, 0 <= crc1 < 2^32 ->
  crc32_combine crc1 crc2 len2 = ZA.crc32_combine_m crc1 crc2 len2.
Proof.
  (*                        , zlib 1.4: both sides are crc32_combine_op at crc32_combine_gen64; crc1 is masked on both *)
  intros crc1 crc2 len2 H.
  unfold crc32_combine, crc32_combine64, crc32_combine_op, crc32_combine_gen64, ZA.crc32_combine_m, ZA.C_M32, M32.
  (* cbv beta iota after each case split: an unreduced `if` makes the final conversion unfold multmodp (it timed out) *)
  destruct (len2 <? 0); cbv beta iota; [reflexivity|].
  (* fully instantiated rewrites: `rewrite <- x2nmodp_agree` with an open pattern unfolded x2nmodp and hung
     (measured with coqc -time on        ,       ) *)
  rewrite (x2nmodp_agree len2 3). destruct (ZA.x2nmodp_m len2 3 =? 0); cbv beta iota; [reflexivity|].
  rewrite (multmodp_agree (ZA.x2nmodp_m len2 3) (Z.land crc1 4294967295)). reflexivity.
Qed.

Lemma crc32_combine_gen_agree : forall len2, crc32_combine_gen len2 = ZA.crc32_combine_gen_m len2.
Proof.
  intros. unfold crc32_combine_gen, crc32_combine_gen64, ZA.crc32_combine_gen_m.
  destruct (len2 <? 0); cbv beta iota; [reflexivity | apply x2nmodp_agree].   (* 1.4: 0 at a negative length *)
Qed.

(** [multmodp] reads only bits 0..31 of its first argument *)
Lemma mm_loop_low32 : forall i a b p, (Z.of_nat i <= 31)%Z -> 0 <= a ->
  mm_loop i a b p = mm_loop i (a mod 2^32) b p.
Proof.
  induction i as [|i IH]; intros a b p Hi Ha; cbn [mm_loop].
  - rewrite Z.mod_pow2_bits_low by lia. change (2 ^ Z.of_nat 0) with 1. rewrite !Z.mod_1_r. reflexivity.
  - rewrite Z.mod_pow2_bits_low by lia.
    rewrite (Z.mod_mod_divide a (2 ^ 32) (2 ^ Z.of_nat (S i))).
    2:{ exists (2 ^ (32 - Z.of_nat (S i))). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite (IH a) by lia. reflexivity.
Qed.

Lemma crc32_combine_op_agree : forall crc1 crc2 op, 0 <= crc1 < 2^32 -> 0 <= op ->
  crc32_combine_op crc1 crc2 op = ZA.crc32_combine_op_m crc1 crc2 op.
Proof.
  intros crc1 crc2 op H Hop. unfold crc32_combine_op, ZA.crc32_combine_op_m, ZA.C_M32, M32.
  destruct (op =? 0); cbv beta iota; [reflexivity|].   (*                        , zlib 1.4: op = 0 gives 0 on both sides *)
  apply (f_equal (fun x => Z.lxor x (Z.land crc2 4294967295))).
  transitivity (multmodp (Z.land op 4294967295) (Z.land crc1 4294967295)); [| apply multmodp_agree].
  unfold multmodp.
  transitivity (mm_loop 31 (op mod 2 ^ 32) (Z.land crc1 4294967295) 0);
    [apply (mm_loop_low32 31 op (Z.land crc1 4294967295) 0); [cbn; lia| exact Hop]|].
  f_equal. change 4294967295 with (Z.ones 32). symmetry. apply Z.land_ones. lia.
Qed.

Lemma adler32_combine_agree : forall a1 a2 len2, adler32_combine_model a1 a2 len2 = ZA.adler32_combine_m a1 a2 len2.
Proof. intros. reflexivity. Qed.

(* ================================================================= *)
(** ** crc32_z: cks [crc32_z_model] = zmodel [crc32_model (wrap32 c)] *)
(* ================================================================= *)
Lemma xt_agree : forall c, CkXt.xt c = ZC.xt c.
Proof. intros c. reflexivity. Qed.
Lemma xtn_agree : forall n c, CkXt.xtn n c = ZC.xtn n c.
Proof. induction n as [|n IH]; intros c; cbn [CkXt.xtn ZC.xtn]; [reflexivity|]. etransitivity; [apply IH|]. apply (f_equal (fun x => ZC.xtn n x)). apply xt_agree. Qed.
Lemma crc_step_agree : forall c b, CkXt.crc_step c b = ZC.crc_step c b.
Proof. intros c b. unfold CkXt.crc_step, ZC.crc_step. apply xtn_agree. Qed.
Lemma fold_left_ext : forall {A B} (f g : A -> B -> A) l a, (forall x y, f x y = g x y) -> fold_left f l a = fold_left g l a.
Proof. intros A B f g l. induction l as [|y l IH]; intros a H; cbn [fold_left]; [reflexivity|]. rewrite (H a y). apply IH. exact H. Qed.
Lemma crc_fold_agree : forall bs c, CkXt.crc_fold c bs = ZC.crc_fold c bs.
Proof. intros bs c. exact (fold_left_ext CkXt.crc_step ZC.crc_step bs c crc_step_agree). Qed.

Lemma crc_pre_wrap : forall c, crc_pre c = Z.lxor (ZI.wrap32 c) ZC.MASK32.
Proof.
  intros c. unfold crc_pre, ZI.wrap32, ZC.MASK32, M32. change 4294967295 with (Z.ones 32).
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
  destruct (Z_lt_dec n 32).
  - rewrite Z.ones_spec_low by lia. destruct (Z.testbit c n); reflexivity.
  - rewrite Z.ones_spec_high by lia. destruct (Z.testbit c n); reflexivity.
Qed.

Lemma crc32_z_agree : forall adr c bs, bytes bs -> crc32_z_model adr c bs = ZC.crc32_model (ZI.wrap32 c) bs.
Proof.
  intros adr c bs Hbs. etransitivity; [apply crc32_z_model_spec; exact Hbs|].
  unfold crc32_spec, ZC.crc32_model. unfold M32, ZC.MASK32.
  apply (f_equal (fun x => Z.lxor x 4294967295)).
  transitivity (ZC.crc_fold (crc_pre c) bs); [apply crc_fold_agree|].
  apply (f_equal (fun x => ZC.crc_fold x bs)). apply crc_pre_wrap.
Qed.

Lemma crc32_m_agree : forall adr c bs, bytes bs -> crc32_z_model adr c bs = ZA.crc32_m c (Some bs).
Proof. intros. unfold ZA.crc32_m. apply crc32_z_agree. assumption. Qed.

(* ================================================================= *)
(** ** adler32_z: cks [adler32_z_model] = zmodel [adler32_model] for a canonical seed *)
(* ================================================================= *)
Lemma adl_sums : forall bs a b, ZC.adl bs a b = adler_sums (a, b) bs.
Proof.
  induction bs as [|x bs IH]; intros a b; [reflexivity|].
  cbn [ZC.adl]. rewrite adler_sums_cons. unfold adler_stepm. cbn [fst snd]. apply IH.
Qed.

Lemma adler32_z_agree : forall a bs, adler_ok a -> bytes bs -> adler32_z_model a bs = ZC.adler32_model a bs.
Proof.
  intros a bs Hok Hbs. pose proof Hok as (Ha & Hl & Hh).
  etransitivity; [apply adler32_z_model_spec; [exact Hok| exact Hbs]|].
  unfold adler_spec, ZC.adler32_model.
  pose proof (CkMathAdler.lo16_range a) as R1. pose proof (CkMathAdler.hi16_range a) as R2.
  assert (E1 : Z.land a 65535 mod ZC.ABASE = lo16 a) by (unfold lo16, ZC.ABASE; unfold lo16, BASE in Hl, R1; apply Z.mod_small; lia).
  assert (E2 : Z.land (Z.shiftr a 16) 65535 mod ZC.ABASE = hi16 a) by (unfold hi16, ZC.ABASE; unfold hi16, BASE in Hh, R2; apply Z.mod_small; lia).
  rewrite E1, E2, adl_sums.
  pose proof (adler_sums_range bs (lo16 a) (hi16 a) ltac:(lia) ltac:(lia)) as Hr.
  destruct (adler_sums (lo16 a, hi16 a) bs) as [x y]. cbn [fst snd] in *.
  unfold adler_comb. rewrite Z.lor_comm. apply ZChkAdl.combine_lor; unfold BASE in Hr; lia.
Qed.

Lemma adler32_m_agree : forall a bs, adler_ok a -> bytes bs -> adler32_z_model a bs = ZA.adler32_m a (Some bs).
Proof. intros. unfold ZA.adler32_m. apply adler32_z_agree; assumption. Qed.

Lemma adler_ok_1 : adler_ok 1.
Proof. unfold adler_ok, lo16, hi16, BASE. cbn. repeat split; lia. Qed.
