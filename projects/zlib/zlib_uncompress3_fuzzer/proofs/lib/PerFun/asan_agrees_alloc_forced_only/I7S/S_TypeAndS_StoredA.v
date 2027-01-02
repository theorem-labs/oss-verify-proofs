(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_Type.v, SHA-256
   1c266545cd24eb2946ce25c207d07d2d222cdea23cc7f1e8bbbf6de3539f36cf and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_StoredA.v, SHA-256
   2188a35b9f309c4f16b79374e46f53cf197a883eabb6afd166f4541f9beb67a3; 2 files joined in one, each a module with its old
   name; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/I7S/S_TypeAndS_StoredA.v, SHA-256
   2e70605f7b6e8a902a8011697a80266c9b2e6f6b03b549282958bce3cd707d65; with the module paths and addresses of this target.
   *)
(* 2 modules, each named after the file that it was; other files name them S_TypeAndS_StoredA.<module>: S_Type,
   S_StoredA. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr
  Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IConj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOkAnd2More TraceLemmas_Files.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.I7S Require BaseAndClDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require S_ZBF_general.

Module S_Type.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import BaseAndClDefs.SBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fxG : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac mode_consts :=
  cbv [reach codes_liveP HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in *.
Ltac mode_solve Mf tac :=
  split_conj;
  first [ right; lia_std
        | intros X; exfalso; lia_std
        | intros Hf; exfalso; destruct (Mf Hf) as [Hx _]; lia_std
        | tac ].
Section FXG. Context {fxG : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition L_TYPEDO_LAST : Z := 87072.
Definition L_TYPEDO_BODY : Z := 88036.
Definition L_TYPEDO_DROP : Z := 89592.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Import S_ZBF_general.S_Type.
Section FXG. Context {fxG : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma hold_u64 : forall h b, 0 <= b <= 40 -> 0 <= h < 2 ^ b -> 0 <= h < 18446744073709551616.
Proof. intros h b Hb Hh. pose proof (pow2_le_40 b Hb). change (2 ^ 40) with 1099511627776 in *. lia. Qed.

Lemma shiftr_lt_pow2 : forall h b k, 0 <= k <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h k < 2 ^ (b - k).
Proof.
  intros h b k Hk Hh. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (b - k)) with b by lia. lia.
Qed.

Lemma pullbyte_bound : forall h b c, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c < 256 ->
  0 <= h + c * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros h b c Hb Hh Hc. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

Lemma bits2_of_shift : forall h, 0 <= h < 18446744073709551616 ->
  Z.shiftr (Z.shiftl h 61 mod 18446744073709551616) 62 = (h / 2) mod 4.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 61) with 2305843009213693952. change (2 ^ 62) with 4611686018427387904. lia.
Qed.

Lemma smod64_nz : forall x, -9223372036854775808 <= x < 9223372036854775808 -> x <> 0 ->
  x mod 18446744073709551616 <> 0.
Proof. intros x Hx Hnz. lia. Qed.

Lemma landm8 : forall b, 0 <= b -> Z.land b (-8) = b - b mod 8.
Proof.
  intros b Hb. change (-8) with (Z.lnot 7). rewrite <- Z.ldiff_land.
  change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia.
Qed.
Lemma land1_mod : forall h, 0 <= h -> Z.land h 1 = h mod 2.
Proof. intros. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma lor8_small : forall b, 0 <= b < 8 -> Z.lor b 8 = b + 8.
Proof.
  intros b Hb.
  assert (C : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  decompose [or] C; subst; reflexivity.
Qed.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fxG : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition bytebits_st (st : ist) : ist :=
  IST CHECK (t_last st) (t_flags st) (t_cin st) (t_cout st)
      (Z.shiftr (t_hold st) (t_bits st mod 8)) (t_bits st - t_bits st mod 8) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Definition typedo_st (st : ist) (m cin1 hold1 bits1 : Z) (fx : bool) : ist :=
  IST m (Z.land hold1 1) (t_flags st) cin1 (t_cout st) (Z.shiftr hold1 3) (bits1 - 3) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st)
      (if fx then CLenfix else t_lc st) (if fx then CDistfix else t_dc st)
      (if fx then 9 else t_lb st) (if fx then 5 else t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma sinv_bytebits : forall cx st lf cf,
  sinv cx st lf cf -> (t_mode st = TYPE \/ t_mode st = TYPEDO) ->
  sinv cx (bytebits_st st) lf cf /\ meas cx (bytebits_st st) < meas cx st.
Proof.
  intros cx st lf cf (R & W & P & Mo) Hm.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode] in Hm.
  unfold RNG in R. icx_cbn. destr_conj R.
  assert (Hk : 0 <= bits mod 8 <= bits) by (Z.to_euclidean_division_equations; lia_std).
  pose proof (shiftr_lt_pow2 hold bits (bits mod 8) ltac:(lia_std) ltac:(lia_std)) as Hsh.
  assert (Hmono : 2 ^ (bits - bits mod 8) <= 2 ^ bits) by (apply Z.pow_le_mono_r; lia_std).
  split.
  - split; [| split; [exact W | split]].
    + unfold RNG, bytebits_st; icx_cbn. split_conj; try assumption; try lia_std.
    + unfold PROG, bytebits_st, Wm in *; icx_cbn. mode_consts. lia_std.
    + pose proof (proj1 (proj2 Mo)) as Mf. clear Mo W P. unfold MODE, bytebits_st; icx_cbn. mode_consts.
      mode_solve Mf fail.
  - apply meas_dec_rank; [unfold Wm, bytebits_st; icx_cbn; lia_std|].
    unfold bytebits_st; cbn [t_mode]. unfold rank. mode_consts.
    destruct Hm as [-> | ->]; cbn; lia_std.
Qed.

Lemma sinv_typedo : forall cx st lf cf m cin1 hold1 bits1 fx,
  sinv cx st lf cf -> (t_mode st = TYPE \/ t_mode st = TYPEDO) ->
  t_cin st <= cin1 <= c_n cx -> 3 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
  8 * (c_n cx - cin1) + bits1 = 8 * (c_n cx - t_cin st) + t_bits st ->
  (m = STORED \/ m = TABLE \/ m = BAD \/ m = LEN_) -> (fx = true <-> m = LEN_) ->
  sinv cx (typedo_st st m cin1 hold1 bits1 fx) lf cf /\ meas cx (typedo_st st m cin1 hold1 bits1 fx) < meas cx st.
Proof.
  intros cx st lf cf m cin1 hold1 bits1 fx (R & W & P & Mo) Hm Hc Hb Hh Hbc HW Hm' Hfx.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_cin t_bits] in Hm, Hc, HW. icx_cbn.
  unfold RNG in R. icx_cbn. destr_conj R.
  pose proof (shiftr_lt_pow2 hold1 bits1 3 ltac:(lia_std) Hh) as Hsh.
  assert (Hl1 : 0 <= Z.land hold1 1 < 2) by (rewrite land1_mod by lia_std; Z.to_euclidean_division_equations; lia_std).
  split.
  - split; [| split; [exact W | split]].
    + unfold RNG, typedo_st; icx_cbn. split_conj; try assumption; try lia_std.
      * destruct fx; [lia_std | assumption].
      * destruct fx; [lia_std | assumption].
      * destruct fx; [lia_std | assumption].
      * destruct fx; [lia_std | assumption].
      * destruct fx; [exact I | assumption].
      * destruct fx; [exact I | assumption].
    + unfold PROG, typedo_st, Wm in *; icx_cbn. mode_consts. lia_std.
    + pose proof (proj1 (proj2 Mo)) as Mf. clear Mo W P. unfold MODE, typedo_st; icx_cbn. mode_consts.
      mode_solve Mf ltac:(intros Hlv; assert (m = 16199) by lia_std; assert (Efx : fx = true) by (apply Hfx; assumption); subst fx;
                          unfold tables_live; cbn; split; reflexivity).
  - apply meas_dec_W. unfold Wm, typedo_st; icx_cbn. lia_std.
Qed.

Lemma mem_u32_eqmod : forall M a e e', e mod 4294967296 = e' mod 4294967296 ->
  mem_u32 R_segs M a e -> mem_u32 R_segs M a e'.
Proof.
  intros M a e e' E H. unfold mem_u32 in *.
  rewrite <- (Z_to_le_bytes_mod32 4 e) in H by lia. rewrite E, Z_to_le_bytes_mod32 in H by lia. exact H.
Qed.

Lemma i_frame_flush5 : forall cx M, i_frame cx M -> mem_u64 R_segs M (c_u cx + -184) (-5).
Proof. intros cx M H. unfold i_frame in H. destr_conj H. assumption. Qed.

Section TYPEDO_CODE.

Lemma typedo_drop : forall cx fin MD T M0 (B : Z) R M st' lf cf hold1 bits1,
  ctx_ok ROMHI_S cx -> m_halted MD = None ->
  sinv cx st' lf cf -> meas cx st' < B ->
  t_hold st' = Z.shiftr hold1 3 -> t_bits st' = bits1 - 3 -> 3 <= bits1 <= 40 -> 0 <= hold1 < two64 ->
  s_fix cx R [] ->
  zget R kS2 = c_n cx - t_cin st' -> zget R kS3 = c_ob cx + t_cout st' -> zget R kRA = c_osz cx - t_cout st' ->
  zget R kS10 = c_q cx + t_cin st' -> zget R kS7 = hold1 -> zget R kS8 = bits1 ->
  k_mem cx fin M0 st' lf cf M ->
  KDISP cx fin MD T M0 B ->
  realizes R_segs (zcfg R_segs L_TYPEDO_DROP (zupd R []) M MD) T.
Proof.
  intros cx fin MD T M0 B R M st' lf cf hold1 bits1 CX Hh SI MB Eh Eb Hb1 Hh1 FX E8 E3 E2 E11 E7 E0 KM KD.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  unfold s_fix in FX. icx_cbn. destr_conj FX.
  zkeysb. unfold L_TYPEDO_DROP, L_DISP in *. zgetl_nil. pose proof two64_eq as TW64.
  zstep Rfd.
  zsetreg (Z.shiftr hold1 3) ltac:(rewrite (Z.mod_small hold1) by lia; reflexivity).
  zstep Rfd.
  zsetreg (bits1 - 3) ltac:(symmetry; rewrite ?swrap32_small by lia; first [reflexivity | lia]).
  zstep Rfd.
  lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ => eapply (KD R' Mx st' lf cf SI MB) end.
  - unfold s_regs_disp, s_fix, s_vars; icx_cbn; zkeys. rewrite Eh, Eb. split_conj; zreg.
  - exact KM.
Qed.

Definition fp_typedo_f (p : Z) : list (Z * Z) := [(p + 8, 8); (p + 120, 24)].
Definition fp_typedo_d (u p : Z) : list (Z * Z) := [(p + 8, 8); (u + 48, 8)].

Lemma typedo_body : forall cx fin MD T M0 Rb l M st lf cf,
  ctx_ok ROMHI_S cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
  (t_mode st = TYPE \/ t_mode st = TYPEDO) -> sinv cx st lf cf ->
  s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
  KALL cx fin MD T M0 (meas cx st) ->
  realizes R_segs (zcfg R_segs L_TYPEDO (zupd Rb l) M MD) T.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  pose proof CX as CX0. pose proof SI as SI0. pose proof KM as KM0.
  open_K K. open_kmem KM. open_std STD. destruct SAT as [Hmode SREST].
  pose proof SI as SI'. dand SI' as (RNG_ & WIN_ & PROG_ & MODE_).
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode] in Hm. icx_cbn.
  unfold RNG in RNG_. icx_cbn. cbv [N_CODES N_LENS] in RNG_. destr_conj RNG_.
  pose proof (proj1 PROG_) as PG1. pose proof (proj1 (proj2 PROG_)) as PG2. clear PROG_. unfold Wm in PG1, PG2. icx_cbn.
  unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  pose proof (hold_u64 hold bits ltac:(lia) ltac:(lia)) as Hh64.
  assert (H12 : mem_u32 R_segs M (p + 12) last) by (unfold st_rest in SREST; icx_cbn; dand SREST as (H12 & _); exact H12).
  clear ROM Wob Ww CST HK Hmode SREST SRET SOUT Hlens Hcodes WIN_ MODE_. unfold i_frame in FRM; icx_cbn; dand FRM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FR120 & FR128 & FR136 & _ & _ & _ & _ & _ & _ & _ & _ & _). (* 1.4: the frame slots the inflate_fixed reloads read *)
  zkeysb. unfold L_TYPEDO, L_TYPEDO_LAST, L_TYPEDO_BODY, L_TYPEDO_DROP, L_SETMODE, L_DISP, L_LEAVE_LD in *.
  pose proof two64_eq as TW64.
  fp_frame_from HP0.
  pose proof (mpostL_stable R_segs M (fp_typedo_f p) ltac:(unfold fp_typedo_f; ranges_ok_tac)) as HSTf.
  assert (HAGf : framed (fun X => mpostL R_segs M X (fp_typedo_f p)) M) by (apply mpostL_refl).
  pose proof (mpostL_stable R_segs M (fp_typedo_d u p) ltac:(unfold fp_typedo_d; ranges_ok_tac)) as HSTd.
  assert (HAGd : framed (fun X => mpostL R_segs M X (fp_typedo_d u p)) M) by (apply mpostL_refl).
  unfold fp_typedo_f, fp_typedo_d in HSTf, HAGf, HSTd, HAGd.
  tstep1 Rfd.
  destruct (Z.eq_dec last 0) as [Hl0 | Hl0].
  2: {
    pose proof (smod64_nz last ltac:(lia) Hl0) as Hnz.
    zbr Rfd true.
    zstep Rfd.
    zsetreg (bits mod 8) ltac:(symmetry; apply land7_mod; lia).
    zstep Rfd.
    zsetreg (bits - bits mod 8) ltac:(symmetry; apply landm8; lia).
    zstep Rfd.
    zsetreg (Z.shiftr hold (bits mod 8))
      ltac:(rewrite (Z.mod_small hold) by lia; rewrite (Z.mod_small (bits mod 8)) by (Z.to_euclidean_division_equations; lia); reflexivity).
    zstep Rfd.
    destruct (sinv_bytebits _ _ lf cf SI0 Hm) as [SI1 MB1].
    clear H12 HSTf HAGf HSTd HAGd. open_kmem KM0. destruct SAT as [Hmode SREST].
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
      eapply (KSM R' Mx (bytebits_st (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext))
                  mode lf cf SI1 MB1) end;
      [ unfold s_regs_d0, s_fix, s_vars, bytebits_st; icx_cbn; cbv [CHECK]; zkeys; split_conj; zreg
      | exact STD | exact Hmode | unfold bytebits_st; exact SREST
      | unfold s_ret, bytebits_st in *; icx_cbn; exact SRET | unfold s_out, bytebits_st in *; icx_cbn; exact SOUT | exact Hlens | exact Hcodes | exact HAG ]. }
  subst last. zbr Rfd false.
  zstep Rfd.
  assert (J : forall RJ cin1 hold1 bits1,
    zget RJ kSP = u + -224 -> zget RJ kGP = K0 kGP -> zget RJ kTP = K0 kTP -> zget RJ kS0 = p ->
    zget RJ kA0 = u -> zget RJ kA1 = 0 -> zget RJ kS6 = p + 168 -> zget RJ kT6 = -16180 ->
    zget RJ kT4 = 30 -> zget RJ kS9 = 67008 -> zget RJ kS4 = 16209 ->
    zget RJ kS2 = n - cin1 -> zget RJ kS3 = ob + cout -> zget RJ kRA = osz - cout ->
    zget RJ kS10 = q + cin1 -> zget RJ kS7 = hold1 -> zget RJ kS8 = bits1 ->
    cin <= cin1 <= n -> 3 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
    8 * (n - cin1) + bits1 = 8 * (n - cin) + bits ->
    realizes R_segs (zcfg R_segs 88036 (zupd RJ []) M MD) T).
  { intros RJ cin1 hold1 bits1. intros. zkeys. clear H12 Hin.
    pose proof (hold_u64 hold1 bits1 ltac:(lia) ltac:(lia)) as Hh1.
    zstep Rfd.
    zstep Rfd.
    zstep Rfd.
    zsetreg ((hold1 / 2) mod 4) ltac:(symmetry; apply bits2_of_shift; lia).
    zstep Rfd.
    tstep1 Rfd.
    assert (DROP : forall RD Mq m fx,
      (m = STORED \/ m = TABLE \/ m = BAD \/ m = LEN_) -> (fx = true <-> m = LEN_) ->
      zget RD kSP = u + -224 -> zget RD kGP = K0 kGP -> zget RD kTP = K0 kTP -> zget RD kS0 = p ->
      zget RD kA0 = u -> zget RD kA1 = 0 -> zget RD kS6 = p + 168 -> zget RD kT6 = -16180 ->
      zget RD kT4 = 30 -> zget RD kS9 = 67008 -> zget RD kS4 = 16209 ->
      zget RD kS2 = n - cin1 -> zget RD kS3 = ob + cout -> zget RD kRA = osz - cout ->
      zget RD kS10 = q + cin1 -> zget RD kS7 = hold1 -> zget RD kS8 = bits1 ->
      mem_u32 R_segs Mq (p + 8) m -> mem_u32 R_segs Mq (p + 12) (Z.land hold1 1) ->
      (fx = true -> mem_u64 R_segs Mq (p + 120) 67422 /\ mem_u64 R_segs Mq (p + 128) 69470 /\
                    mem_u32 R_segs Mq (p + 136) 9 /\ mem_u32 R_segs Mq (p + 140) 5) ->
      (fx = true -> mpostL R_segs M Mq [(p + 8, 8); (p + 120, 24)]) -> (fx = false -> mpostL R_segs M Mq [(p + 8, 8); (u + 48, 8)]) ->
      realizes R_segs (zcfg R_segs 89592 (zupd RD []) Mq MD) T).
    { intros RD Mq m fx Hm1 Hfx E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E16 E17 E18 Mm Ml HT HPa HPb.
      destruct (sinv_typedo (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST mode 0 flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  lf cf m cin1 hold1 bits1 fx SI0 Hm ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; lia) Hm1 Hfx) as [SI1 MB1].
      clear HAGf HSTf HAGd HSTd HST HAG Wstk Wp.
      open_kmem KM0. open_std STD. destruct SAT as [Hmode SREST]. clear Hmode.
      unfold st_rest in SREST. icx_cbn.
      dand SREST as (_ & H24 & H64 & H68 & H92 & H96 & H100 & H104 & H112 & H120 & H124 & H128 & H132 & H136 & H140 & H144).
      fp_frame_from HP0.
      destruct fx;
        [ dand (HT eq_refl) as (T1 & T2 & T3 & T4); clear HT H104 H112 H120 H124; pose proof (HPa eq_refl) as HPq
        | clear HT; pose proof (HPb eq_refl) as HPq ]; clear HPa HPb.
      all: cbv [N_LENS N_CODES] in Hlens, Hcodes.
      all: zreattachL HPq.
      all: eapply (typedo_drop (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 _ RD Mq _ lf cf hold1 bits1 CX0 Hh SI1 MB1);
        [ reflexivity | reflexivity | lia | lia
        | unfold s_fix; icx_cbn; zkeys; split_conj; assumption
        | assumption | assumption | assumption | assumption | assumption | assumption
        | unfold k_mem; split_conj;
          [ close_std
          | unfold st_at, st_rest, typedo_st; icx_cbn; cbv [cp_addr LENFIX_ADDR DISTFIX_ADDR o_codes]; icx_cbn; split_conj; assumption
          | unfold s_ret, typedo_st in *; icx_cbn; assumption
          | unfold s_out, typedo_st in *; icx_cbn; assumption
          | assumption | assumption | exact HAG ]
        | exact KD ]. }
    assert (Hc4 : 0 <= (hold1 / 2) mod 4 < 4) by (Z.to_euclidean_division_equations; lia).
    Local Ltac drop_apply DROP m fx :=
      lazymatch goal with HPq : framed _ ?Mx |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx m fx) end.
    destruct (Z.eq_dec ((hold1 / 2) mod 4) 1) as [E1 | E1].
    {
      clear HAGd HSTd.
      zbr Rfd false.
      zbr Rfd true.
      (* 1.4: TYPE's fixed path CALLS inflate_fixed instead of inlining fixedtables *)
      zstep Rfd. zstep Rfd. zstep Rfd.            (* mv a0,s0; mv s1,ra; jal inflate_fixed *)
      zstep Rfd. zstep Rfd. zstep Rfd.            (* auipc a1; li a2,5; auipc a3 *)
      zstep Rfd. zlit.                            (* addi a1: lenfix *)
      zstep Rfd. zlit.                            (* slli a2,a2,32 *)
      zstep Rfd. zlit.                            (* addi a3: distfix *)
      zstep Rfd. zlit.                            (* addi a2,a2,9 *)
      tstep1 Rfd. tstep1 Rfd. tstep1 Rfd.         (* sd a1,120(a0); sd a3,128(a0); sd a2,136(a0) *)
      zstep Rfd.                                  (* ret *)
      zstep Rfd. tstep1 Rfd. zstep Rfd.           (* li t4,30; ld t6,88(sp); mv ra,s1 *)
      tstep1 Rfd. tstep1 Rfd.                     (* ld a1,104(sp); ld a0,96(sp) *)
      zstep Rfd. zstep Rfd.                       (* addi a2,s4,-10; li a3,6 *)
      tstep1 Rfd.                                 (* sw a2,8(s0) *)
      zbr Rfd true.                               (* bne a1,a3 *)
      lazymatch goal with H120 : mem_u64 _ ?Mx (p + 136) 21474836489 |- realizes _ (zcfg _ _ ?RD ?Mx _) _ =>
        pose proof (mem_u32_eqmod _ _ 21474836489 9 ltac:(reflexivity) (mem_u64_lo32 _ _ _ _ H120)) as Hlb;
        pose proof (mem_u64_hi32 _ _ _ _ H120) as Hdb;
        change (Z.shiftr 21474836489 32) with 5 in Hdb; replace (p + 136 + 4) with (p + 140) in Hdb by lia;
        apply (DROP RD Mx LEN_ true) end;
        [ cbv [LEN_ STORED TABLE BAD]; lia | split; [cbv [LEN_]; lia | reflexivity]
        | zreg .. | assumption | assumption | intros _; split_conj; assumption | intros _; exact HAGf | discriminate ]. }
    clear HAGf HSTf.
    destruct (Z_lt_dec 1 ((hold1 / 2) mod 4)) as [L2 | L2].
    {
      zbr Rfd true.
      zstep Rfd.
      destruct (Z.eq_dec ((hold1 / 2) mod 4) 2) as [E2 | E2].
      -
        zbr Rfd false.
        zstep Rfd. zstep Rfd. zlit.
        zstep Rfd.
        tstep1 Rfd.
        lazymatch goal with |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx TABLE false) end;
          [ cbv [LEN_ STORED TABLE BAD]; lia | split; [discriminate | cbv [LEN_ TABLE]; lia]
          | zreg .. | assumption | assumption | discriminate | discriminate | intros _; exact HAGd ].
      -
        zbr Rfd true.
        zstep Rfd. zstep Rfd. zlit.
        tstep1 Rfd.
        zstep Rfd. zstep Rfd. zlit.
        tstep1 Rfd.
        lazymatch goal with |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx BAD false) end;
          [ cbv [LEN_ STORED TABLE BAD]; lia | split; [discriminate | cbv [LEN_ BAD]; lia]
          | zreg .. | assumption | assumption | discriminate | discriminate | intros _; exact HAGd ]. }
    zbr Rfd false.
    zbr Rfd false.
    zstep Rfd. zstep Rfd. zlit.
    zstep Rfd.
    tstep1 Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx STORED false) end;
      [ cbv [LEN_ STORED TABLE BAD]; lia | split; [discriminate | cbv [LEN_ STORED]; lia]
      | zreg .. | assumption | assumption | discriminate | discriminate | intros _; exact HAGd ]. }
  clear HAGf HSTf HAGd HSTd.
  destruct (Z_lt_dec 2 bits) as [Hb3 | Hb3].
  - zbr Rfd true.
    zstep Rfd.
    lazymatch goal with |- realizes _ (zcfg _ _ ?RJ _ _) _ => apply (J RJ cin hold bits) end; first [zreg | lia].
  - zbr Rfd false.
    destruct (Z.eq_dec (n - cin) 0) as [Hv0 | Hv0].
    +
      zbr Rfd false.
      zstep Rfd.
      clear H12. open_kmem KM0. destruct SAT as [Hmode SREST].
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
        eapply (KLL R' Mx (IST mode 0 flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf SI0) end;
        [ unfold s_regs_leave_ld; icx_cbn; zkeys; split_conj; zreg
        | exact STD | split; [exact Hmode | exact SREST] | exact SRET | exact SOUT | exact Hlens | exact Hcodes | exact HAG ].
    +
      zbr Rfd true.
      pose proof (Hfin cin ltac:(lia)) as Hb0.
      tstep1 Rfd.
      tstep1 Rfd.
      zstep Rfd.
      zsetreg (fin cin * 2 ^ bits) ltac:(rewrite (Z.mod_small bits) by lia; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
      zstep Rfd.
      zsetreg (bits + 8) ltac:(symmetry; apply lor8_small; lia).
      zstep Rfd.
      zstep Rfd.
      zstep Rfd.
      pose proof (pullbyte_bound hold bits (fin cin) ltac:(lia) ltac:(lia) Hb0) as Hpb.
      lazymatch goal with |- realizes _ (zcfg _ _ ?RJ _ _) _ => apply (J RJ (cin + 1) (hold + fin cin * 2 ^ bits) (bits + 8)) end;
        first [zreg | lia].
Qed.

End TYPEDO_CODE.

Theorem arm_TYPEDO_s : arm_stmt L_TYPEDO TYPEDO.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  eapply typedo_body; try eassumption. right; exact Hm.
Qed.

Theorem arm_TYPE_s : arm_stmt L_TYPE TYPE.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  pose proof KM as KM0. open_kmem KM. pose proof STD as STD0. open_std STD.
  pose proof (i_frame_flush5 _ _ FRM) as F48.
  pose proof CX as CX0. destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  pose proof RE as RE0. unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  zkeysb. unfold L_TYPE, L_TYPEDO in *. pose proof two64_eq as TW64.
  zstep Rfd.
  zstep Rfd.
  zbr Rfd true.
  lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?l') ?Mx _) _ =>
    eapply (typedo_body (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 R' l' Mx st lf cf CX0 Hh Hfin (or_introl Hm) SI) end.
  - unfold s_regs_arm, s_fix, s_vars; icx_cbn; zkeys; split_conj; zreg.
  - exact KM0.
  - exact K.
Qed.
End FXG.
End S_Type.

Module S_StoredA.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import BaseAndClDefs.SBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition L_STORED_LOOP : Z := 87440.
Definition L_STORED_BODY : Z := 88100.
Definition L_STORED_BAD  : Z := 89404.
Definition L_COPY_MEMCPY : Z := 88212.
Definition L_COPY_DONE : Z := 88288.
Definition L_MEMCPY_RET : Z := 88240.

End FXG.
Ltac mode_consts :=
  cbv [reach codes_liveP HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in *.
Ltac mode_solve Mf tac :=
  split_conj;
  first [ right; lia_std
        | intros X; exfalso; lia_std
        | intros Hf; exfalso; destruct (Mf Hf) as [Hx _]; lia_std
        | tac ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma hold_u64 : forall h b, 0 <= b <= 40 -> 0 <= h < 2 ^ b -> 0 <= h < 18446744073709551616.
Proof.
  intros h b Hb Hh. assert (2 ^ b <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 40) with 1099511627776 in *. lia.
Qed.
Lemma shiftr_lt_pow2 : forall h b k, 0 <= k <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h k < 2 ^ (b - k).
Proof.
  intros h b k Hk Hh. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (b - k)) with b by lia. lia.
Qed.
Lemma pullbyte_bound : forall h b c, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c < 256 ->
  0 <= h + c * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros h b c Hb Hh Hc. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.
Lemma landm8 : forall b, 0 <= b -> Z.land b (-8) = b - b mod 8.
Proof.
  intros b Hb. change (-8) with (Z.lnot 7). rewrite <- Z.ldiff_land.
  change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia.
Qed.
Lemma land24 : forall b, 0 <= b < 32 -> Z.land b 24 = b - b mod 8.
Proof.
  intros b Hb. rewrite <- landm8 by lia.
  apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec.
  destruct (Z_lt_le_dec i 5) as [L|L].
  - f_equal. destruct (Z.eq_dec i 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec i 1) as [->|]; [reflexivity|].
    destruct (Z.eq_dec i 2) as [->|]; [reflexivity|]. destruct (Z.eq_dec i 3) as [->|]; [reflexivity|].
    replace i with 4 by lia. reflexivity.
  - replace (Z.testbit b i) with false; [reflexivity|]. symmetry. apply Z.bits_above_log2; [lia|].
    destruct (Z.eq_dec b 0) as [->|]; [cbn; lia|].
    apply Z.lt_le_trans with 5; [| lia]. apply Z.log2_lt_pow2; [lia|]. change (2 ^ 5) with 32. lia.
Qed.
Lemma smod64_nz : forall x, -9223372036854775808 <= x < 9223372036854775808 -> x <> 0 ->
  x mod 18446744073709551616 <> 0.
Proof. intros x Hx Hnz. lia. Qed.
Lemma low16_of_shift : forall h, 0 <= h < 18446744073709551616 ->
  Z.shiftr (Z.shiftl h 48 mod 18446744073709551616) 48 = h mod 65536.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 48) with 281474976710656. lia.
Qed.
Lemma zext32_id : forall x, 0 <= x < 4294967296 -> Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) 32 = x.
Proof. intros. apply zext32_shift. assumption. Qed.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition set_st (st : ist) (m cin cout hold bits len : Z) : ist :=
  IST m (t_last st) (t_flags st) cin cout hold bits (t_out st) (t_ret st)
      len (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma flags_not_m1 : forall cx st lf cf, sinv cx st lf cf -> t_mode st <> HEAD -> t_mode st <> BAD -> t_flags st <> -1.
Proof. intros cx st lf cf (_ & _ & _ & Mo) H1 H2 Hf. destruct (proj1 (proj2 Mo) Hf) as [[E|E] _]; congruence. Qed.

Lemma sinv_set : forall cx st lf cf m cin cout hold bits len,
  sinv cx st lf cf -> t_flags st <> -1 -> (t_mode st <? CHECK) = true ->
  (m = TYPE \/ m = STORED \/ m = COPY_ \/ m = COPY \/ m = BAD) ->
  ((m = COPY_ \/ m = COPY) -> len < 65536) ->
  t_cin st <= cin <= c_n cx -> t_cout st <= cout <= c_osz cx ->
  0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> bits <= 8 * cin -> 0 <= len < 4294967296 ->
  8 * (c_n cx - cin) + bits + (c_osz cx - cout) + (cout - t_cout st) <= Wm cx st ->
  sinv cx (set_st st m cin cout hold bits len) lf cf.
Proof.
  intros cx st lf cf m cin cout hold bits len (R & W & P & Mo) Hfl Hlt Hm Hlen Hc Ho Hb Hh Hbc Hl HW. apply Z.ltb_lt in Hlt.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin' cout' hold' bits' out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_cin t_cout t_flags] in *. icx_cbn. unfold Wm in HW. icx_cbn.
  unfold RNG in R. icx_cbn. destr_conj R.
  split; [| split; [exact W | split]].
  - unfold RNG, set_st; icx_cbn. split_conj; try assumption; try lia_std.
  - unfold PROG, set_st, Wm in *; icx_cbn. cbn [t_mode] in Hlt. mode_consts. lia_std.
  - pose proof (proj1 (proj2 Mo)) as Mf. clear Mo W P. unfold MODE, set_st; icx_cbn. mode_consts.
    mode_solve Mf ltac:(intros X; split_conj; lia_std).
Qed.

Lemma meas_set : forall cx st m cin cout hold bits len,
  8 * (c_n cx - cin) + bits + (c_osz cx - cout) < Wm cx st \/
  (8 * (c_n cx - cin) + bits + (c_osz cx - cout) <= Wm cx st /\ rank m < rank (t_mode st)) ->
  meas cx (set_st st m cin cout hold bits len) < meas cx st.
Proof.
  intros cx st m cin cout hold bits len H.
  destruct H as [H | [H1 H2]].
  - apply meas_dec_W. unfold Wm, set_st in *. destruct cx, st; icx_cbn. cbn in *. lia_std.
  - apply meas_dec_rank; [| unfold set_st; cbn; exact H2]. unfold Wm, set_st in *. destruct cx, st; icx_cbn. cbn in *. lia_std.
Qed.

Section WITH_MEMCPY.
Hypothesis MEMCPY : memcpy_spec_s.

Lemma copy_body : forall cx fin MD T M0 Rb l M st lf cf,
  ctx_ok ROMHI_S cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
  t_mode st = COPY -> t_length st < 65536 -> sinv cx st lf cf ->
  s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
  KALL cx fin MD T M0 (meas cx st) ->
  realizes R_segs (zcfg R_segs L_COPY (zupd Rb l) M MD) T.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm HL16 SI RE KM K.
  pose proof CX as CX0. pose proof SI as SI0.
  open_K K. open_kmem KM. open_std STD. destruct SAT as [Hmode SREST].
  pose proof SI as SI'. dand SI' as (RNG_ & WIN_ & PROG_ & MODE_).
  pose proof (flags_not_m1 _ _ _ _ SI0 ltac:(rewrite Hm; cbv; discriminate) ltac:(rewrite Hm; cbv; discriminate)) as Hfl.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_length t_flags] in Hm, HL16, Hfl. subst mode. icx_cbn.
  unfold RNG in RNG_. icx_cbn. cbv [N_CODES N_LENS] in RNG_. destr_conj RNG_.
  pose proof (proj1 PROG_) as PG1. pose proof (proj1 (proj2 PROG_)) as PG2. clear PROG_. unfold Wm in PG1, PG2. icx_cbn. clear WIN_ MODE_.
  unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  pose proof (hold_u64 hold bits ltac:(lia) ltac:(lia)) as Hh64.
  assert (H92 : mem_u32 R_segs M (p + 108) length) by (unfold st_rest in SREST; icx_cbn; destr_conj SREST; assumption).
  pose proof FRM as FRM'. unfold i_frame in FRM'. icx_cbn.
  dand FRM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q104 & Q96 & _ & Q72 & _).
  zkeysb. unfold L_COPY, L_COPY_MEMCPY, L_COPY_DONE, L_MEMCPY_RET, L_RELOAD, L_DISP, L_LEAVE_LD, L_SETMODE in *.
  pose proof two64_eq as TW64.
  fp_frame_from HP0.
  tstep1 Rfd.
  destruct (Z.eq_dec length 0) as [HL0 | HL0].
  {
    subst length. zbr Rfd true.
    zstep Rfd.
    zstep Rfd.
    zstep Rfd.
    pose proof (sinv_set _ _ lf cf TYPE cin cout hold bits 0 SI0 Hfl eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(cbv [COPY_ COPY TYPE]; lia)
                  ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; unfold Wm; cbn; lia)) as SI1.
    pose proof (meas_set (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST COPY last flags cin cout hold bits out ret 0 offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  TYPE cin cout hold bits 0 ltac:(right; split; [unfold Wm; cbn; lia | vm_compute; reflexivity])) as MB1.
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
      eapply (KSM R' Mx _ COPY lf cf SI1 MB1) end.
    - unfold s_regs_d0, s_fix, s_vars, set_st; icx_cbn; cbv [TYPE]; zkeys; split_conj; zreg.
    - close_std.
    - exact Hmode.
    - unfold set_st; icx_cbn. exact SREST.
    - exact SRET.
    - exact SOUT.
    - exact Hlens.
    - exact Hcodes.
    - exact HAG. }
  pose proof (smod64_nz length ltac:(lia) HL0) as Hnz.
  zbr Rfd false.
  lazymatch goal with |- realizes _ (zcfg _ _ _ ?M1 _) _ =>
  assert (JL : forall RJ,
    zget RJ kSP = u + -224 -> zget RJ kGP = K0 kGP -> zget RJ kTP = K0 kTP -> zget RJ kS0 = p ->
    zget RJ kA0 = u -> zget RJ kA1 = 0 ->
    zget RJ kS2 = n - cin -> zget RJ kS3 = ob + cout -> zget RJ kRA = osz - cout ->
    zget RJ kS11 = q + cin -> zget RJ kS7 = hold -> zget RJ kS8 = bits ->
    realizes R_segs (zcfg R_segs 93752 (zupd RJ []) M1 MD) T);
  [| assert (JM : forall RJ copy,
    zget RJ kSP = u + -224 -> zget RJ kGP = K0 kGP -> zget RJ kTP = K0 kTP -> zget RJ kS0 = p ->
    zget RJ kA0 = u -> zget RJ kA1 = 0 -> zget RJ kS6 = p + 168 -> zget RJ kS9 = 67008 ->
    zget RJ kS2 = n - cin -> zget RJ kS3 = ob + cout -> zget RJ kRA = osz - cout ->
    zget RJ kS11 = q + cin -> zget RJ kS7 = hold -> zget RJ kS8 = bits -> zget RJ kS4 = copy ->
    1 <= copy -> copy <= length -> copy <= n - cin -> copy <= osz - cout ->
    realizes R_segs (zcfg R_segs 88212 (zupd RJ []) M1 MD) T) ] end.
  {
    intros RJ. intros. zkeys.
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
      eapply (KLL R' Mx (IST COPY last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf SI0) end.
    - unfold s_regs_leave_ld; icx_cbn; zkeys; split_conj; zreg.
    - close_std.
    - split; [exact Hmode | exact SREST].
    - exact SRET.
    - exact SOUT.
    - exact Hlens.
    - exact Hcodes.
    - exact HAG. }
  {
    intros RJ copy. intros. zkeys.
    zstep Rfd. zstep Rfd.
    zsetreg copy ltac:(symmetry; apply zext32_id; lia).
    zstep Rfd. zstep Rfd. zstep Rfd.
    zstep Rfd.
    zstep Rfd.
    pose proof (mem_arr_sub R_segs 1 _ q n fin cin copy Hin ltac:(lia) ltac:(lia) ltac:(lia)) as Hsrc.
    apply mem_arr8_mem_is in Hsrc.
    lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R ?lc') ?Mx _) _ =>
      eapply (MEMCPY R lc' Mx MD T (ob + cout) (q + 1 * cin) _ copy _ Hh) end.
    - zreg. - zreg. - zreg. - zreg. - reflexivity.
    - exact Hsrc.
    - rewrite length_map, zseq_length. lia.
    - eapply mem_wr_sub; [exact Wob | lia | lia].
    - lia. - lia. - lia. - lia. - zlia.
    - intros M2 R2 HP HD HS HW E11 E3 E4 E5 E9 E10 E19 E20 E21 E22 E23 E24 E25 E26 E27 E28.
      zimps. clear HD HS Hsrc. apply mpost_mpostL1 in HP. zreattachL HP.
      zstep Rfd.
      zstep Rfd.
      zstep Rfd.
      zstep Rfd.
      tstep1 Rfd.
      zstep Rfd.
      tstep1 Rfd.
      tstep1 Rfd.
      tstep1 Rfd.
      unfold st_rest in SREST. icx_cbn.
      dand SREST as (C12 & C24 & C64 & C68 & _ & C96 & C100 & C104 & C112 & C120 & C124 & C128 & C132 & C136 & C140 & C144).
      tstep1 Rfd.
      zstep Rfd.
      zstep Rfd.
      pose proof (sinv_set _ _ lf cf COPY (cin + copy) (cout + copy) hold bits (length - copy) SI0 Hfl eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(intros _; lia)
                    ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; unfold Wm; cbn; lia)) as SI1.
      pose proof (meas_set (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                    (IST COPY last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                    COPY (cin + copy) (cout + copy) hold bits (length - copy) ltac:(left; unfold Wm; cbn; lia)) as MB1.
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
        eapply (KRL R' Mx _ lf cf SI1 MB1) end.
      + unfold s_regs_reload, set_st; icx_cbn; zkeys; split_conj; try zreg; try (intros _; zreg); try (intros C; discriminate C).
      + unfold k_mem, set_st; icx_cbn; split_conj;
          [ close_std
          | unfold st_at, st_rest; icx_cbn; split_conj; assumption
          | exact SRET | exact SOUT | exact Hlens | exact Hcodes | exact HAG ]. }
  destruct (Z_lt_dec length (n - cin)) as [C1 | C1].
  - zbr Rfd true.
    destruct (Z_lt_dec length (osz - cout)) as [C2 | C2].
    + zbr Rfd true.
      zbr Rfd true.
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JM R' length) end; first [zreg | lia].
    + zbr Rfd false.
      zstep Rfd.
      destruct (Z.eq_dec (osz - cout) 0) as [C3 | C3].
      * zbr Rfd false.
        zstep Rfd.
        lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JL R') end; first [zreg | lia].
      * zbr Rfd true.
        lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JM R' (osz - cout)) end; first [zreg | lia].
  - zbr Rfd false.
    zstep Rfd.
    destruct (Z_lt_dec (n - cin) (osz - cout)) as [C2 | C2].
    + zbr Rfd false.
      destruct (Z.eq_dec (n - cin) 0) as [C3 | C3].
      * zbr Rfd false.
        zstep Rfd.
        lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JL R') end; first [zreg | lia].
      * zbr Rfd true.
        lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JM R' (n - cin)) end; first [zreg | lia].
    + zbr Rfd true.
      zstep Rfd.
      destruct (Z.eq_dec (osz - cout) 0) as [C3 | C3].
      * zbr Rfd false.
        zstep Rfd.
        lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JL R') end; first [zreg | lia].
      * zbr Rfd true.
        lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (JM R' (osz - cout)) end; first [zreg | lia].
Qed.

Lemma copy_len_bound : forall cx st lf cf, sinv cx st lf cf -> (t_mode st = COPY_ \/ t_mode st = COPY) -> t_length st < 65536.
Proof.
  intros cx st lf cf (_ & _ & _ & Mo) Hm. unfold MODE in Mo. destr_conj Mo.
  match goal with H : t_mode st = COPY_ \/ t_mode st = COPY -> _ |- _ => exact (H Hm) end.
Qed.

Theorem arm_COPY_s : arm_stmt L_COPY COPY.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  eapply copy_body; try eassumption. apply (copy_len_bound _ _ _ _ SI). right; exact Hm.
Qed.

Theorem arm_COPY__s : arm_stmt L_COPY_ COPY_.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  pose proof CX as CX0. pose proof (copy_len_bound _ _ _ _ SI (or_introl Hm)) as HL16.
  pose proof (flags_not_m1 _ _ _ _ SI ltac:(rewrite Hm; cbv; discriminate) ltac:(rewrite Hm; cbv; discriminate)) as Hfl.
  open_kmem KM. open_std STD. destruct SAT as [Hmode SREST].
  pose proof SI as SI'. dand SI' as (RNG_ & _ & PROG_ & _).
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_length t_flags] in Hm, HL16, Hfl. subst mode. icx_cbn.
  unfold RNG in RNG_. icx_cbn. cbv [N_CODES N_LENS] in RNG_. destr_conj RNG_. pose proof (proj1 PROG_) as PG1. pose proof (proj1 (proj2 PROG_)) as PG2. clear PROG_. unfold Wm in PG1, PG2. icx_cbn.
  pose proof RE as RE0. unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  zkeysb. unfold L_COPY_, L_COPY in *. pose proof two64_eq as TW64.
  fp_frame_from HP0.
  zstep Rfd.
  tstep1 Rfd.
  pose proof (sinv_set _ _ lf cf COPY cin cout hold bits length SI Hfl eq_refl ltac:((first [solve [zkeep_section; tauto] | tauto])) ltac:(intros _; exact HL16)
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; unfold Wm; cbn; lia)) as SI1.
  pose proof (meas_set (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                (IST COPY_ last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                COPY cin cout hold bits length ltac:(right; split; [unfold Wm; cbn; lia | vm_compute; reflexivity])) as MB1.
  lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?l') ?Mx _) _ =>
    eapply (copy_body (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 R' l' Mx
              (set_st (IST COPY_ last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) COPY cin cout hold bits length)
              lf cf CX0 Hh Hfin eq_refl ltac:(cbn; exact HL16) SI1) end.
  - unfold s_regs_arm, s_fix, s_vars, set_st; icx_cbn; zkeys; split_conj; zreg.
  - unfold k_mem, set_st; icx_cbn; split_conj;
      [ close_std | split; [assumption | exact SREST] | exact SRET | exact SOUT | exact Hlens | exact Hcodes | exact HAG ].
  - eapply KALL_mono; [| exact K]. lia.
Qed.

End WITH_MEMCPY.
End FXG.
End S_StoredA.
