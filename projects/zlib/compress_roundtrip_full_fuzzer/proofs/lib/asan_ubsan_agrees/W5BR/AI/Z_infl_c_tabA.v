(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 4a289863ce978a7afe27ccf434cf2332 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import Z_infl_c_tab.

Lemma rod_lenfixA : forall m, mem_inv bsegs m -> bytes_at bsegs m ZA_LENFIX (u32s (av32 lenfix_a 512)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_LENFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_distfixA : forall m, mem_inv bsegs m -> bytes_at bsegs m ZA_DISTFIX (u32s (av32 distfix_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold ZA_DISTFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Section Segs.
Variable segs : list Segment.
Lemma u32s_read_subG : forall m A ws (i : Z) w (o n : nat) a,
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (o + n <= 4)%nat -> a = wa (A + 4 * i + Z.of_nat o) ->
  ov_read_bytes segs m a n = Some (firstn n (skipn o (le4 w))).
Proof.
  intros m A ws i w o n a Hb Hn Hi Hon ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat o) with (A + Z.of_nat (4 * Z.to_nat i + o)) by lia.
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i + o) n Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  f_equal. rewrite Eu, skipn_app, Hlu. rewrite skipn_all2 by (rewrite Hlu; lia). cbn [app].
  replace (4 * Z.to_nat i + o - 4 * Z.to_nat i)%nat with o by lia.
  rewrite skipn_app, firstn_app. rewrite length_skipn, length_le4.
  replace (n - (4 - o))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End Segs.

Lemma code_rdA : forall m L s p i (o n : nat) a,
  mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p -> (o + n <= 4)%nat ->
  a = wa (cp_addr haII L p + 4 * i + Z.of_nat o) ->
  ov_read_bytes bsegs m a n = Some (firstn n (skipn o (le4 (wz (code_at s p i))))).
Proof.
  intros m L s p i o n a MI GC HP Hi Hon ->. destruct p as [ofs| |]; cbn [cp_addr code_at ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - destruct GC as [GB _].
    apply (u32s_read_subG bsegs m (il_As L + 1384) (av32 (is_codes s) 1444) (ofs + i) _ o n); [exact GB| apply av32_nth; lia| lia| exact Hon| f_equal; lia].
  - apply (u32s_read_subG bsegs m ZA_LENFIX (av32 lenfix_a 512) i _ o n); [exact (rod_lenfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
  - apply (u32s_read_subG bsegs m ZA_DISTFIX (av32 distfix_a 32) i _ o n); [exact (rod_distfixA m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
Qed.

Lemma code_rd_bitsA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 1) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (code_bits (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_bits. apply (code_rdA m L s p i 1 1); try assumption; [lia| reflexivity]. Qed.
Lemma code_rd_opA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (code_op (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_op. apply (code_rdA m L s p i 0 1); try assumption; [lia| f_equal; cbn; lia]. Qed.
Lemma code_rd_valA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i + 2) -> ov_read_bytes bsegs m a 2 = Some (le2 (wz (code_val (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_val. apply (code_rdA m L s p i 2 2); try assumption; [lia| reflexivity]. Qed.

Section G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma zsh_lenfix : forall Σ (m : mem), ART RT Σ m -> zsh bsegs m ZA_LENFIX 256.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_LENFIX, 2048) ltac:(unfold ACC_LITS, ZA_LENFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_LENFIX 256); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| exact A1].
Qed.
Lemma zsh_distfix : forall Σ (m : mem), ART RT Σ m -> zsh bsegs m ZA_DISTFIX 16.
Proof.
  intros Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L.
  pose proof (proj1 (Forall_forall _ _) L (ZA_DISTFIX, 128) ltac:(unfold ACC_LITS, ZA_DISTFIX; cbn; repeat (first [left; reflexivity| right]))) as A1.
  cbn [fst snd] in A1. apply (zsh_of_acc m ZA_DISTFIX 16); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| exact A1].
Qed.

Lemma code_granule0 : forall Σ (m : mem) L p i (o : Z) E,
  ART RT Σ m -> In (il_As L, ZI_SIZE) (rt_live RT Σ) -> il_As L mod 8 = 0 -> cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 <= o <= 3 ->
  E = cp_addr haII L p + 4 * i + o -> ov_read_bytes bsegs m (wz (Z.shiftr E 3 + SHB)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros Σ m L p i o E HA INs HAs HP Hi Ho ->. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *.
  - apply (shz_rd RT AF Σ m (il_As L) ZI_SIZE (il_As L + 1384 + 4 * ofs + 4 * i + o)); [exact HA| exact INs| exact HAs| reflexivity| lia| reflexivity].
  - apply (shz_rdS bsegs m ZA_LENFIX 256 (ZA_LENFIX + 4 * i + o) _ (zsh_lenfix Σ m HA)); [reflexivity| unfold ZA_LENFIX; lia| unfold ZA_LENFIX; cbn; lia| reflexivity].
  - apply (shz_rdS bsegs m ZA_DISTFIX 16 (ZA_DISTFIX + 4 * i + o) _ (zsh_distfix Σ m HA)); [reflexivity| unfold ZA_DISTFIX; lia| unfold ZA_DISTFIX; cbn; lia| reflexivity].
Qed.

Lemma cp_addr_bnd : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 < il_As L ->
  0 < cp_addr haII L p /\ cp_addr haII L p + 4 * i + 4 <= Z.max (il_As L + 7160) (symaddr (Symbols.Plain.s_printf_core + 0xa20)%Z).   (* [B14] distfix's end at 1.4 (        + 128), as ASan 1.4 *)
Proof.
  intros L p i HP Hi HA. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok haII ii_lenfix ii_distfix] in *; unfold ZA_LENFIX, ZA_DISTFIX in *; lia.
Qed.

End G.

Ltac ma_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

Definition code_lo (v : Z) : Z := code_op v + 256 * code_bits v.
Definition code_w (v : Z) : Z := code_lo v + 65536 * code_val v.

Lemma land255_mod : forall a, Z.land a 255 = a mod 256.
Proof. intros a. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma code_op_eq : forall v, code_op v = v mod 256.
Proof. intros v. unfold code_op. apply land255_mod. Qed.
Lemma code_bits_eq : forall v, code_bits v = (v / 256) mod 256.
Proof. intros v. unfold code_bits. rewrite land255_mod, Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma code_lo_range : forall v, 0 <= code_lo v < 65536.
Proof. intros v. unfold code_lo. pose proof (code_op_range v). pose proof (code_bits_range v). lia. Qed.
Lemma code_w_range : forall v, 0 <= code_w v < 4294967296.
Proof. intros v. unfold code_w. pose proof (code_lo_range v). pose proof (code_val_range v). lia. Qed.

Lemma code_lo_eq : forall v, code_lo v = v mod 65536.
Proof.
  intros v. unfold code_lo. rewrite code_op_eq, code_bits_eq.
  Z.div_mod_to_equations. lia.
Qed.

Lemma le4_code_lo : forall v, firstn 2 (skipn 0 (le4 (wz v))) = le2 (wz (code_lo v)).
Proof.
  intros v. rewrite code_lo_eq. unfold le4, le2. cbn [Z_to_le_bytes firstn skipn]. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite ?Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  f_equal; [|f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
    Z.div_mod_to_equations; lia.
Qed.

Lemma code_rd_loA : forall m L s p i a, mem_inv bsegs m -> icodes bsegs m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr haII L p + 4 * i) -> ov_read_bytes bsegs m a 2 = Some (le2 (wz (code_lo (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_lo. apply (code_rdA m L s p i 0 2); try assumption; try lia. f_equal; cbn; lia. Qed.

Lemma code_w_or : forall v, Z.lor (code_val v ≪ 16) (code_lo v) = code_w v.
Proof.
  intros v. pose proof (code_lo_range v) as R. pose proof (code_val_range v) as RV. unfold code_w.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite lor_hi_lo by (try lia; change (2^16) with 65536; lia). change (2^16) with 65536. lia.
Qed.
Lemma code_w_sh8 : forall v, code_w v ≫ 8 = code_bits v + 256 * code_val v.
Proof.
  intros v. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_op : forall v, Z.land (code_w v) 255 = code_op v.
Proof.
  intros v. rewrite land255_mod. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_val : forall v, code_w v ≫ 16 = code_val v.
Proof.
  intros v. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. unfold code_w, code_lo.
  pose proof (code_op_range v). pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.

Lemma land_lo8 : forall x msk, 0 <= msk < 256 -> Z.land x msk = Z.land (x mod 256) msk.
Proof.
  intros x msk Hm. rewrite <- land255_mod. rewrite <- Z.land_assoc. f_equal.
  rewrite Z.land_comm. rewrite land255_mod. symmetry. apply Z.mod_small. lia.
Qed.
Lemma code_w_sh8_land : forall v msk, 0 <= msk < 256 -> Z.land (code_w v ≫ 8) msk = Z.land (code_bits v) msk.
Proof.
  intros v msk Hm. rewrite (land_lo8 _ msk Hm). rewrite code_w_sh8. f_equal.
  pose proof (code_bits_range v). pose proof (code_val_range v). Z.div_mod_to_equations. lia.
Qed.
Lemma code_w_bits : forall v, Z.land (code_w v ≫ 8) 255 = code_bits v.
Proof. intros v. rewrite code_w_sh8_land by lia. rewrite land255_mod. apply Z.mod_small. apply code_bits_range. Qed.

Lemma byte_lt64_land192 : forall b, 0 <= b < 64 -> Z.land b 192 = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 192 =? 0) (seq 0 64) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.
Lemma byte_lt32_land224 : forall b, 0 <= b < 32 -> Z.land b 224 = 0.
Proof.
  intros b Hb.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 224 =? 0) (seq 0 32) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. apply Z.eqb_eq in H. exact H.
Qed.
Lemma land31_small : forall b, 0 <= b < 32 -> Z.land b 31 = b.
Proof. intros b Hb. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma code_w_g192 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 192 = 0.
Proof. intros v H. rewrite code_w_sh8_land by lia. apply byte_lt64_land192. pose proof (code_bits_range v). lia. Qed.
Lemma code_w_g31 : forall v, code_bits v < 32 -> Z.land (code_w v ≫ 8) 31 = code_bits v.
Proof. intros v H. rewrite code_w_sh8_land by lia. apply land31_small. pose proof (code_bits_range v). lia. Qed.
Lemma code_w_g63 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 63 = code_bits v.
Proof. intros v H. rewrite code_w_sh8_land by lia. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. apply Z.mod_small. pose proof (code_bits_range v). lia. Qed.

Lemma code_w_ge000 : forall v, code_bits v < 32 -> Z.land (code_w v) 57344 = 0.
Proof.
  intros v H. pose proof (code_w_range v) as R.
  assert (LO : Z.land (Z.land (code_w v) 57344) 255 = 0).
  { rewrite <- Z.land_assoc. change (Z.land 57344 255) with 0. apply Z.land_0_r. }
  assert (HI : (Z.land (code_w v) 57344) ≫ 8 = 0).
  { rewrite Z.shiftr_land. change (57344 ≫ 8) with 224. rewrite code_w_sh8_land by lia. apply byte_lt32_land224. pose proof (code_bits_range v). lia. }
  assert (NN : 0 <= Z.land (code_w v) 57344) by (apply Z.land_nonneg; lia).
  rewrite land255_mod in LO. rewrite Z.shiftr_div_pow2 in HI by lia. change (2^8) with 256 in HI.
  Z.div_mod_to_equations. lia.
Qed.

Lemma code_w_or_step : forall v,
  Z.lor (Z.land (Z.land (code_val v) 18446744073709551615 ≪ 16) 18446744073709551615) (Z.land (code_lo v) 18446744073709551615) = code_w v.
Proof.
  intros v. pose proof (code_val_range v) as RV. pose proof (code_lo_range v) as RL.
  rewrite (land_ones64 (code_val v)) by lia. rewrite (land_ones64 (code_lo v)) by lia.
  rewrite (land_ones64 (code_val v ≪ 16)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2^16) with 65536; lia).
  apply code_w_or.
Qed.

Lemma ddrop_facts' : forall r n, 0 <= n <= ir_bits r -> ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 ->
  ir_in (ddrop r n) = ir_in r /\ ir_out (ddrop r n) = ir_out r /\ ir_ret (ddrop r n) = ir_ret r /\ ir_put (ddrop r n) = ir_put r
  /\ ir_left (ddrop r n) = ir_left r /\ ir_bits (ddrop r n) = ir_bits r - n /\ 0 <= ir_hold (ddrop r n) < 2^64
  /\ ir_have (ddrop r n) = ir_have r /\ ir_next (ddrop r n) = ir_next r.
Proof.
  intros r n Hn Hb Hh. unfold ddrop. destruct r; cbn in *. rewrite wrap32_id by lia.
  pose proof (shiftr_le ir_hold n ltac:(lia) ltac:(lia)). repeat split; try reflexivity; lia.
Qed.

Lemma shl32_shr29 : forall h, 0 <= h < 4294967296 -> Z.land (h ≪ 32) 18446744073709551615 ≫ 29 = 8 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. rewrite land_ones64 by (change (2^32) with 4294967296; lia).
  change (2^32) with (8 * 2^29). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma shl32_shr32 : forall h, 0 <= h < 4294967296 -> (h ≪ 32) ≫ 32 = h.
Proof. intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. apply Z.div_mul. lia. Qed.

Lemma code_w_land15 : forall v, Z.land (code_w v) 15 = Z.land (code_op v) 15.
Proof. intros v. rewrite (land_lo8 (code_w v) 15) by lia. rewrite <- land255_mod, code_w_op. reflexivity. Qed.
Lemma land15_small : forall b, 0 <= b < 16 -> Z.land b 15 = b.
Proof. intros b Hb. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma addw_land64 : forall a b, - 2^31 <= a + b < 2^31 -> bv_swrap 32 (Z.land a 18446744073709551615 + b) = a + b.
Proof.
  intros a b H. rewrite (bv_swrap32_eqm _ (a + b)); [apply bv_swrap32_id; lia|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq a (2^64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64) + b - (a + b)) with ((- (2^32 * (a / 2^64))) * 2^32) by lia.
  apply Z_mod_mult.
Qed.
Lemma subw_land64 : forall a b, - 2^31 <= a - b < 2^31 -> bv_swrap 32 (a - Z.land b 18446744073709551615) = a - b.
Proof.
  intros a b H. rewrite (bv_swrap32_eqm _ (a - b)); [apply bv_swrap32_id; lia|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (Z.mod_eq b (2^64)) by lia.
  replace (a - (b - 2 ^ 64 * (b / 2 ^ 64)) - (a - b)) with ((2^32 * (b / 2^64)) * 2^32) by lia.
  apply Z_mod_mult.
Qed.

Lemma le4_swrap32_r : forall x, le4 (wz x) = le4 (wz (swrap32 x)).
Proof.
  intros x. apply le4_wz_mod. rewrite Z_to_bv_unsigned. unfold swrap32, two31. rewrite wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.
