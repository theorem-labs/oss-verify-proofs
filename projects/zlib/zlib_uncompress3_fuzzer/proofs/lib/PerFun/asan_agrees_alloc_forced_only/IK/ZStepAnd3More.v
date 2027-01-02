(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/TSet.v, SHA-256
   f7014186c50f1f4d794892518fddc6c4d5980ff9a2569bf62f0ff243a4b1fbfd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZStep.v, SHA-256
   2459317295eb7bc3b31cab2f04360f0c1219771b72f7518d199d472d8727f07c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZMem.v, SHA-256
   f1af9b66af9650a25aab7ad3ecccab0ecaffde5ef2b86d01f30dd392364a9a68 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZRegKeys.v, SHA-256
   6a4f083181fc9911ea19d20129f6f847e21fa8ca316ec18cfc2f839dbd5b4e4c; 4 files joined in one, each a module with its old
   name; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZStepAnd3More.v, SHA-256
   c1d61fa6239162dc8a3b26f2b93d9b4b4bb6a5df6dd5d8e6f0645f3fdb05a2ad; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them ZStepAnd3More.<module>: TSet, ZStep, ZMem,
   ZRegKeys. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith Strings.String Strings.Ascii.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.Fs LinuxProcessSem.MemImageType
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.State LinuxProcessSem.Run EquivalenceDefinition.Equivalence
  LinuxProcessSem.StackLayout LinuxProcessSem.Monad LinuxProcessSem.Specs Riscv.Prelude Riscv.Instr Riscv.Decode
  Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files
  PropExec WalkBasicsAndTraceLemmas_SeqExec StoreOkAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require MstepsGrows.

Module TSet.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
  Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import ListNotations.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition TSet : Type := config -> Prop.

Definition realizes (segs : list Segment) (c : config) (Q : TSet) : Prop :=
  exists ms', msteps segs (cfg_ms c) ms' /\ Q (mkCfg ms' (cfg_model c)).

Lemma rz_step : forall segs ms model ms' T,
  m_halted model = None ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = RiscvSemantics.MachineOk ms' ->
  realizes segs (mkCfg ms' model) T ->
  realizes segs (mkCfg ms model) T.
Proof.
  intros segs ms model ms' T Hh Hsvc Hstep (ms'' & Hrun & HQ). cbn [cfg_ms cfg_model] in *.
  exists ms''. split; [| exact HQ].
  eapply mst_step; [exact Hsvc | exact Hstep | exact Hrun].
Qed.

Lemma rz_now : forall segs ms model (Q : TSet),
  Q (mkCfg ms model) -> realizes segs (mkCfg ms model) Q.
Proof. intros segs ms model Q H. exists ms. split; [apply mst_refl | exact H]. Qed.

End FXG.
End TSet.

Module ZStep.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Export TSet.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.


Definition w64 (z : Z) : word := Z_to_bv 64 z.
End FXG.
Abbreviation two64 := 18446744073709551616%Z.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma two64_eq : two64 = 2 ^ 64. Proof. reflexivity. Qed.

Lemma w64_unsigned : forall z, bv_unsigned (w64 z) = z mod two64.
Proof. intros z. unfold w64. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Lemma w64_signed : forall z, bv_signed (w64 z) = bv_swrap 64 z.
Proof. intros z. unfold w64. rewrite Z_to_bv_signed. reflexivity. Qed.

Lemma w64_eq : forall a b, a mod two64 = b mod two64 -> w64 a = w64 b.
Proof. intros a b H. apply bv_eq. rewrite !w64_unsigned. exact H. Qed.

Lemma w64_mod : forall a, w64 (a mod two64) = w64 a.
Proof. intros. apply w64_eq. rewrite two64_eq. apply Z.mod_mod. lia. Qed.

Lemma w64_of_word : forall x : word, w64 (bv_unsigned x) = x.
Proof. intros x. unfold w64. apply Z_to_bv_bv_unsigned. Qed.

Lemma mod_small_u64 : forall z, 0 <= z < two64 -> z mod two64 = z.
Proof. intros. apply Z.mod_small. lia. Qed.


Fixpoint zden (t : tree Z) : tree word :=
  match t with
  | TEmpty => TEmpty
  | TNode l v r => TNode (zden l) (match v with Some e => Some (w64 e) | None => None end) (zden r)
  end.

Definition zget (R : tree Z) (k : positive) : Z :=
  match tget k R with Some e => e | None => 0 end.

Definition zset (R : tree Z) (k : positive) (e : Z) : tree Z := tset k e R.

Definition zrd (R : tree Z) (r : reg) : Z :=
  if is_x0 r then 0 else zget R (bv_key r).

Lemma tget_zden : forall k R,
  tget k (zden R) = match tget k R with Some e => Some (w64 e) | None => None end.
Proof.
  induction k as [k IH|k IH|]; intros [|l v r]; cbn; auto.
Qed.

Lemma tset_zden : forall k e R, tset k (w64 e) (zden R) = zden (tset k e R).
Proof.
  induction k as [k IH|k IH|]; intros e [|l v r]; cbn; rewrite ?IH; auto;
  try reflexivity.
  - f_equal. specialize (IH e TEmpty). cbn in IH. exact IH.
  - f_equal. specialize (IH e TEmpty). cbn in IH. exact IH.
Qed.

Lemma reg_get_zden : forall R (r : reg), reg_get (zden R) r = w64 (zget R (bv_key r)).
Proof.
  intros R r. unfold reg_get, bvmap_get, zget. rewrite tget_zden.
  destruct (tget (bv_key r) R); reflexivity.
Qed.

Lemma getr_zden : forall R (r : reg), getr (zden R) r = w64 (zrd R r).
Proof.
  intros R r. unfold getr, zrd. rewrite bv_eqb0_is_x0.
  destruct (is_x0 r); [reflexivity|]. apply reg_get_zden.
Qed.

Lemma regupd_zden : forall R (r : reg) e,
  regupd (zden R) r (w64 e) = zden (zset R (bv_key r) e).
Proof. intros. unfold regupd, bvmap_set, zset. apply tset_zden. Qed.

Lemma wb_zden : forall R (rd : reg) e,
  (if bv_eqb rd 0 then zden R else regupd (zden R) rd (w64 e))
  = zden (if is_x0 rd then R else zset R (bv_key rd) e).
Proof.
  intros R rd e. rewrite bv_eqb0_is_x0. destruct (is_x0 rd); [reflexivity|].
  apply regupd_zden.
Qed.


Definition zst (segs : list Segment) (pc : Z) (R : tree Z) (M : word -> option byte)
  : machine_state := mkst (zden R) (w64 pc) M (seg_rom segs).

Definition zcfg segs pc R M (MD : Model) : config := mkCfg (zst segs pc R M) MD.


Definition zalu (op : aluop) (a b : Z) : Z :=
  match op with
  | ALU_ADD => a + b
  | ALU_SUB => a - b
  | ALU_SLL => Z.shiftl a (b mod 64)
  | ALU_SLT => Z.b2z (bv_swrap 64 a <? bv_swrap 64 b)
  | ALU_SLTU => Z.b2z (a mod two64 <? b mod two64)
  | ALU_XOR => Z.lxor a b
  | ALU_SRL => Z.shiftr (a mod two64) (b mod 64)
  | ALU_SRA => Z.shiftr (bv_swrap 64 a) (b mod 64)
  | ALU_OR => Z.lor a b
  | ALU_AND => Z.land a b
  end.

End FXG.
Abbreviation two32 := 4294967296%Z.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition zalu32u (op : aluop) (a b : Z) : Z :=
  match op with
  | ALU_ADD => a + b
  | ALU_SUB => a - b
  | ALU_SLL => Z.shiftl a (b mod 32)
  | ALU_SLT => Z.b2z (bv_swrap 32 a <? bv_swrap 32 b)
  | ALU_SLTU => Z.b2z (a mod two32 <? b mod two32)
  | ALU_XOR => Z.lxor a b
  | ALU_SRL => Z.shiftr (a mod two32) (b mod 32)
  | ALU_SRA => Z.shiftr (bv_swrap 32 a) (b mod 32)
  | ALU_OR => Z.lor a b
  | ALU_AND => Z.land a b
  end.
Definition zalu32 (op : aluop) (a b : Z) : Z := bv_swrap 32 (zalu32u op a b).

Definition zcond (c : branch_cond) (a b : Z) : bool :=
  match c with
  | BC_EQ => a mod two64 =? b mod two64
  | BC_NE => negb (a mod two64 =? b mod two64)
  | BC_LT => bv_swrap 64 a <? bv_swrap 64 b
  | BC_GE => negb (bv_swrap 64 a <? bv_swrap 64 b)
  | BC_LTU => a mod two64 <? b mod two64
  | BC_GEU => negb (a mod two64 <? b mod two64)
  end.

Definition zmul (op : mulop) (a b : Z) : Z :=
  match op with
  | M_MUL => a * b
  | M_MULHU => (a mod two64) * (b mod two64) / two64
  | _ => bv_unsigned (mul_div op (w64 a) (w64 b))
  end.

Definition zmul32 (op : mulop) (a b : Z) : Z :=
  match op with
  | M_MUL => bv_swrap 32 (a * b)
  | _ => bv_signed (mul_div op (low32 (w64 a)) (low32 (w64 b)))
  end.


Lemma land_ones_low : forall k n, 0 <= n -> 0 <= k < 2 ^ n -> Z.land k (Z.ones n) = k.
Proof. intros. rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

End FXG.
Ltac bits64 :=
  apply Z.bits_inj'; intros n Hn;
  rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec, ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec;
  repeat match goal with |- context [Z.testbit ?x n] => destruct (Z.testbit x n) end;
  reflexivity.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma land_mod_two64 : forall a b,
  Z.land (a mod two64) (b mod two64) = (Z.land a b) mod two64.
Proof. intros a b. rewrite two64_eq, <- !Z.land_ones by lia. bits64. Qed.

Lemma lor_mod_two64 : forall a b,
  Z.lor (a mod two64) (b mod two64) = (Z.lor a b) mod two64.
Proof. intros a b. rewrite two64_eq, <- !Z.land_ones by lia. bits64. Qed.

Lemma lxor_mod_two64 : forall a b,
  Z.lxor (a mod two64) (b mod two64) = (Z.lxor a b) mod two64.
Proof. intros a b. rewrite two64_eq, <- !Z.land_ones by lia. bits64. Qed.

Lemma land_small_r : forall b k, 0 <= k < two64 -> Z.land (b mod two64) k = Z.land b k.
Proof.
  intros b k Hk. rewrite two64_eq, <- Z.land_ones by lia.
  rewrite <- (land_ones_low k 64) at 1 by lia.
  rewrite <- (land_ones_low k 64) at 2 by lia.
  bits64.
Qed.

Lemma shiftl_mod_two64 : forall a k, 0 <= k ->
  (Z.shiftl (a mod two64) k) mod two64 = (Z.shiftl a k) mod two64.
Proof.
  intros a k Hk. rewrite !Z.shiftl_mul_pow2 by lia. rewrite two64_eq.
  rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.


Lemma b2z_if : forall b : bool, (if b then Z_to_bv 64 1 else Z_to_bv 64 0) = w64 (Z.b2z b).
Proof. intros [|]; reflexivity. Qed.

Lemma mask63 : forall b, Z.land (b mod two64) (bv_unsigned (Z_to_bv 64 63)) = b mod 64.
Proof.
  intros b. rewrite Z_to_bv_unsigned. change (bv_wrap 64 63) with (Z.ones 6).
  rewrite land_small_r by (cbv; split; [discriminate|reflexivity]).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma shiftr_u64_bound : forall a k, 0 <= k -> 0 <= (a mod two64) ≫ k < two64.
Proof.
  intros a k Hk.
  pose proof (Z.mod_pos_bound a two64 ltac:(rewrite two64_eq; lia)) as Ha.
  split; [apply Z.shiftr_nonneg; lia|].
  rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia|].
  pose proof (Z.pow_pos_nonneg 2 k). nia.
Qed.

Lemma zalu_add : forall a b, alu64 ALU_ADD (w64 a) (w64 b) = w64 (a + b).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_add_unsigned, !w64_unsigned.
  change (bv_wrap 64 ?x) with (x mod two64). rewrite two64_eq, <- Zplus_mod. reflexivity.
Qed.

Lemma zalu_sub : forall a b, alu64 ALU_SUB (w64 a) (w64 b) = w64 (a - b).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_sub_unsigned, !w64_unsigned.
  change (bv_wrap 64 ?x) with (x mod two64). rewrite two64_eq, <- Zminus_mod. reflexivity.
Qed.

Lemma zalu_sll : forall a b, alu64 ALU_SLL (w64 a) (w64 b) = w64 (Z.shiftl a (b mod 64)).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_shiftl_unsigned, bv_and_unsigned, !w64_unsigned.
  change (bv_wrap 64 ?x) with (x mod two64). rewrite mask63.
  apply shiftl_mod_two64. apply Z.mod_pos_bound. lia.
Qed.

Lemma zalu_srl : forall a b, alu64 ALU_SRL (w64 a) (w64 b) = w64 (Z.shiftr (a mod two64) (b mod 64)).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_shiftr_unsigned, bv_and_unsigned, !w64_unsigned.
  rewrite mask63. symmetry. apply Z.mod_small. apply shiftr_u64_bound.
  apply Z.mod_pos_bound. lia.
Qed.

Lemma zalu_sra : forall a b, alu64 ALU_SRA (w64 a) (w64 b) = w64 (Z.shiftr (bv_swrap 64 a) (b mod 64)).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_ashiftr_unsigned, bv_and_unsigned, !w64_unsigned, w64_signed.
  change (bv_wrap 64 ?x) with (x mod two64). rewrite mask63. reflexivity.
Qed.

Lemma zalu_and : forall a b, alu64 ALU_AND (w64 a) (w64 b) = w64 (Z.land a b).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_and_unsigned, !w64_unsigned. apply land_mod_two64.
Qed.

Lemma zalu_or : forall a b, alu64 ALU_OR (w64 a) (w64 b) = w64 (Z.lor a b).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_or_unsigned, !w64_unsigned. apply lor_mod_two64.
Qed.

Lemma zalu_xor : forall a b, alu64 ALU_XOR (w64 a) (w64 b) = w64 (Z.lxor a b).
Proof.
  intros. apply bv_eq. cbn [alu64 alu]. rewrite bv_xor_unsigned, !w64_unsigned. apply lxor_mod_two64.
Qed.

Lemma zalu_slt : forall a b, alu64 ALU_SLT (w64 a) (w64 b) = w64 (Z.b2z (bv_swrap 64 a <? bv_swrap 64 b)).
Proof.
  intros. cbn [alu64 alu]. unfold bv_lts. rewrite !w64_signed. apply b2z_if.
Qed.

Lemma zalu_sltu : forall a b, alu64 ALU_SLTU (w64 a) (w64 b) = w64 (Z.b2z (a mod two64 <? b mod two64)).
Proof.
  intros. cbn [alu64 alu]. unfold bv_ltu. rewrite !w64_unsigned. apply b2z_if.
Qed.

Lemma zalu_ok : forall op a b, alu64 op (w64 a) (w64 b) = w64 (zalu op a b).
Proof.
  intros op a b. destruct op; cbn [zalu].
  - apply zalu_add. - apply zalu_sub. - apply zalu_sll. - apply zalu_slt. - apply zalu_sltu.
  - apply zalu_xor. - apply zalu_srl. - apply zalu_sra. - apply zalu_or. - apply zalu_and.
Qed.

Lemma zcond_ok : forall c a b, branch_taken c (w64 a) (w64 b) = zcond c a b.
Proof.
  intros c a b. unfold branch_taken, bv_eqb, bv_lts, bv_ltu.
  destruct c; cbn [zcond]; rewrite ?w64_unsigned, ?w64_signed; reflexivity.
Qed.

Lemma two32_eq : two32 = 2 ^ 32. Proof. reflexivity. Qed.

Lemma low32_w64 : forall a, bv_unsigned (low32 (w64 a)) = a mod two32.
Proof.
  intros a. unfold low32. rewrite bv_extract_0_unsigned, w64_unsigned.
  change (bv_wrap 32 ?x) with (x mod two32). rewrite two64_eq, two32_eq.
  symmetry. apply Znumtheory.Zmod_div_mod; try lia.
  exists (2^32). reflexivity.
Qed.

Lemma low32_w64_signed : forall a, bv_signed (low32 (w64 a)) = bv_swrap 32 a.
Proof.
  intros a. unfold bv_signed. rewrite low32_w64.
  change (a mod two32) with (bv_wrap 32 a). apply bv_swrap_wrap.
Qed.

Lemma sext64_32 : forall v : bv 32, sext 64 v = w64 (bv_swrap 32 (bv_unsigned v)).
Proof. intros. reflexivity. Qed.

Lemma swrap32_mod32 : forall x, bv_swrap 32 (x mod two32) = bv_swrap 32 x.
Proof. intros. change (x mod two32) with (bv_wrap 32 x). apply bv_swrap_wrap. Qed.

Lemma mask31 : forall b, Z.land (b mod two32) (bv_unsigned (Z_to_bv 32 31)) = b mod 32.
Proof.
  intros b. rewrite Z_to_bv_unsigned. change (bv_wrap 32 31) with (Z.ones 5).
  rewrite two32_eq, <- Z.land_ones by lia.
  rewrite <- Z.land_assoc.
  assert (H5 : Z.land (Z.ones 32) (Z.ones 5) = Z.ones 5) by reflexivity.
  rewrite H5. apply Z.land_ones. lia.
Qed.

End FXG.
Local Ltac a32 lem :=
  intros; cbn [alu32 alu]; rewrite lem, ?bv_and_unsigned, !low32_w64, ?mask31;
  change (bv_wrap 32 ?x) with (x mod two32).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma alu32u_add : forall a b, bv_unsigned (alu32 ALU_ADD (low32 (w64 a)) (low32 (w64 b))) = (a + b) mod two32.
Proof. a32 (@bv_add_unsigned 32). rewrite two32_eq, <- Zplus_mod. reflexivity. Qed.

Lemma alu32u_sub : forall a b, bv_unsigned (alu32 ALU_SUB (low32 (w64 a)) (low32 (w64 b))) = (a - b) mod two32.
Proof. a32 (@bv_sub_unsigned 32). rewrite two32_eq, <- Zminus_mod. reflexivity. Qed.

Lemma alu32u_sll : forall a b, bv_unsigned (alu32 ALU_SLL (low32 (w64 a)) (low32 (w64 b))) = (Z.shiftl a (b mod 32)) mod two32.
Proof.
  a32 (@bv_shiftl_unsigned 32).
  rewrite !Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
  rewrite two32_eq. apply Z.mul_mod_idemp_l. lia.
Qed.

Lemma alu32u_srl : forall a b, bv_unsigned (alu32 ALU_SRL (low32 (w64 a)) (low32 (w64 b))) = Z.shiftr (a mod two32) (b mod 32).
Proof. a32 (@bv_shiftr_unsigned 32). reflexivity. Qed.

Lemma alu32u_sra : forall a b, bv_unsigned (alu32 ALU_SRA (low32 (w64 a)) (low32 (w64 b))) = (Z.shiftr (bv_swrap 32 a) (b mod 32)) mod two32.
Proof. a32 (@bv_ashiftr_unsigned 32). rewrite low32_w64_signed. reflexivity. Qed.

Lemma alu32u_and : forall a b, bv_unsigned (alu32 ALU_AND (low32 (w64 a)) (low32 (w64 b))) = (Z.land a b) mod two32.
Proof. a32 (@bv_and_unsigned 32). rewrite two32_eq, <- !Z.land_ones by lia. bits64. Qed.

Lemma alu32u_or : forall a b, bv_unsigned (alu32 ALU_OR (low32 (w64 a)) (low32 (w64 b))) = (Z.lor a b) mod two32.
Proof. a32 (@bv_or_unsigned 32). rewrite two32_eq, <- !Z.land_ones by lia. bits64. Qed.

Lemma alu32u_xor : forall a b, bv_unsigned (alu32 ALU_XOR (low32 (w64 a)) (low32 (w64 b))) = (Z.lxor a b) mod two32.
Proof. a32 (@bv_xor_unsigned 32). rewrite two32_eq, <- !Z.land_ones by lia. bits64. Qed.

Lemma b2z_if32 : forall b : bool, bv_unsigned (if b then Z_to_bv 32 1 else Z_to_bv 32 0) = Z.b2z b.
Proof. intros [|]; reflexivity. Qed.

Lemma alu32u_slt : forall a b, bv_unsigned (alu32 ALU_SLT (low32 (w64 a)) (low32 (w64 b))) = Z.b2z (bv_swrap 32 a <? bv_swrap 32 b).
Proof. intros. cbn [alu32 alu]. unfold bv_lts. rewrite !low32_w64_signed. apply b2z_if32. Qed.

Lemma alu32u_sltu : forall a b, bv_unsigned (alu32 ALU_SLTU (low32 (w64 a)) (low32 (w64 b))) = Z.b2z (a mod two32 <? b mod two32).
Proof. intros. cbn [alu32 alu]. unfold bv_ltu. rewrite !low32_w64. apply b2z_if32. Qed.

Lemma zalu32_ok : forall op a b,
  sext 64 (alu32 op (low32 (w64 a)) (low32 (w64 b))) = w64 (zalu32 op a b).
Proof.
  intros op a b. rewrite sext64_32. unfold zalu32. f_equal.
  destruct op; cbn [zalu32u].
  - rewrite alu32u_add. apply swrap32_mod32.
  - rewrite alu32u_sub. apply swrap32_mod32.
  - rewrite alu32u_sll. apply swrap32_mod32.
  - rewrite alu32u_slt. reflexivity.
  - rewrite alu32u_sltu. reflexivity.
  - rewrite alu32u_xor. apply swrap32_mod32.
  - rewrite alu32u_srl. reflexivity.
  - rewrite alu32u_sra. apply swrap32_mod32.
  - rewrite alu32u_or. apply swrap32_mod32.
  - rewrite alu32u_and. apply swrap32_mod32.
Qed.

Lemma zmul_ok : forall op a b, mul_div op (w64 a) (w64 b) = w64 (zmul op a b).
Proof.
  intros op a b. destruct op; cbn [zmul]; try (symmetry; apply w64_of_word).
  - apply bv_eq. unfold mul_div. rewrite bv_mul_unsigned, !w64_unsigned.
    change (bv_wrap 64 ?x) with (x mod two64). rewrite two64_eq, <- Zmult_mod. reflexivity.
  - apply bv_eq. unfold mul_div, bv_mulhuu. rewrite Z_to_bv_unsigned, !w64_unsigned.
    change (bv_wrap 64 ?x) with (x mod two64). rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zmul32_ok : forall op a b,
  sext 64 (mul_div op (low32 (w64 a)) (low32 (w64 b))) = w64 (zmul32 op a b).
Proof.
  intros op a b. rewrite sext64_32. destruct op; cbn [zmul32]; try reflexivity.
  f_equal. unfold mul_div. rewrite bv_mul_unsigned, !low32_w64.
  change (bv_wrap 32 ?x) with (x mod two32). rewrite two32_eq, <- Zmult_mod.
  apply swrap32_mod32.
Qed.


Section Rules.
Variable segs : list Segment.

Lemma w64_pc4 : forall pc, v_addi (w64 pc) 4 = w64 (pc + 4).
Proof. intros. unfold v_addi. apply w64_eq. rewrite w64_unsigned, two64_eq. apply Zplus_mod_idemp_l. Qed.

Lemma zx_raw : forall pc R M MD T R' pc' M',
  m_halted MD = None ->
  RiscvSemantics.step segs (zst segs pc R M) = MachineOk (mkst (zden R') (w64 pc') M' (seg_rom segs)) ->
  realizes segs (zcfg segs pc' R' M' MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros pc R M MD T R' pc' M' Hh Hs Hk.
  eapply rz_step; [exact Hh | reflexivity | exact Hs | exact Hk].
Qed.


Lemma zx_opimm : forall pc R M MD T w op rd rs (imm : bv 12),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm op rd rs imm, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zalu op (zrd R rs) (bv_signed imm))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs imm F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_opimm_gen by eassumption.
  rewrite getr_zden. change (sext 64 imm) with (w64 (bv_signed imm)).
  rewrite zalu_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zext64_6 : forall (sh : bv 6), zext 64 sh = w64 (bv_unsigned sh).
Proof. reflexivity. Qed.
Lemma zext32_5 : forall (sh : bv 5), zext 32 sh = low32 (w64 (bv_unsigned sh)).
Proof.
  intros sh. apply bv_eq. unfold zext. rewrite bv_zero_extend_unsigned', low32_w64. reflexivity.
Qed.
Lemma sext32_12 : forall (imm : bv 12), sext 32 imm = low32 (w64 (bv_signed imm)).
Proof.
  intros imm. apply bv_eq. unfold sext. rewrite bv_sign_extend_unsigned, low32_w64. reflexivity.
Qed.

Lemma zx_shiftimm : forall pc R M MD T w op rd rs (sh : bv 6),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm op rd rs sh, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zalu op (zrd R rs) (bv_unsigned sh))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs sh F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_shiftimm_gen by eassumption.
  rewrite getr_zden, zext64_6, zalu_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_op : forall pc R M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Op op rd rs1 rs2, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zalu op (zrd R rs1) (zrd R rs2))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs1 rs2 F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_op_gen by eassumption.
  rewrite !getr_zden, zalu_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_opimm32 : forall pc R M MD T w rd rs (imm : bv 12),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm32 rd rs imm, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zalu32 ALU_ADD (zrd R rs) (bv_signed imm))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_opimm32_gen by eassumption.
  rewrite getr_zden, sext32_12, zalu32_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_shiftimm32 : forall pc R M MD T w op rd rs (sh : bv 5),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 op rd rs sh, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zalu32 op (zrd R rs) (bv_unsigned sh))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs sh F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_shiftimm32_gen by eassumption.
  rewrite getr_zden, zext32_5, zalu32_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_op32 : forall pc R M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 op rd rs1 rs2, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zalu32 op (zrd R rs1) (zrd R rs2))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs1 rs2 F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_op32_gen by eassumption.
  rewrite !getr_zden, zalu32_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_mul : forall pc R M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul op rd rs1 rs2, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zmul op (zrd R rs1) (zrd R rs2))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs1 rs2 F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_mul_gen by eassumption.
  rewrite !getr_zden, zmul_ok, wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_mul32 : forall pc R M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 op rd rs1 rs2, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (zmul32 op (zrd R rs1) (zrd R rs2))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w op rd rs1 rs2 F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_mul32_gen by eassumption.
  rewrite !getr_zden, zmul32_ok, wb_zden, w64_pc4. reflexivity.
Qed.


Lemma zx_lui : forall pc R M MD T w rd (imm : bv 20),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Lui rd imm, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (Z.shiftl (bv_signed imm) 12)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd imm F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_lui by eassumption.
  change (v_lui ?z) with (w64 z).
  rewrite wb_zden, w64_pc4. reflexivity.
Qed.

Lemma zx_auipc : forall pc R M MD T w rd (imm : bv 20),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Auipc rd imm, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (pc + Z.shiftl (bv_signed imm) 12)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd imm F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_auipc by eassumption.
  replace (v_auipc (w64 pc) (Z.shiftl (bv_signed imm) 12)) with (w64 (pc + Z.shiftl (bv_signed imm) 12)).
  2:{ unfold v_auipc. apply w64_eq. rewrite w64_unsigned, two64_eq, Zplus_mod_idemp_r. f_equal. lia. }
  rewrite wb_zden, w64_pc4. reflexivity.
Qed.


Lemma w64_addi : forall pc i, v_addi (w64 pc) i = w64 (pc + i).
Proof. intros. unfold v_addi. apply w64_eq. rewrite w64_unsigned, two64_eq. apply Zplus_mod_idemp_l. Qed.

Lemma zx_jal : forall pc R M MD T w rd (imm : bv 21),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Jal rd imm, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (pc + bv_signed imm)
    (if is_x0 rd then R else zset R (bv_key rd) (pc + 4)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd imm F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_jal_link by eassumption.
  unfold btgt. rewrite !w64_addi, wb_zden. reflexivity.
Qed.

Definition zjalr_tgt (a imm : Z) : Z := Z.land (a + imm) (-2).

Lemma zx_jalr : forall pc R M MD T w rd rs1 (imm : bv 12),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) ->
  m_halted MD = None ->
  realizes segs (zcfg segs (zjalr_tgt (zrd R rs1) (bv_signed imm))
    (if is_x0 rd then R else zset R (bv_key rd) (pc + 4)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs1 imm F E D Hh Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite step_jalr_gen by eassumption.
  rewrite getr_zden, w64_addi, wb_zden.
  unfold jalr_tgt, jalr_tgtZ, zjalr_tgt. rewrite w64_unsigned.
  replace (Z_to_bv 64 (Z.land (zrd R rs1 mod two64 + bv_signed imm) (-2)))
    with (w64 (Z.land (zrd R rs1 + bv_signed imm) (-2))); [reflexivity|].
  apply w64_eq. rewrite two64_eq.
  rewrite <- !Z.land_ones by lia.
  rewrite <- !Z.land_assoc, !(Z.land_comm (-2) (Z.ones 64)), !Z.land_assoc.
  rewrite !Z.land_ones by lia. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma zx_jalr_to : forall pc R M MD T w rd rs1 (imm : bv 12) tgt,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) ->
  m_halted MD = None ->
  zrd R rs1 + bv_signed imm = tgt -> Z.land tgt (-2) = tgt ->
  realizes segs (zcfg segs tgt
    (if is_x0 rd then R else zset R (bv_key rd) (pc + 4)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs1 imm tgt F E D Hh Ht He Hk.
  eapply zx_jalr; try eassumption.
  unfold zjalr_tgt. rewrite Ht, He. exact Hk.
Qed.

Lemma zx_branch : forall pc R M MD T w c rs1 rs2 (imm : bv 13) (b : bool),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch c rs1 rs2 imm, 4%Z) ->
  m_halted MD = None ->
  zcond c (zrd R rs1) (zrd R rs2) = b ->
  realizes segs (zcfg segs (if b then pc + bv_signed imm else pc + 4) R M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w c rs1 rs2 imm b F E D Hh Hc Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. destruct b.
  - erewrite step_branch_tk_gen; try eassumption.
    + unfold btgt. rewrite w64_addi. reflexivity.
    + rewrite !getr_zden, zcond_ok. exact Hc.
  - erewrite step_branch_ft_gen; try eassumption.
    + rewrite w64_addi. reflexivity.
    + rewrite !getr_zden, zcond_ok. exact Hc.
Qed.

Lemma zx_ecall : forall pc R M MD T w,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = true ->
  m_halted MD = None ->
  realizes segs (mkCfg
     {| ms_regs := zden R; ms_fregs := fp_regs; ms_pc_val := w64 pc;
        ms_svc_pending := Some (w64 (zrd R 17)); ms_resv := None;
        ms_fcsr := fp_csr; ms_mem := M; ms_rom := seg_rom segs |} MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros pc R M MD T w F E Hh Hk.
  eapply rz_step; [exact Hh| reflexivity | | exact Hk].
  unfold zst. erewrite step_ecall by eassumption. rewrite getr_zden. reflexivity.
Qed.

End Rules.



Fixpoint zupd (Rb : tree Z) (l : list (positive * Z)) : tree Z :=
  match l with
  | [] => Rb
  | (k, e) :: l' => zset (zupd Rb l') k e
  end.

Fixpoint alookup (l : list (positive * Z)) (k : positive) : option Z :=
  match l with
  | [] => None
  | (k', e) :: l' => if Pos.eqb k' k then Some e else alookup l' k
  end.

Definition zget_l (Rb : tree Z) (l : list (positive * Z)) (k : positive) : Z :=
  match alookup l k with Some e => e | None => zget Rb k end.

Definition zrd_l (Rb : tree Z) (l : list (positive * Z)) (r : reg) : Z :=
  if is_x0 r then 0 else zget_l Rb l (bv_key r).

Lemma tset_same : forall {A} k (v1 v2 : A) t, tset k v2 (tset k v1 t) = tset k v2 t.
Proof.
  induction k as [k IH|k IH|]; intros v1 v2 [|l v r]; cbn; rewrite ?IH; try reflexivity.
Qed.

Lemma tset_comm : forall {A} k1 k2 (v1 v2 : A) t, k1 <> k2 ->
  tset k1 v1 (tset k2 v2 t) = tset k2 v2 (tset k1 v1 t).
Proof.
  induction k1 as [k1 IH|k1 IH|]; intros [k2|k2|] v1 v2 [|l v r] Hne; cbn; try reflexivity;
    try (rewrite IH by congruence; reflexivity); try congruence.
  all: try (f_equal; apply IH; congruence).
Qed.

Lemma zget_zset_same : forall R k e, zget (zset R k e) k = e.
Proof. intros. unfold zget, zset. rewrite tget_tset_same. reflexivity. Qed.

Lemma zget_zset_other : forall R k k' e, k <> k' -> zget (zset R k e) k' = zget R k'.
Proof. intros. unfold zget, zset. rewrite tget_tset_other by assumption. reflexivity. Qed.

Lemma zget_zupd : forall Rb l k, zget (zupd Rb l) k = zget_l Rb l k.
Proof.
  intros Rb l k. unfold zget_l. induction l as [|[k' e] l IH]; cbn [zupd alookup]; [reflexivity|].
  destruct (Pos.eqb k' k) eqn:E.
  - apply Pos.eqb_eq in E. subst. apply zget_zset_same.
  - apply Pos.eqb_neq in E. rewrite zget_zset_other by assumption. exact IH.
Qed.

Lemma zrd_zupd : forall Rb l r, zrd (zupd Rb l) r = zrd_l Rb l r.
Proof. intros. unfold zrd, zrd_l. rewrite zget_zupd. reflexivity. Qed.

Fixpoint remove_key (k : positive) (l : list (positive * Z)) : list (positive * Z) :=
  match l with
  | [] => []
  | (k', e) :: l' => if Pos.eqb k' k then remove_key k l' else (k', e) :: remove_key k l'
  end.

Lemma zupd_cons_remove : forall Rb k e l,
  zupd Rb ((k, e) :: l) = zupd Rb ((k, e) :: remove_key k l).
Proof.
  intros Rb k e l. revert e. induction l as [|[k' e'] l IH]; intros e; [reflexivity|].
  cbn [remove_key]. destruct (Pos.eqb k' k) eqn:E.
  - apply Pos.eqb_eq in E. subst. cbn [zupd]. unfold zset at 1 2. rewrite tset_same.
    specialize (IH e). cbn [zupd] in IH. exact IH.
  - apply Pos.eqb_neq in E. cbn [zupd]. unfold zset. rewrite tset_comm by congruence.
    specialize (IH e). cbn [zupd] in IH. unfold zset in IH. rewrite IH.
    rewrite tset_comm by congruence. reflexivity.
Qed.

Fixpoint dedup (l : list (positive * Z)) : list (positive * Z) :=
  match l with
  | [] => []
  | (k, e) :: l' => (k, e) :: remove_key k (dedup l')
  end.

Lemma zupd_cons_congr : forall Rb k e l1 l2, zupd Rb l1 = zupd Rb l2 ->
  zupd Rb ((k, e) :: l1) = zupd Rb ((k, e) :: l2).
Proof. intros. cbn [zupd]. rewrite H. reflexivity. Qed.

Lemma zupd_dedup : forall Rb l, zupd Rb l = zupd Rb (dedup l).
Proof.
  intros Rb l. induction l as [|[k e] l IH]; [reflexivity|].
  cbn [dedup]. rewrite <- zupd_cons_remove. apply zupd_cons_congr. exact IH.
Qed.

Lemma zcfg_dedup : forall segs pc Rb l M MD,
  zcfg segs pc (zupd Rb l) M MD = zcfg segs pc (zupd Rb (dedup l)) M MD.
Proof. intros. rewrite <- zupd_dedup. reflexivity. Qed.


Section URules.
Variable segs : list Segment.

Definition wb (rd : reg) (e : Z) (l : list (positive * Z)) : list (positive * Z) :=
  if is_x0 rd then l else (bv_key rd, e) :: l.

Lemma wb_zupd : forall Rb l rd e,
  (if is_x0 rd then zupd Rb l else zset (zupd Rb l) (bv_key rd) e) = zupd Rb (wb rd e l).
Proof. intros. unfold wb. destruct (is_x0 rd); reflexivity. Qed.

Local Ltac lift L :=
  intros; rewrite <- wb_zupd, <- ?zrd_zupd in *; eapply L; eassumption.

Lemma zu_opimm : forall pc Rb l M MD T w op rd rs (imm : bv 12),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm op rd rs imm, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zalu op (zrd_l Rb l rs) (bv_signed imm)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_opimm. Qed.

Lemma zu_shiftimm : forall pc Rb l M MD T w op rd rs (sh : bv 6),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm op rd rs sh, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zalu op (zrd_l Rb l rs) (bv_unsigned sh)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_shiftimm. Qed.

Lemma zu_op : forall pc Rb l M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Op op rd rs1 rs2, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zalu op (zrd_l Rb l rs1) (zrd_l Rb l rs2)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_op. Qed.

Lemma zu_opimm32 : forall pc Rb l M MD T w rd rs (imm : bv 12),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm32 rd rs imm, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zalu32 ALU_ADD (zrd_l Rb l rs) (bv_signed imm)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_opimm32. Qed.

Lemma zu_shiftimm32 : forall pc Rb l M MD T w op rd rs (sh : bv 5),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 op rd rs sh, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zalu32 op (zrd_l Rb l rs) (bv_unsigned sh)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_shiftimm32. Qed.

Lemma zu_op32 : forall pc Rb l M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 op rd rs1 rs2, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zalu32 op (zrd_l Rb l rs1) (zrd_l Rb l rs2)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_op32. Qed.

Lemma zu_mul : forall pc Rb l M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul op rd rs1 rs2, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zmul op (zrd_l Rb l rs1) (zrd_l Rb l rs2)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_mul. Qed.

Lemma zu_mul32 : forall pc Rb l M MD T w op rd rs1 rs2,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 op rd rs1 rs2, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (zmul32 op (zrd_l Rb l rs1) (zrd_l Rb l rs2)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_mul32. Qed.

Lemma zu_lui : forall pc Rb l M MD T w rd (imm : bv 20),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Lui rd imm, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (Z.shiftl (bv_signed imm) 12) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_lui. Qed.

Lemma zu_auipc : forall pc Rb l M MD T w rd (imm : bv 20),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Auipc rd imm, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (pc + Z.shiftl (bv_signed imm) 12) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_auipc. Qed.

Lemma zu_jal : forall pc Rb l M MD T w rd (imm : bv 21),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Jal rd imm, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (pc + bv_signed imm) (zupd Rb (wb rd (pc + 4) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_jal. Qed.

Lemma zu_jalr : forall pc Rb l M MD T w rd rs1 (imm : bv 12),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) -> m_halted MD = None ->
  realizes segs (zcfg segs (zjalr_tgt (zrd_l Rb l rs1) (bv_signed imm)) (zupd Rb (wb rd (pc + 4) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_jalr. Qed.

Lemma zu_jalr_to : forall pc Rb l M MD T w rd rs1 (imm : bv 12) tgt,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) -> m_halted MD = None ->
  zrd_l Rb l rs1 + bv_signed imm = tgt -> Z.land tgt (-2) = tgt ->
  realizes segs (zcfg segs tgt (zupd Rb (wb rd (pc + 4) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift zx_jalr_to. Qed.

Lemma zu_branch : forall pc Rb l M MD T w c rs1 rs2 (imm : bv 13) (b : bool),
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch c rs1 rs2 imm, 4%Z) -> m_halted MD = None ->
  zcond c (zrd_l Rb l rs1) (zrd_l Rb l rs2) = b ->
  realizes segs (zcfg segs (if b then pc + bv_signed imm else pc + 4) (zupd Rb l) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. intros; rewrite <- ?zrd_zupd in *; eapply zx_branch; eassumption. Qed.

Lemma zu_ecall : forall pc Rb l M MD T w,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = true -> m_halted MD = None ->
  realizes segs (mkCfg
     {| ms_regs := zden (zupd Rb l); ms_fregs := fp_regs; ms_pc_val := w64 pc;
        ms_svc_pending := Some (w64 (zrd_l Rb l 17)); ms_resv := None;
        ms_fcsr := fp_csr; ms_mem := M; ms_rom := seg_rom segs |} MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. intros; rewrite <- ?zrd_zupd in *; eapply zx_ecall; eassumption. Qed.

End URules.
End FXG.
End ZStep.

Module ZMem.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import ZStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition mem := word -> option byte.


Definition mem_is (segs : list Segment) (M : mem) (a : Z) (bs : list byte) : Prop :=
  rdn segs M (w64 a) (length bs) = Some bs.

Definition mem_u64 segs M a (e : Z) : Prop := mem_is segs M a (Z_to_le_bytes 8 e).
Definition mem_u32 segs M a (e : Z) : Prop := mem_is segs M a (Z_to_le_bytes 4 e).
Definition mem_u16 segs M a (e : Z) : Prop := mem_is segs M a (Z_to_le_bytes 2 e).
Definition mem_u8  segs M a (e : Z) : Prop := mem_is segs M a (Z_to_le_bytes 1 e).

Definition mem_zero (segs : list Segment) (M : mem) (a len : Z) : Prop :=
  forall i, 0 <= i < len -> rdn segs M (w64 (a + i)) 1 = Some [Z_to_bv 8 0].

Definition mem_wr (segs : list Segment) (M : mem) (a len : Z) : Prop :=
  forall i, 0 <= i < len -> wview segs M (w64 (a + i)) <> None.


Lemma length_Z_to_le_bytes' : forall n z, length (Z_to_le_bytes n z) = n.
Proof. apply length_Z_to_le_bytes. Qed.

Lemma Z_to_le_bytes_mod : forall n z, (n <= 8)%nat ->
  Z_to_le_bytes n (z mod two64) = Z_to_le_bytes n z.
Proof.
  intros n z Hn. change (z mod two64) with (bv_wrap 64 z).
  apply Z_to_le_bytes_wrap. cbn. lia.
Qed.

Lemma Z_to_le_bytes_mod32 : forall n z, (n <= 4)%nat ->
  Z_to_le_bytes n (z mod two32) = Z_to_le_bytes n z.
Proof.
  intros n z Hn. change (z mod two32) with (bv_wrap 32 z).
  apply Z_to_le_bytes_wrap. cbn. lia.
Qed.

Lemma bytes_le_Z_to_le_any : forall k z, (k <= 8)%nat ->
  bytes_le_to_Z (Z_to_le_bytes k z) = z mod 2^(8 * Z.of_nat k).
Proof.
  intros k z Hk.
  rewrite <- (Z_to_le_bytes_mod k z Hk).
  rewrite bytes_le_Z_to_le by (apply Z.mod_pos_bound; lia).
  rewrite two64_eq.
  rewrite <- Znumtheory.Zmod_div_mod; try (apply Z.pow_pos_nonneg; lia).
  - reflexivity.
  - exists (2 ^ (64 - 8 * Z.of_nat k)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma bytes_le_to_Z_small : forall bs, (length bs <= 8)%nat ->
  0 <= bytes_le_to_Z bs < two64.
Proof.
  intros bs Hl. split; [apply bytes_le_to_Z_nonneg|].
  pose proof (bytes_le_to_Z_bound bs) as Hb.
  assert (2 ^ (8 * Z.of_nat (length bs)) <= 2^64) by (apply Z.pow_le_mono_r; lia).
  rewrite two64_eq. lia.
Qed.


Lemma w64_add_nat : forall a (k : nat), (w64 a + nat_to_word k)%bv = w64 (a + Z.of_nat k).
Proof.
  intros a k. apply bv_eq. unfold nat_to_word, w64. rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  unfold bv_wrap. rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma mem_is_skip : forall segs M a bs (k : nat),
  mem_is segs M a bs -> (k <= length bs)%nat ->
  mem_is segs M (a + Z.of_nat k) (skipn k bs).
Proof.
  intros segs M a bs k H Hk. unfold mem_is in *.
  revert a bs H Hk. induction k as [|k IH]; intros a bs H Hk.
  - rewrite Z.add_0_r. exact H.
  - destruct bs as [|b bs']; [cbn in Hk; lia|].
    cbn [skipn]. cbn [length rdn] in H.
    destruct (match M (w64 a) with Some b0 => Some b0 | None => seg_rom segs (w64 a) end); [|discriminate].
    destruct (rdn segs M (w64 a + 1) (length bs')) as [r|] eqn:Er; [|discriminate].
    injection H as Hb Hr. subst r.
    replace (a + Z.of_nat (S k)) with ((a + 1) + Z.of_nat k) by lia.
    apply IH; [|cbn in Hk; lia].
    replace (w64 (a + 1)) with (w64 a + 1)%bv; [exact Er|].
    rewrite word1_nat, w64_add_nat. reflexivity.
Qed.

Lemma mem_is_firstn : forall segs M a bs (k : nat),
  mem_is segs M a bs -> (k <= length bs)%nat ->
  mem_is segs M a (firstn k bs).
Proof.
  intros segs M a bs k H Hk. unfold mem_is in *.
  rewrite firstn_length_le by lia. eapply rdn_firstn; eauto.
Qed.

Lemma mem_is_sub : forall segs M a bs off (n : nat),
  mem_is segs M a bs -> 0 <= off -> off + Z.of_nat n <= Z.of_nat (length bs) ->
  rdn segs M (w64 (a + off)) n = Some (firstn n (skipn (Z.to_nat off) bs)).
Proof.
  intros segs M a bs off n H Hoff Hn.
  pose proof (mem_is_skip segs M a bs (Z.to_nat off) H ltac:(lia)) as H1.
  rewrite Z2Nat.id in H1 by lia.
  pose proof (mem_is_firstn segs M (a + off) _ n H1) as H2.
  rewrite skipn_length in H2.
  specialize (H2 ltac:(lia)). unfold mem_is in H2.
  rewrite firstn_length_le in H2 by (rewrite skipn_length; lia). exact H2.
Qed.

Lemma mem_is_byte : forall segs M a bs off,
  mem_is segs M a bs -> 0 <= off < Z.of_nat (length bs) ->
  rdn segs M (w64 (a + off)) 1 = Some [nth (Z.to_nat off) bs (Z_to_bv 8 0)].
Proof.
  intros segs M a bs off H Hoff.
  rewrite (mem_is_sub segs M a bs off 1 H) by lia.
  f_equal.
  rewrite <- (firstn_skipn (Z.to_nat off) bs) at 2.
  rewrite List.app_nth2 by (rewrite firstn_length_le; lia).
  rewrite firstn_length_le by lia. rewrite Nat.sub_diag.
  destruct (skipn (Z.to_nat off) bs) as [|b r] eqn:E.
  - exfalso. apply (f_equal (@length byte)) in E. rewrite skipn_length in E. cbn in E. lia.
  - reflexivity.
Qed.

Lemma mem_zero_sub : forall segs M a len off (n : nat),
  mem_zero segs M a len -> 0 <= off -> off + Z.of_nat n <= len ->
  0 <= a + off -> a + off + Z.of_nat n <= two64 ->
  rdn segs M (w64 (a + off)) n = Some (repeat (Z_to_bv 8 0) n).
Proof.
  intros segs M a len off n Hz Hoff Hn Hlo Hhi.
  revert off Hoff Hn Hlo Hhi. induction n as [|n IH]; intros off Hoff Hn Hlo Hhi; [reflexivity|].
  replace (S n) with (1 + n)%nat by lia.
  change (repeat (Z_to_bv 8 0) (1 + n)) with ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) n).
  apply rdn_app.
  - apply Hz. lia.
  - rewrite w64_add_nat. replace (a + off + Z.of_nat 1) with (a + (off + 1)) by lia.
    apply IH; lia.
Qed.


Definition zdisj (a : Z) (n : Z) (a' : Z) (n' : Z) : Prop :=
  0 <= a < two64 /\ a + n <= two64 /\ 0 <= a' < two64 /\ a' + n' <= two64 /\
  (a + n <= a' \/ a' + n' <= a).

Lemma rdn_wbytes_frame : forall segs M a bs a' (n : nat),
  zdisj a (Z.of_nat (length bs)) a' (Z.of_nat n) ->
  rdn segs (wbytes M (w64 a) bs) (w64 a') n = rdn segs M (w64 a') n.
Proof.
  intros segs M a bs a' n (H1 & H2 & H3 & H4 & H5).
  pose proof (Nat2Z.is_nonneg (length bs)). pose proof (Nat2Z.is_nonneg n).
  apply rdn_wbytes_out; rewrite !w64_unsigned, !mod_small_u64; lia.
Qed.

Lemma mem_is_frame : forall segs M a bs a' bs',
  mem_is segs M a' bs' ->
  zdisj a (Z.of_nat (length bs)) a' (Z.of_nat (length bs')) ->
  mem_is segs (wbytes M (w64 a) bs) a' bs'.
Proof. intros. unfold mem_is. rewrite rdn_wbytes_frame; assumption. Qed.

Lemma mem_zero_frame : forall segs M a bs a' len,
  mem_zero segs M a' len ->
  zdisj a (Z.of_nat (length bs)) a' len ->
  mem_zero segs (wbytes M (w64 a) bs) a' len.
Proof.
  intros segs M a bs a' len Hz Hd i Hi.
  rewrite rdn_wbytes_frame; [apply Hz; lia|].
  destruct Hd as (H1 & H2 & H3 & H4 & H5). unfold zdisj. cbn [length Z.of_nat]. lia.
Qed.

Lemma wview_wbytes_mono : forall segs bs M (a x : word),
  wview segs M x <> None -> wview segs (wbytes M a bs) x <> None.
Proof.
  intros segs bs. induction bs as [|b bs IH]; intros M a x H; [exact H|].
  cbn [wbytes]. apply IH. unfold wview in *.
  destruct (bv_eqb x a); [discriminate|]. exact H.
Qed.

Lemma mem_wr_frame : forall segs M a bs a' len,
  mem_wr segs M a' len -> mem_wr segs (wbytes M (w64 a) bs) a' len.
Proof. intros segs M a bs a' len H i Hi. apply wview_wbytes_mono. apply H. lia. Qed.

Lemma mem_is_stored : forall segs M a bs,
  0 <= a < two64 -> a + Z.of_nat (length bs) <= two64 ->
  mem_is segs (wbytes M (w64 a) bs) a bs.
Proof.
  intros segs M a bs H0 H1. unfold mem_is. apply rdn_wbytes_hit.
  rewrite w64_unsigned, mod_small_u64; lia.
Qed.


Lemma store_ok_of_mem_wr : forall segs M a' len a (k : nat),
  mem_wr segs M a' len -> a' <= a -> a + Z.of_nat k <= a' + len ->
  store_ok segs M (w64 a) k = true.
Proof.
  intros segs M a' len a k Hw Hlo Hhi.
  revert a Hlo Hhi. induction k as [|k IH]; intros a Hlo Hhi; [reflexivity|].
  cbn [store_ok].
  pose proof (Hw (a - a') ltac:(lia)) as H1. replace (a' + (a - a')) with a in H1 by lia.
  destruct (wview segs M (w64 a)); [|exfalso; apply H1; reflexivity].
  replace (w64 a + 1)%bv with (w64 (a + 1)).
  - apply IH; lia.
  - rewrite word1_nat, w64_add_nat. reflexivity.
Qed.

Lemma mem_wr_sub : forall segs M a len a' len',
  mem_wr segs M a len -> a <= a' -> a' + len' <= a + len -> mem_wr segs M a' len'.
Proof. intros segs M a len a' len' H H1 H2 i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia. Qed.


Section LoadStore.
Variable segs : list Segment.

Lemma zrd_addr : forall R rs (imm : bv 12),
  v_addi (getr (zden R) rs) (bv_signed imm) = w64 (zrd R rs + bv_signed imm).
Proof. intros. rewrite getr_zden. apply w64_addi. Qed.

Lemma rdn_len : forall M a n bs, rdn segs M a n = Some bs -> length bs = n.
Proof. intros. eapply rdn_length. eassumption. Qed.

Lemma zx_ld : forall pc R M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 8 = Some bs ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bytes_le_to_Z bs)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm bs F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_ld segs _ _ _ _ w rd rs imm bs (w64 (bytes_le_to_Z bs))); try eassumption.
  - rewrite wb_zden, w64_pc4. reflexivity.
  - rewrite zrd_addr. exact Hr.
  - rewrite w64_unsigned, mod_small_u64; [reflexivity|].
    apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
Qed.

Lemma zx_lwu : forall pc R M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 4 = Some bs ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bytes_le_to_Z bs)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm bs F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_lwu segs _ _ _ _ w rd rs imm bs (w64 (bytes_le_to_Z bs))); try eassumption.
  - rewrite wb_zden, w64_pc4. reflexivity.
  - rewrite zrd_addr. exact Hr.
  - rewrite w64_unsigned, mod_small_u64; [reflexivity|].
    apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
Qed.

Lemma zx_lhu : forall pc R M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 2 = Some bs ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bytes_le_to_Z bs)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm bs F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_lhu segs _ _ _ _ w rd rs imm bs (w64 (bytes_le_to_Z bs))); try eassumption.
  - rewrite wb_zden, w64_pc4. reflexivity.
  - rewrite zrd_addr. exact Hr.
  - rewrite w64_unsigned, mod_small_u64; [reflexivity|].
    apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
Qed.

Lemma zx_lbu : forall pc R M MD T w rd rs (imm : bv 12) b,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 1 = Some [b] ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bv_unsigned b)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm b F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_lbu segs _ _ _ _ w rd rs imm b); try eassumption.
  - change (Z_to_bv 64 (bv_unsigned b)) with (w64 (bv_unsigned b)).
    rewrite wb_zden, w64_pc4. reflexivity.
  - rewrite zrd_addr. exact Hr.
Qed.

Lemma zx_lw : forall pc R M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 4 = Some bs ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bv_swrap 32 (bytes_le_to_Z bs))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm bs F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_lw segs _ _ _ _ w rd rs imm bs (w64 (bytes_le_to_Z bs))); try eassumption.
  - unfold v_lw. rewrite w64_unsigned, mod_small_u64.
    + change (Z_to_bv 64 ?x) with (w64 x). rewrite wb_zden, w64_pc4. reflexivity.
    + apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
  - rewrite zrd_addr. exact Hr.
  - rewrite w64_unsigned, mod_small_u64; [reflexivity|].
    apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
Qed.

Lemma zx_lh : forall pc R M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 2 = Some bs ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bv_swrap 16 (bytes_le_to_Z bs))) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm bs F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_lh segs _ _ _ _ w rd rs imm bs (w64 (bytes_le_to_Z bs))); try eassumption.
  - unfold v_lh. rewrite w64_unsigned, mod_small_u64.
    + change (Z_to_bv 64 ?x) with (w64 x). rewrite wb_zden, w64_pc4. reflexivity.
    + apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
  - rewrite zrd_addr. exact Hr.
  - rewrite w64_unsigned, mod_small_u64; [reflexivity|].
    apply bytes_le_to_Z_small. rewrite (rdn_len _ _ _ _ Hr). lia.
Qed.

Lemma zx_lb : forall pc R M MD T w rd rs (imm : bv 12) b,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 true rd rs imm, 4%Z) ->
  m_halted MD = None ->
  rdn segs M (w64 (zrd R rs + bv_signed imm)) 1 = Some [b] ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bv_signed b)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm b F E D Hh Hr Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_lb segs _ _ _ _ w rd rs imm b); try eassumption.
  - unfold v_lb. change (Z_to_bv 64 ?x) with (w64 x). rewrite wb_zden, w64_pc4. reflexivity.
  - rewrite zrd_addr. exact Hr.
Qed.

Lemma zden_zset_mod : forall R k e, zden (zset R k (e mod two64)) = zden (zset R k e).
Proof. intros. unfold zset. rewrite <- !tset_zden, w64_mod. reflexivity. Qed.

Lemma zcfg_leaf_mod : forall pc R k e M MD,
  zcfg segs pc (zset R k (e mod two64)) M MD = zcfg segs pc (zset R k e) M MD.
Proof. intros. unfold zcfg, zst. rewrite zden_zset_mod. reflexivity. Qed.

Lemma zx_ld_u64 : forall pc R M MD T w rd rs (imm : bv 12) e,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) ->
  m_halted MD = None ->
  mem_u64 segs M (zrd R rs + bv_signed imm) e ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) e) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm e F E D Hh Hr Hk.
  eapply zx_ld; try eassumption.
  rewrite bytes_le_Z_to_le_any by lia. change (2 ^ (8 * Z.of_nat 8)) with two64.
  destruct (is_x0 rd); [exact Hk|]. rewrite zcfg_leaf_mod. exact Hk.
Qed.

Lemma zx_lwu_u32 : forall pc R M MD T w rd rs (imm : bv 12) e,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) ->
  m_halted MD = None ->
  mem_u32 segs M (zrd R rs + bv_signed imm) e ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (e mod two32)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm e F E D Hh Hr Hk.
  eapply zx_lwu; try eassumption.
  rewrite bytes_le_Z_to_le_any by lia. exact Hk.
Qed.

Lemma zx_lw_u32 : forall pc R M MD T w rd rs (imm : bv 12) e,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
  m_halted MD = None ->
  mem_u32 segs M (zrd R rs + bv_signed imm) e ->
  realizes segs (zcfg segs (pc + 4)
    (if is_x0 rd then R else zset R (bv_key rd) (bv_swrap 32 e)) M MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rd rs imm e F E D Hh Hr Hk.
  eapply zx_lw; try eassumption.
  rewrite bytes_le_Z_to_le_any by lia. change (2 ^ (8 * Z.of_nat 4)) with two32.
  rewrite swrap32_mod32. exact Hk.
Qed.


Lemma word_to_le_bytes_w64 : forall (k : nat) e, (k <= 8)%nat ->
  word_to_le_bytes k (w64 e) = Z_to_le_bytes k e.
Proof. intros. unfold word_to_le_bytes. rewrite w64_unsigned. apply Z_to_le_bytes_mod. assumption. Qed.

Lemma zx_sd : forall pc R M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ8 rs1 rs2 imm, 4%Z) ->
  m_halted MD = None ->
  zrd R rs1 + bv_signed imm = a ->
  store_ok segs M (w64 a) 8 = true ->
  realizes segs (zcfg segs (pc + 4) R (wbytes M (w64 a) (Z_to_le_bytes 8 (zrd R rs2))) MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rs1 rs2 imm a F E D Hh Ha Hok Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_sd_at segs _ _ _ _ w rs1 rs2 imm (w64 a) (w64 (zrd R rs2))); try eassumption.
  - rewrite w64_pc4, word_to_le_bytes_w64 by lia. reflexivity.
  - rewrite zrd_addr, Ha. reflexivity.
  - apply getr_zden.
Qed.

Lemma zx_sw : forall pc R M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) ->
  m_halted MD = None ->
  zrd R rs1 + bv_signed imm = a ->
  store_ok segs M (w64 a) 4 = true ->
  realizes segs (zcfg segs (pc + 4) R (wbytes M (w64 a) (Z_to_le_bytes 4 (zrd R rs2))) MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rs1 rs2 imm a F E D Hh Ha Hok Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_sw_at segs _ _ _ _ w rs1 rs2 imm (w64 a) (w64 (zrd R rs2))); try eassumption.
  - rewrite w64_pc4, word_to_le_bytes_w64 by lia. reflexivity.
  - rewrite zrd_addr, Ha. reflexivity.
  - apply getr_zden.
Qed.

Lemma zx_sh : forall pc R M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ2 rs1 rs2 imm, 4%Z) ->
  m_halted MD = None ->
  zrd R rs1 + bv_signed imm = a ->
  store_ok segs M (w64 a) 2 = true ->
  realizes segs (zcfg segs (pc + 4) R (wbytes M (w64 a) (Z_to_le_bytes 2 (zrd R rs2))) MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rs1 rs2 imm a F E D Hh Ha Hok Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_sh_at segs _ _ _ _ w rs1 rs2 imm (w64 a) (w64 (zrd R rs2))); try eassumption.
  - rewrite w64_pc4, word_to_le_bytes_w64 by lia. reflexivity.
  - rewrite zrd_addr, Ha. reflexivity.
  - apply getr_zden.
Qed.

Lemma zx_sb : forall pc R M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
  m_halted MD = None ->
  zrd R rs1 + bv_signed imm = a ->
  store_ok segs M (w64 a) 1 = true ->
  realizes segs (zcfg segs (pc + 4) R (wbytes M (w64 a) (Z_to_le_bytes 1 (zrd R rs2))) MD) T ->
  realizes segs (zcfg segs pc R M MD) T.
Proof.
  intros until T. intros w rs1 rs2 imm a F E D Hh Ha Hok Hk.
  eapply zx_raw; [exact Hh| |exact Hk].
  unfold zst. erewrite (step_sb segs _ _ _ _ w rs1 rs2 imm); try eassumption.
  - rewrite w64_pc4, zrd_addr, Ha, getr_zden, word_to_le_bytes_w64 by lia. reflexivity.
  - rewrite zrd_addr, Ha. exact Hok.
Qed.

End LoadStore.


Lemma mem_u64_stored : forall segs M a e,
  0 <= a -> a + 8 <= two64 -> mem_u64 segs (wbytes M (w64 a) (Z_to_le_bytes 8 e)) a e.
Proof. intros. unfold mem_u64. apply mem_is_stored; rewrite ?length_Z_to_le_bytes'; lia. Qed.

Lemma mem_u32_stored : forall segs M a e,
  0 <= a -> a + 4 <= two64 -> mem_u32 segs (wbytes M (w64 a) (Z_to_le_bytes 4 e)) a e.
Proof. intros. unfold mem_u32. apply mem_is_stored; rewrite ?length_Z_to_le_bytes'; lia. Qed.

Lemma mem_u16_stored : forall segs M a e,
  0 <= a -> a + 2 <= two64 -> mem_u16 segs (wbytes M (w64 a) (Z_to_le_bytes 2 e)) a e.
Proof. intros. unfold mem_u16. apply mem_is_stored; rewrite ?length_Z_to_le_bytes'; lia. Qed.

Lemma mem_u8_stored : forall segs M a e,
  0 <= a -> a + 1 <= two64 -> mem_u8 segs (wbytes M (w64 a) (Z_to_le_bytes 1 e)) a e.
Proof. intros. unfold mem_u8. apply mem_is_stored; rewrite ?length_Z_to_le_bytes'; lia. Qed.

Lemma mem_u64_frame : forall segs M a bs a' e,
  mem_u64 segs M a' e -> zdisj a (Z.of_nat (length bs)) a' 8 ->
  mem_u64 segs (wbytes M (w64 a) bs) a' e.
Proof. intros. unfold mem_u64 in *. apply mem_is_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.

Lemma mem_u32_frame : forall segs M a bs a' e,
  mem_u32 segs M a' e -> zdisj a (Z.of_nat (length bs)) a' 4 ->
  mem_u32 segs (wbytes M (w64 a) bs) a' e.
Proof. intros. unfold mem_u32 in *. apply mem_is_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.

Lemma mem_u16_frame : forall segs M a bs a' e,
  mem_u16 segs M a' e -> zdisj a (Z.of_nat (length bs)) a' 2 ->
  mem_u16 segs (wbytes M (w64 a) bs) a' e.
Proof. intros. unfold mem_u16 in *. apply mem_is_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.

Lemma mem_u8_frame : forall segs M a bs a' e,
  mem_u8 segs M a' e -> zdisj a (Z.of_nat (length bs)) a' 1 ->
  mem_u8 segs (wbytes M (w64 a) bs) a' e.
Proof. intros. unfold mem_u8 in *. apply mem_is_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.

Lemma mem_u64_rdn : forall segs M a e, mem_u64 segs M a e -> rdn segs M (w64 a) 8 = Some (Z_to_le_bytes 8 e).
Proof. intros. exact H. Qed.
Lemma mem_u32_rdn : forall segs M a e, mem_u32 segs M a e -> rdn segs M (w64 a) 4 = Some (Z_to_le_bytes 4 e).
Proof. intros. exact H. Qed.
Lemma mem_u16_rdn : forall segs M a e, mem_u16 segs M a e -> rdn segs M (w64 a) 2 = Some (Z_to_le_bytes 2 e).
Proof. intros. exact H. Qed.
Lemma mem_u8_rdn : forall segs M a e, mem_u8 segs M a e -> rdn segs M (w64 a) 1 = Some [Z_to_bv 8 e].
Proof. intros. exact H. Qed.


Section ULoadStore.
Variable segs : list Segment.

Local Ltac lift L :=
  intros; rewrite <- ?wb_zupd, <- ?zrd_zupd in *; eapply L; eassumption.

Lemma zu_ld : forall pc Rb l M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 8 = Some bs ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bytes_le_to_Z bs) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_ld segs). Qed.

Lemma zu_lwu : forall pc Rb l M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 4 = Some bs ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bytes_le_to_Z bs) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lwu segs). Qed.

Lemma zu_lhu : forall pc Rb l M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 2 = Some bs ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bytes_le_to_Z bs) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lhu segs). Qed.

Lemma zu_lbu : forall pc Rb l M MD T w rd rs (imm : bv 12) b,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 1 = Some [b] ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_unsigned b) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lbu segs). Qed.

Lemma zu_lw : forall pc Rb l M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 4 = Some bs ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 32 (bytes_le_to_Z bs)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lw segs). Qed.

Lemma zu_lh : forall pc Rb l M MD T w rd rs (imm : bv 12) bs,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 2 = Some bs ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 16 (bytes_le_to_Z bs)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lh segs). Qed.

Lemma zu_lb : forall pc Rb l M MD T w rd rs (imm : bv 12) b,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 true rd rs imm, 4%Z) -> m_halted MD = None ->
  rdn segs M (w64 (zrd_l Rb l rs + bv_signed imm)) 1 = Some [b] ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_signed b) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lb segs). Qed.

Lemma zu_ld_u64 : forall pc Rb l M MD T w rd rs (imm : bv 12) e,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_u64 segs M (zrd_l Rb l rs + bv_signed imm) e ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd e l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_ld_u64 segs). Qed.

Lemma zu_lwu_u32 : forall pc Rb l M MD T w rd rs (imm : bv 12) e,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_u32 segs M (zrd_l Rb l rs + bv_signed imm) e ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (e mod two32) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lwu_u32 segs). Qed.

Lemma zu_lw_u32 : forall pc Rb l M MD T w rd rs (imm : bv 12) e,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_u32 segs M (zrd_l Rb l rs + bv_signed imm) e ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 32 e) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_lw_u32 segs). Qed.

Lemma zu_sd : forall pc Rb l M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ8 rs1 rs2 imm, 4%Z) -> m_halted MD = None ->
  zrd_l Rb l rs1 + bv_signed imm = a -> store_ok segs M (w64 a) 8 = true ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb l) (wbytes M (w64 a) (Z_to_le_bytes 8 (zrd_l Rb l rs2))) MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_sd segs). Qed.

Lemma zu_sw : forall pc Rb l M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) -> m_halted MD = None ->
  zrd_l Rb l rs1 + bv_signed imm = a -> store_ok segs M (w64 a) 4 = true ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb l) (wbytes M (w64 a) (Z_to_le_bytes 4 (zrd_l Rb l rs2))) MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_sw segs). Qed.

Lemma zu_sh : forall pc Rb l M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ2 rs1 rs2 imm, 4%Z) -> m_halted MD = None ->
  zrd_l Rb l rs1 + bv_signed imm = a -> store_ok segs M (w64 a) 2 = true ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb l) (wbytes M (w64 a) (Z_to_le_bytes 2 (zrd_l Rb l rs2))) MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_sh segs). Qed.

Lemma zu_sb : forall pc Rb l M MD T w rs1 rs2 (imm : bv 12) a,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) -> m_halted MD = None ->
  zrd_l Rb l rs1 + bv_signed imm = a -> store_ok segs M (w64 a) 1 = true ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb l) (wbytes M (w64 a) (Z_to_le_bytes 1 (zrd_l Rb l rs2))) MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof. lift (zx_sb segs). Qed.

End ULoadStore.
End FXG.
End ZMem.

Module ZRegKeys.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import StoreOkAnd2More.StoreOk.
Import MstepsGrows.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition rkeys (t t' : tree word) : Prop := forall k, tget k t <> None -> tget k t' <> None.

Lemma rkeys_refl : forall t, rkeys t t.
Proof. intros t k H. exact H. Qed.

Lemma rkeys_trans : forall t1 t2 t3, rkeys t1 t2 -> rkeys t2 t3 -> rkeys t1 t3.
Proof. intros t1 t2 t3 A B k H. apply B, A, H. Qed.

Lemma tget_tset_keep : forall {A} (p q : positive) (x : A) t,
  tget q t <> None -> tget q (tset p x t) <> None.
Proof.
  intros A p q x t H. destruct (Pos.eq_dec p q) as [<-|Hne].
  - rewrite tget_tset_same. discriminate.
  - rewrite tget_tset_other by exact Hne. exact H.
Qed.

Lemma rkeys_tset : forall t t' p x, rkeys t t' -> rkeys t (tset p x t').
Proof. intros t t' p x H k Hk. apply tget_tset_keep. apply H, Hk. Qed.

Definition ckeys (c0 c1 : core) : Prop := rkeys (c_regs c0) (c_regs c1).

Lemma ckeys_refl : forall c, ckeys c c.
Proof. intros c. apply rkeys_refl. Qed.
Lemma ckeys_rset : forall c0 r v c, ckeys c0 c -> ckeys c0 (rset r v c).
Proof.
  intros c0 r v c H. unfold rset. destruct (is_x0 r); [exact H|].
  unfold ckeys, with_regs, bvmap_set in *. cbn. apply rkeys_tset. exact H.
Qed.
Lemma ckeys_with_pc : forall c0 v c, ckeys c0 c -> ckeys c0 (with_pc v c).
Proof. intros c0 v c H. exact H. Qed.
Lemma ckeys_with_fcsr : forall c0 v c, ckeys c0 c -> ckeys c0 (with_fcsr v c).
Proof. intros c0 v c H. exact H. Qed.
Lemma ckeys_with_resv : forall c0 v c, ckeys c0 c -> ckeys c0 (with_resv v c).
Proof. intros c0 v c H. exact H. Qed.
Lemma ckeys_with_fregs : forall c0 f c, ckeys c0 c -> ckeys c0 (with_fregs f c).
Proof. intros c0 f c H. exact H. Qed.
Lemma ckeys_fset : forall c0 r v c, ckeys c0 c -> ckeys c0 (fset r v c).
Proof. intros c0 r v c H. exact H. Qed.
Lemma ckeys_fwrite : forall c0 fmt r v c, ckeys c0 c -> ckeys c0 (fwrite fmt r v c).
Proof. intros c0 fmt r v c H. unfold fwrite. destruct fmt; apply ckeys_fset; exact H. Qed.
Lemma ckeys_accrue : forall c0 fl c, ckeys c0 c -> ckeys c0 (accrue fl c).
Proof. intros c0 fl c H. exact H. Qed.
Lemma ckeys_inval_resv : forall c0 a c, ckeys c0 c -> ckeys c0 (inval_resv a c).
Proof.
  intros c0 a c H. unfold inval_resv. destruct (c_resv c) as [r|]; [|exact H].
  destruct (Z.eqb _ _); [apply ckeys_with_resv|]; exact H.
Qed.

End FXG.
#[local] Hint Resolve ckeys_refl ckeys_rset ckeys_with_pc ckeys_with_fcsr ckeys_with_resv ckeys_with_fregs
  ckeys_fset ckeys_fwrite ckeys_accrue ckeys_inval_resv : ckeys.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Fixpoint eff_all (P : core -> Prop) (t : eff) : Prop :=
  match t with
  | EDone c => P c
  | EIllegal _ | EDefinedIllegal _ | EEcall _ | EEbreak _ | EFault _ => True
  | ELoad n a k => forall v, eff_all P (k v)
  | EStore n a v k => eff_all P k
  end.

Lemma eff_all_load_val : forall P sz sgn a k,
  (forall v, eff_all P (k v)) -> eff_all P (load_val sz sgn a k).
Proof. intros P sz sgn a k H. destruct sz; cbn; intros; apply H. Qed.

Lemma eff_all_store_val : forall P sz a v k, eff_all P k -> eff_all P (store_val sz a v k).
Proof. intros P sz a v k H. destruct sz; cbn; exact H. Qed.

Lemma eff_all_exec_csr : forall c0 op rd x wr csr c,
  ckeys c0 c -> eff_all (ckeys c0) (exec_csr op rd x wr csr c).
Proof.
  intros c0 op rd x wr csr c H. unfold exec_csr.
  destruct (csr_slice csr) as [[lo len]|]; cbn; [|exact I].
  apply ckeys_rset. destruct wr; [apply ckeys_with_fcsr|]; exact H.
Qed.

End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac keys_go :=
  cbn [eff_all];
  first
    [ exact I
    | match goal with
      | |- eff_all _ (match ?x with _ => _ end) => destruct x; keys_go
      | |- eff_all _ ((match ?x with _ => _ end) _) => destruct x; keys_go
      | |- eff_all _ (if ?x then _ else _) => destruct x; keys_go
      | |- eff_all _ (load_val _ _ _ _) => apply eff_all_load_val; intros; keys_go
      | |- eff_all _ (store_val _ _ _ _) => apply eff_all_store_val; keys_go
      | |- eff_all _ (exec_csr _ _ _ _ _ _) => apply eff_all_exec_csr; eauto 12 with ckeys
      | |- forall _, _ => intros; keys_go
      | |- ckeys _ (match ?x with _ => _ end) => destruct x; keys_go
      | |- ckeys _ _ => eauto 12 with ckeys
      end ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma exec_keys : forall sz i c, eff_all (ckeys c) (exec sz i c).
Proof.
  intros sz i c. destruct i; cbv beta iota zeta delta [exec]; keys_go.
Qed.

Section Keys.
Variable segs : list Segment.

Lemma interp_eff_accesses_all : forall (P : core -> Prop) t m r,
  eff_all P t ->
  RiscvSemantics.interp_eff_accesses segs t m = MachineOk r ->
  P (fst (access_value _ r)).
Proof.
  intros P t. induction t as [c|c|c|c|c|c|n a k IH|n a v k IH]; intros m r HP H;
    cbn [RiscvSemantics.interp_eff_accesses] in H.
  - injection H as <-. exact HP.
  - discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
  - (* linux-process-semantics' interp_eff_accesses answers a failed load by the vvar test (Unmodeled / Fault), as
       interp_eff0 mirrors it: neither is MachineOk *)
    destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [|destruct (RiscvSemantics.range_meets_vvar segs a (width_bytes n)); discriminate].
    destruct (RiscvSemantics.interp_eff_accesses segs (k (bv_extract 0 n (le_bytes_to_word bs))) m) as [rep| |] eqn:Hk;
      try discriminate.
    injection H as <-. cbn. exact (IH _ m rep (HP _) Hk).
  - destruct (store_ok segs m a (width_bytes n)); [|discriminate].
    destruct (RiscvSemantics.interp_eff_accesses segs k (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v))))
      as [rep| |] eqn:Hk; try discriminate.
    injection H as <-. cbn. exact (IH _ rep HP Hk).
Qed.

Lemma decode_exec_accesses_keys : forall st w r,
  RiscvSemantics.decode_exec_accesses segs st w = MachineOk r ->
  rkeys (ms_regs st) (ms_regs (access_value _ r)).
Proof.
  intros st w r H. unfold RiscvSemantics.decode_exec_accesses in H.
  destruct (is_ecall w).
  - injection H as <-. cbn. apply rkeys_refl.
  - destruct (decode_any w) as [[i isz]|].
    + destruct (RiscvSemantics.interp_eff_accesses segs _ (ms_mem st)) as [rep| |] eqn:Hi; try discriminate.
      pose proof (interp_eff_accesses_all _ _ _ _ (exec_keys _ _ _) Hi) as G.
      destruct (access_value _ rep) as [c m'] eqn:Hv.
      injection H as <-. cbn. cbn in G. exact G.
    + destruct (is_defined_illegal w); discriminate.
Qed.

Lemma step_regs_keys : forall st st',
  RiscvSemantics.step segs st = MachineOk st' -> rkeys (ms_regs st) (ms_regs st').
Proof.
  intros st st' H. unfold RiscvSemantics.step, RiscvSemantics.step_accesses, drop_access_report in H.
  destruct (RiscvSemantics.fetch_word segs (ms_pc st)) as [w|].
  { destruct (RiscvSemantics.decode_exec_accesses segs st w) as [r| |] eqn:Hd; try discriminate.
    injection H as <-. exact (decode_exec_accesses_keys _ _ _ Hd). }
  destruct (RiscvSemantics.fetch_word_ov segs (ms_mem st) (ms_pc st)) as [w|].
  { destruct (RiscvSemantics.decode_exec_accesses segs st w) as [r| |] eqn:Hd; try discriminate.
    injection H as <-. exact (decode_exec_accesses_keys _ _ _ Hd). }
  destruct (RiscvSemantics.fetch_tail_any segs (ms_mem st) (ms_pc st)) as [w|].
  { destruct (RiscvSemantics.decode_exec_accesses segs st w) as [r| |] eqn:Hd; try discriminate.
    injection H as <-. exact (decode_exec_accesses_keys _ _ _ Hd). }
  destruct (RiscvSemantics.fetch_failure segs (ms_mem st) (ms_pc st)) as [s| |] eqn:Hf; try discriminate.
  exfalso. exact (fetch_failure_not_ok segs _ _ _ Hf).
Qed.

Theorem msteps_regs_keys : forall ms ms',
  msteps segs ms ms' -> rkeys (ms_regs ms) (ms_regs ms').
Proof.
  intros ms ms' H. induction H as [ms|ms ms1 ms2 Hsvc Hstep Hrest IH].
  - apply rkeys_refl.
  - eapply rkeys_trans; [exact (step_regs_keys _ _ Hstep) | exact IH].
Qed.

End Keys.
End FXG.
End ZRegKeys.
