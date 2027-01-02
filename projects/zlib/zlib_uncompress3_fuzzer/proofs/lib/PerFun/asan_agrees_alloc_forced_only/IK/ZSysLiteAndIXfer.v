(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZSysLite.v, SHA-256
   d8741a5ff5bb6f641afcde01f3e49a7769add19f09d5bdd78d4cffb7eb09f118 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/IXfer.v, SHA-256
   ae5cab1533d16dd6bb0d230b25313b2c33834d72488779a759f2b740bfcaf85f; 2 files joined in one, each a module with its old
   name; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZSysLiteAndIXfer.v, SHA-256
   7c095f5ab45ffc56dcabe2491080c68585f2f7e7b1729b4f4b520ba185e6b8ab; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them ZSysLiteAndIXfer.<module>: ZSysLite,
   IXfer. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr
  Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StreamSim StoreOkAnd2More TraceLemmas_MmapAndAllocSim TraceLemmas_Files.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require ZStepAnd3More
  ZTac
  ZPrune.

Module ZSysLite.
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
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StreamSim
  StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_MmapAndAllocSim.AllocSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Export ZStepAnd3More.ZStep ZStepAnd3More.ZMem ZTac ZStepAnd3More.TSet.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.


Lemma mem_is_app_l : forall segs M a xs ys,
  mem_is segs M a (xs ++ ys) -> mem_is segs M a xs.
Proof.
  intros segs M a xs ys H.
  pose proof (mem_is_firstn segs M a (xs ++ ys) (length xs) H) as H1.
  rewrite length_app in H1. specialize (H1 ltac:(lia)).
  rewrite firstn_app, firstn_all, Nat.sub_diag in H1. cbn [firstn] in H1.
  rewrite app_nil_r in H1. exact H1.
Qed.

Lemma mem_is_app_r : forall segs M a xs ys,
  mem_is segs M a (xs ++ ys) -> mem_is segs M (a + Z.of_nat (length xs)) ys.
Proof.
  intros segs M a xs ys H.
  pose proof (mem_is_skip segs M a (xs ++ ys) (length xs) H) as H1.
  rewrite length_app in H1. specialize (H1 ltac:(lia)).
  rewrite skipn_app, skipn_all, Nat.sub_diag in H1. exact H1.
Qed.

Lemma mem_is_of_rom : forall segs M a n bs,
  0 <= a -> a + Z.of_nat n <= two64 ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
  rdn segs (fun _ => None) (w64 a) n = Some bs ->
  mem_is segs M a bs.
Proof.
  intros segs M a n bs Ha Hn Hnone H.
  unfold mem_is. rewrite (rdn_length _ _ _ _ _ H).
  destruct n as [|n]; [cbn in H |- *; congruence|].
  rewrite (rdn_ext segs (S n) M (fun _ => None) (w64 a)); [exact H| |].
  - rewrite w64_unsigned, mod_small_u64 by lia. rewrite <- two64_eq. lia.
  - intros x Hx. rewrite w64_unsigned, mod_small_u64 in Hx by lia. apply Hnone. lia.
Qed.

Definition range_writable_b (segs : list Segment) (lo : Z) (n : nat) : bool :=
  wseg_ok segs (w64 lo) n.

Lemma mem_wr_of_range_writable : forall segs lo n,
  range_writable_b segs lo n = true -> forall M, mem_wr segs M lo (Z.of_nat n).
Proof.
  intros segs lo n; revert lo; induction n as [|n IH]; intros lo H M i Hi; [lia|].
  unfold range_writable_b in H. cbn [wseg_ok] in H.
  destruct (find_segment segs (bv_unsigned (w64 lo)) 1) as [seg|] eqn:Hseg; [|discriminate].
  apply andb_true_iff in H as [H Hrec]. apply andb_true_iff in H as [Hw Hbyte].
  destruct (Z.eq_dec i 0) as [->|Hne].
  - rewrite Z.add_0_r. unfold wview.
    destruct (M (w64 lo)); [discriminate|]. rewrite Hseg, Hw.
    destruct (segment_byte_at _ _); [discriminate|discriminate Hbyte].
  - replace (lo + i) with ((lo + 1) + (i - 1)) by lia.
    apply (IH (lo + 1)); [|lia].
    unfold range_writable_b. replace (w64 (lo + 1)) with (w64 lo + 1)%bv; [exact Hrec|].
    rewrite word1_nat, w64_add_nat. reflexivity.
Qed.

Lemma mem_wr_of_range_writable_Z : forall segs lo len M,
  0 <= len -> range_writable_b segs lo (Z.to_nat len) = true -> mem_wr segs M lo len.
Proof.
  intros segs lo len M Hlen H.
  rewrite <- (Z2Nat.id len) by lia. apply mem_wr_of_range_writable. exact H.
Qed.


Definition zzero (M : mem) (a n : Z) : mem := apply_zeros M [(w64 a, w64 n)].

Lemma zzero_pt : forall M a n (x : word), zzero M a n x = zmem M (w64 a) (w64 n) x.
Proof.
  intros M a n x. unfold zzero, apply_zeros, zeros_cover, zmem. cbn [existsb fst snd].
  rewrite orb_false_r. reflexivity.
Qed.

Section ZeroFrames.
Variable segs : list Segment.

Lemma rdn_zzero_zmem : forall M a n (x : word) k,
  bv_unsigned x + Z.of_nat k <= 2 ^ 64 ->
  rdn segs (zzero M a n) x k = rdn segs (zmem M (w64 a) (w64 n)) x k.
Proof. intros M a n x k Hnw. apply rdn_ext; [exact Hnw|]. intros y _. apply zzero_pt. Qed.

Lemma mem_wr_zzero_mono : forall M a n a' len,
  mem_wr segs M a' len -> mem_wr segs (zzero M a n) a' len.
Proof.
  intros M a n a' len H i Hi. unfold wview. rewrite zzero_pt. unfold zmem. specialize (H i Hi). unfold wview in H.
  destruct (_ && _); [discriminate | exact H].
Qed.

Lemma rdn_zzero_frame : forall M a n a' (k : nat),
  zdisj a n a' (Z.of_nat k) -> 0 <= n < two64 ->
  rdn segs (zzero M a n) (w64 a') k = rdn segs M (w64 a') k.
Proof.
  intros M a n a' k (H1 & H2 & H3 & H4 & H5) Hn.
  pose proof (Nat2Z.is_nonneg k).
  rewrite rdn_zzero_zmem by (rewrite !w64_unsigned, !mod_small_u64; rewrite ?two64_eq in *; lia).
  apply rdn_zmem_out; rewrite !w64_unsigned, !mod_small_u64; lia.
Qed.

Lemma mem_is_zzero_frame : forall M a n a' bs,
  mem_is segs M a' bs -> zdisj a n a' (Z.of_nat (length bs)) -> 0 <= n < two64 -> mem_is segs (zzero M a n) a' bs.
Proof. intros. unfold mem_is. rewrite rdn_zzero_frame; assumption. Qed.

Lemma mem_zero_zzero_frame : forall M a n a' len,
  mem_zero segs M a' len -> zdisj a n a' len -> 0 <= n < two64 -> mem_zero segs (zzero M a n) a' len.
Proof.
  intros M a n a' len Hz (H1 & H2 & H3 & H4 & H5) Hn i Hi. rewrite rdn_zzero_frame; [apply Hz; lia| |exact Hn].
  unfold zdisj. cbn [Z.of_nat]. lia.
Qed.

Lemma mem_u64_zzero_frame : forall M a n a' e,
  mem_u64 segs M a' e -> zdisj a n a' 8 -> 0 <= n < two64 -> mem_u64 segs (zzero M a n) a' e.
Proof. intros. unfold mem_u64 in *. apply mem_is_zzero_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
Lemma mem_u32_zzero_frame : forall M a n a' e,
  mem_u32 segs M a' e -> zdisj a n a' 4 -> 0 <= n < two64 -> mem_u32 segs (zzero M a n) a' e.
Proof. intros. unfold mem_u32 in *. apply mem_is_zzero_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
Lemma mem_u16_zzero_frame : forall M a n a' e,
  mem_u16 segs M a' e -> zdisj a n a' 2 -> 0 <= n < two64 -> mem_u16 segs (zzero M a n) a' e.
Proof. intros. unfold mem_u16 in *. apply mem_is_zzero_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
Lemma mem_u8_zzero_frame : forall M a n a' e,
  mem_u8 segs M a' e -> zdisj a n a' 1 -> 0 <= n < two64 -> mem_u8 segs (zzero M a n) a' e.
Proof. intros. unfold mem_u8 in *. apply mem_is_zzero_frame; rewrite ?length_Z_to_le_bytes'; assumption. Qed.

End ZeroFrames.


End FXG.
Ltac zmem_transport_zero M a n :=
  repeat match goal with
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u64_zzero_frame segs M a n a' e) in H; [|zdisj_tac|lia] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u32_zzero_frame segs M a n a' e) in H; [|zdisj_tac|lia] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u16_zzero_frame segs M a n a' e) in H; [|zdisj_tac|lia] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u8_zzero_frame segs M a n a' e) in H; [|zdisj_tac|lia] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      first [ apply (mem_is_zzero_frame segs M a n a' bs') in H; [|zdisj_tac|lia] | clear H ]
  | H : mem_zero ?segs M ?a' ?len |- _ =>
      first [ apply (mem_zero_zzero_frame segs M a n a' len) in H; [|zdisj_tac|lia] | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_zzero_mono segs M a n a' len) in H
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.
End ZSysLite.

Module IXfer.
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
Import ZStepAnd3More.ZStep ZStepAnd3More.ZMem ZPrune ZTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Definition zrng (a n : Z) : Prop := 0 <= a < two64 /\ a + n <= two64.

Lemma zdisj_of_rng : forall a n a' n',
  zrng a n -> zrng a' n' -> (a + n <= a' \/ a' + n' <= a) -> zdisj a n a' n'.
Proof. intros a n a' n' [H1 H2] [H3 H4] H5. exact (conj H1 (conj H2 (conj H3 (conj H4 H5)))). Qed.

Lemma zsep_sb : forall b o n o' n',
  ((o + n <=? o') || (o' + n' <=? o))%bool = true -> b + o + n <= b + o' \/ b + o' + n' <= b + o.
Proof. intros b o n o' n' H. apply orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; [left | right]; lia. Qed.
Lemma zsep_sb_l : forall b n o' n',
  ((n <=? o') || (o' + n' <=? 0))%bool = true -> b + n <= b + o' \/ b + o' + n' <= b.
Proof. intros b n o' n' H. apply orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; [left | right]; lia. Qed.
Lemma zsep_sb_r : forall b o n n',
  ((o + n <=? 0) || (n' <=? o))%bool = true -> b + o + n <= b \/ b + n' <= b + o.
Proof. intros b o n n' H. apply orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; [left | right]; lia. Qed.

End FXG.
Ltac zsep_fast :=
  lazymatch goal with
  | |- ?a + ?n <= ?a' \/ ?a' + ?n' <= ?a =>
      lazymatch is_zlit_b n with true =>
      lazymatch is_zlit_b n' with true =>
      lazymatch zbase_off a with (?b, ?o) =>
      lazymatch zbase_off a' with (?b', ?o') =>
        constr_eq b b';
        lazymatch eval cbv in (orb (Z.leb (o + n) o') (Z.leb (o' + n') o)) with
        | true => first [ exact (zsep_sb b o n o' n' eq_refl) | exact (zsep_sb_l b n o' n' eq_refl) | exact (zsep_sb_r b o n n' eq_refl) ]
        end
      end end end end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zsep_overlap :=
  lazymatch goal with
  | |- ?a + ?n <= ?a' \/ ?a' + ?n' <= ?a =>
      lazymatch is_zlit_b n with true =>
      lazymatch is_zlit_b n' with true =>
      lazymatch zbase_off a with (?b, ?o) =>
      lazymatch zbase_off a' with (?b', ?o') =>
        constr_eq b b';
        lazymatch eval cbv in (orb (Z.leb (o + n) o') (Z.leb (o' + n') o)) with false => idtac end
      end end end end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zrng_ensure a' n' :=
  lazymatch goal with
  | _ : zrng a' n' |- _ => idtac
  | _ => try (let Z := fresh "ZRg" in assert (Z : zrng a' n') by (unfold zrng; zlia))
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zxfer_pre a bs :=
  try (let R := fresh "ZRs" in assert (R : zrng a (Z.of_nat (length bs))) by (unfold zrng; zlen_norm; zlia)).
Ltac zxfer_post a :=
  repeat match goal with H : zrng a (Z.of_nat (length _)) |- _ => clear H end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zdisj_x stock :=
  lazymatch goal with
  | |- zdisj ?a ?n ?a' ?n' =>
      lazymatch goal with
      | Ra : zrng a n, Ra' : zrng a' n' |- _ =>
          refine (zdisj_of_rng a n a' n' Ra Ra' _);
          repeat match goal with
          | |- context [Z.of_nat (@length ?A (Z_to_le_bytes ?k ?v))] =>
              let m := eval cbv in (Z.of_nat k) in
              change_no_check (Z.of_nat (@length A (Z_to_le_bytes k v))) with m
          end;
          first [ zsep_fast | (tryif zsep_overlap then fail else first [ zlia | zlen_norm; zlia ]) ]
      | |- _ => stock
      end
  | |- _ => stock
  end.
End IXfer.
