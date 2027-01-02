(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12. Share the frame and its composition proof. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZCallL.v, SHA-256
   0b24bd1a0f6e3c86c8a04c75338bbfdf30d96e01b49abc9260c6e702fdddef61 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZArr.v, SHA-256
   fa52ffd133886304b40cba87c4c5f45a6f5529d034c4f8aca2ed0439ab0ea305 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZArr4.v, SHA-256
   e8aa003908253cb7770c7d44ef3823c553daa473a37d6117af606be6bd8a4272; 3 files joined in one, each a module with its old
   name; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZCallLAnd2More.v, SHA-256
   ae18d86cc34ddd86effb690426413fdc9d7cfcb63512a8cebd3c257cfcd5ac1e; 3 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/IK/ZArrAnd2More.v, SHA-256
   fa719f11eb2df8951e71ad950be87a7a5074bdec257da1c4804a631089e9609f; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them ZArrAnd2More.<module>: ZCallL, ZArr,
   ZArr4. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool omega.PreOmega.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr
  Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec StoreOkAnd2More TraceLemmas_Files TraceLemmas_MmapAndAllocSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require ZSysLiteAndIXfer
  ZCall
  ZStepAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require
  InflateState.

Module ZCallL.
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
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_MmapAndAllocSim.AllocSim.
Import ZSysLiteAndIXfer.ZSysLite ZCall.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Fixpoint outside_all (x : Z) (rs : list (Z * Z)) : Prop :=
  match rs with
  | [] => True
  | (lo, n) :: rs' => ~ (lo <= x < lo + n) /\ outside_all x rs'
  end.

Fixpoint disj_all (a n : Z) (rs : list (Z * Z)) : Prop :=
  match rs with
  | [] => True
  | (lo, len) :: rs' => (a + n <= lo \/ lo + len <= a) /\ disj_all a n rs'
  end.

Fixpoint in_some (a n : Z) (rs : list (Z * Z)) : Prop :=
  match rs with
  | [] => False
  | (lo, len) :: rs' => (lo <= a /\ a + n <= lo + len) \/ in_some a n rs'
  end.

Fixpoint ranges_ok (rs : list (Z * Z)) : Prop :=
  match rs with
  | [] => True
  | (lo, len) :: rs' => 0 <= lo /\ lo + len <= two64 /\ ranges_ok rs'
  end.

Lemma disj_outside : forall a n rs x, disj_all a n rs -> a <= x < a + n -> outside_all x rs.
Proof.
  intros a n rs x. induction rs as [|[lo len] rs IH]; cbn; intros H Hx; [exact I|].
  destruct H as [H1 H2]. split; [lia | apply IH; assumption].
Qed.

Lemma in_some_not_outside : forall a n rs x, in_some a n rs -> a <= x < a + n -> ~ outside_all x rs.
Proof.
  intros a n rs x. induction rs as [|[lo len] rs IH]; cbn; intros H Hx; [exact (fun _ => H)|].
  intros [H1 H2]. destruct H as [H|H]; [lia | exact (IH H Hx H2)].
Qed.

Definition magreeL (M0 M : mem) (rs : list (Z * Z)) : Prop :=
  ProtectedAnd6More.Protected.keeps (fun a => outside_all a rs) M0 M.

Lemma magreeL_refl : forall M rs, magreeL M M rs.
Proof. intros M rs x _. reflexivity. Qed.

Definition mpostL (segs : list Segment) (M X : mem) (rs : list (Z * Z)) : Prop :=
  ProtectedAnd6More.Regions.retained (mem_wr segs) M X (magreeL M X rs).

Lemma mpostL_refl : forall segs M rs, mpostL segs M M rs.
Proof. intros. split; [apply magreeL_refl | auto]. Qed.

Lemma mpostL_trans : forall segs M1 M2 M3 rs,
  mpostL segs M1 M2 rs -> mpostL segs M2 M3 rs -> mpostL segs M1 M3 rs.
Proof. intros segs M N P rs. exact (ProtectedAnd6More.Regions.trans_many (mem_wr segs) M N P (fun a => outside_all a
  rs)). Qed.

Definition wb_stableL (Fr : mem -> Prop) (rs : list (Z * Z)) : Prop :=
  forall M a bs, framed Fr M -> in_some a (Z.of_nat (length bs)) rs -> framed Fr (wbytes M (w64 a) bs).

Lemma mpostL_stable : forall segs M0 rs, ranges_ok rs ->
  wb_stableL (fun M => mpostL segs M0 M rs) rs.
Proof.
  intros segs M0 rs Hok M a bs [HA HW] Hin. unfold framed. split.
  - intros x Hx.
    assert (Hb : 0 <= a /\ a + Z.of_nat (length bs) <= two64).
    { clear HA HW Hx. induction rs as [|[lo len] rs IH]; cbn in *; [destruct Hin|].
      destruct Hok as (O1 & O2 & O3). destruct Hin as [Hin|Hin]; [lia | apply IH; assumption]. }
    rewrite wbytes_out; [apply HA; exact Hx | lia | lia |].
    intros Hxin. exact (in_some_not_outside _ _ _ _ Hin Hxin Hx).
  - intros a' n' H. apply mem_wr_frame. apply HW. exact H.
Qed.

Section Facts.
Variable segs : list Segment.

Lemma mem_is_magreeL : forall M0 M rs a bs,
  magreeL M0 M rs -> mem_is segs M0 a bs ->
  0 <= a -> a + Z.of_nat (length bs) <= two64 -> disj_all a (Z.of_nat (length bs)) rs ->
  mem_is segs M a bs.
Proof.
  intros M0 M rs a bs HA H Ha Hn Hd. unfold mem_is in *.
  destruct bs as [|b bs']; [reflexivity|].
  assert (a < two64) by (cbn [length] in Hn; lia).
  rewrite (rdn_ext segs (length (b :: bs')) M M0 (w64 a)); [exact H| |];
    rewrite w64_unsigned, mod_small_u64 by lia; [rewrite <- two64_eq; lia|].
  intros x Hx. apply HA. eapply disj_outside; [exact Hd | lia].
Qed.

Lemma mem_u64_magreeL : forall M0 M rs a e,
  magreeL M0 M rs -> mem_u64 segs M0 a e -> 0 <= a -> a + 8 <= two64 -> disj_all a 8 rs -> mem_u64 segs M a e.
Proof. intros. unfold mem_u64 in *. eapply mem_is_magreeL; try eassumption; rewrite length_Z_to_le_bytes; assumption. Qed.
Lemma mem_u32_magreeL : forall M0 M rs a e,
  magreeL M0 M rs -> mem_u32 segs M0 a e -> 0 <= a -> a + 4 <= two64 -> disj_all a 4 rs -> mem_u32 segs M a e.
Proof. intros. unfold mem_u32 in *. eapply mem_is_magreeL; try eassumption; rewrite length_Z_to_le_bytes; assumption. Qed.
Lemma mem_u16_magreeL : forall M0 M rs a e,
  magreeL M0 M rs -> mem_u16 segs M0 a e -> 0 <= a -> a + 2 <= two64 -> disj_all a 2 rs -> mem_u16 segs M a e.
Proof. intros. unfold mem_u16 in *. eapply mem_is_magreeL; try eassumption; rewrite length_Z_to_le_bytes; assumption. Qed.
Lemma mem_u8_magreeL : forall M0 M rs a e,
  magreeL M0 M rs -> mem_u8 segs M0 a e -> 0 <= a -> a + 1 <= two64 -> disj_all a 1 rs -> mem_u8 segs M a e.
Proof. intros. unfold mem_u8 in *. eapply mem_is_magreeL; try eassumption; rewrite length_Z_to_le_bytes; assumption. Qed.

Lemma mem_zero_magreeL : forall M0 M rs a len,
  magreeL M0 M rs -> mem_zero segs M0 a len -> 0 <= a -> a + len <= two64 -> disj_all a len rs -> mem_zero segs M a len.
Proof.
  intros M0 M rs a len HA Hz Ha Hn Hd i Hi.
  pose proof (Hz i Hi) as Hb. change (mem_is segs M0 (a + i) [Z_to_bv 8 0]) in Hb.
  change (mem_is segs M (a + i) [Z_to_bv 8 0]).
  eapply mem_is_magreeL; [exact HA | exact Hb | lia | cbn [length Z.of_nat Pos.of_succ_nat]; lia |].
  cbn [length Z.of_nat Pos.of_succ_nat].
  clear Hz Hb HA. induction rs as [|[lo n] rs IH]; cbn in *; [exact I|]. destruct Hd as [H1 H2]. split; [lia | apply IH; exact H2].
Qed.

End Facts.

Lemma framed_mpostL_trans : forall segs M0 Mo Mn rs rs',
  framed (fun X => mpostL segs M0 X rs) Mo -> mpostL segs Mo Mn rs' ->
  (forall x, outside_all x rs -> outside_all x rs') ->
  framed (fun X => mpostL segs M0 X rs) Mn.
Proof.
  intros segs M0 Mo Mn rs rs' [HF HWF] [HA HW] Himp. unfold framed. split; [| auto].
  intros x Hx. rewrite (HA x (Himp _ Hx)). apply HF. exact Hx.
Qed.

Fixpoint ranges_within (rs' rs : list (Z * Z)) : Prop :=
  match rs' with
  | [] => True
  | (lo, n) :: r => in_some lo n rs /\ ranges_within r rs
  end.

Lemma ranges_within_outside : forall rs' rs x,
  ranges_within rs' rs -> outside_all x rs -> outside_all x rs'.
Proof.
  intros rs' rs x. induction rs' as [|[lo n] r IH]; cbn; intros Hw Hx; [exact I|].
  destruct Hw as [Hin Hw]. split; [| apply IH; assumption].
  intros Hxin. exact (in_some_not_outside _ _ _ _ Hin Hxin Hx).
Qed.

Lemma mem_u64_magreeL1 : forall segs M0 M rs a e,
  magreeL M0 M rs -> mem_u64 segs M0 a e -> (0 <= a /\ a + 8 <= two64 /\ disj_all a 8 rs) -> mem_u64 segs M a e.
Proof. intros segs M0 M rs a e HA H (H1 & H2 & H3). exact (mem_u64_magreeL segs M0 M rs a e HA H H1 H2 H3). Qed.
Lemma mem_u32_magreeL1 : forall segs M0 M rs a e,
  magreeL M0 M rs -> mem_u32 segs M0 a e -> (0 <= a /\ a + 4 <= two64 /\ disj_all a 4 rs) -> mem_u32 segs M a e.
Proof. intros segs M0 M rs a e HA H (H1 & H2 & H3). exact (mem_u32_magreeL segs M0 M rs a e HA H H1 H2 H3). Qed.
Lemma mem_u16_magreeL1 : forall segs M0 M rs a e,
  magreeL M0 M rs -> mem_u16 segs M0 a e -> (0 <= a /\ a + 2 <= two64 /\ disj_all a 2 rs) -> mem_u16 segs M a e.
Proof. intros segs M0 M rs a e HA H (H1 & H2 & H3). exact (mem_u16_magreeL segs M0 M rs a e HA H H1 H2 H3). Qed.
Lemma mem_u8_magreeL1 : forall segs M0 M rs a e,
  magreeL M0 M rs -> mem_u8 segs M0 a e -> (0 <= a /\ a + 1 <= two64 /\ disj_all a 1 rs) -> mem_u8 segs M a e.
Proof. intros segs M0 M rs a e HA H (H1 & H2 & H3). exact (mem_u8_magreeL segs M0 M rs a e HA H H1 H2 H3). Qed.
Lemma mem_is_magreeL1 : forall segs M0 M rs a bs,
  magreeL M0 M rs -> mem_is segs M0 a bs ->
  (0 <= a /\ a + Z.of_nat (length bs) <= two64 /\ disj_all a (Z.of_nat (length bs)) rs) -> mem_is segs M a bs.
Proof. intros segs M0 M rs a bs HA H (H1 & H2 & H3). exact (mem_is_magreeL segs M0 M rs a bs HA H H1 H2 H3). Qed.
Lemma mem_zero_magreeL1 : forall segs M0 M rs a len,
  magreeL M0 M rs -> mem_zero segs M0 a len -> (0 <= a /\ a + len <= two64 /\ disj_all a len rs) -> mem_zero segs M a len.
Proof. intros segs M0 M rs a len HA H (H1 & H2 & H3). exact (mem_zero_magreeL segs M0 M rs a len HA H H1 H2 H3). Qed.

End FXG.
Ltac zconj_nf t :=
  let t1 := eval hnf in t in
  lazymatch t1 with
  | ?P /\ ?rest => let r := zconj_nf rest in constr:(P /\ r)
  | _ => t1
  end.
Ltac zconj_norm := lazymatch goal with |- ?G => let G' := zconj_nf G in change G' end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
End FXG.
Ltac zhead_cl a :=
  lazymatch a with
  | ?x + _ => zhead_cl x
  | ?x - _ => zhead_cl x
  | ?x => x
  end.
Ltac in_some_hd_pass :=
  lazymatch goal with
  | |- (?lo <= ?a /\ _) \/ _ =>
      let ha := zhead_cl a in let hl := zhead_cl lo in
      first [ constr_eq ha hl; left; zlia | right; in_some_hd_pass ]
  end.
Ltac in_some_tac := solve [ hnf; cbn [in_some]; zprune; first [ in_some_hd_pass | repeat first [ left; zlia | right ] ] ].
Ltac disj_all_tac := solve [ zconj_norm; zlia ].
Ltac ranges_ok_tac := solve [ zconj_norm; zlia ].
Ltac ranges_within_tac := solve [ hnf; cbn [ranges_within]; zprune; repeat split; try exact I; in_some_tac ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
End FXG.
Ltac zsideL :=
  lazymatch goal with
  | |- ?A /\ ?B /\ disj_all ?a ?n ?rs =>
      let d := zconj_nf constr:(disj_all a n rs) in change (A /\ B /\ d)
  | |- _ => idtac
  end;
  zlen_norm; zlia.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zreattachL_extra HA Mo Mn := idtac.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zreattachL HP :=
  let HA := fresh "HA" in let HW := fresh "HW" in
  destruct HP as [HA HW];
  lazymatch type of HA with magreeL ?Mo ?Mn ?rs =>
  repeat match goal with
  | H : mem_u64 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u64_magreeL1 segs Mo Mn rs a e HA) in H; [|solve [zsideL]]
            | idtac "zreattachL: dropped u64 fact at" a; clear H ]
  | H : mem_u32 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u32_magreeL1 segs Mo Mn rs a e HA) in H; [|solve [zsideL]]
            | idtac "zreattachL: dropped u32 fact at" a; clear H ]
  | H : mem_u16 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u16_magreeL1 segs Mo Mn rs a e HA) in H; [|solve [zsideL]]
            | idtac "zreattachL: dropped u16 fact at" a; clear H ]
  | H : mem_u8 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u8_magreeL1 segs Mo Mn rs a e HA) in H; [|solve [zsideL]]
            | idtac "zreattachL: dropped u8 fact at" a; clear H ]
  | H : mem_is ?segs Mo ?a ?bs |- _ =>
      first [ apply (mem_is_magreeL1 segs Mo Mn rs a bs HA) in H; [|solve [zsideL]]
            | idtac "zreattachL: dropped mem_is fact at" a; clear H ]
  | H : mem_zero ?segs Mo ?a ?len |- _ =>
      first [ apply (mem_zero_magreeL1 segs Mo Mn rs a len HA) in H; [|solve [zsideL]]
            | idtac "zreattachL: dropped mem_zero fact at" a; clear H ]
  | H : framed (fun X => mpostL _ _ X _) Mo |- _ =>
      first [ let H' := fresh in
              pose proof (framed_mpostL_trans _ _ Mo Mn _ _ H (conj HA HW)
                            ltac:(intros x Hx; eapply ranges_within_outside; [| exact Hx]; ranges_within_tac)) as H';
              clear H; rename H' into H
            | idtac "zreattachL: could not transfer framed mpostL"; clear H ]
  | H : mem_wr ?segs Mo ?a ?n |- _ => apply (HW a n) in H
  end; zreattachL_extra HA Mo Mn; clear HA HW; try clear Mo end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Ltac zderiveL HAG SF name :=
  lazymatch type of HAG with framed (fun X => mpostL ?segs ?M0 X ?rs) ?Mc =>
  lazymatch type of SF with
  | mem_u64 _ M0 ?a ?e => pose proof (mem_u64_magreeL1 segs M0 Mc rs a e (proj1 HAG) SF ltac:(solve [zsideL])) as name
  | mem_u32 _ M0 ?a ?e => pose proof (mem_u32_magreeL1 segs M0 Mc rs a e (proj1 HAG) SF ltac:(solve [zsideL])) as name
  | mem_u8 _ M0 ?a ?e => pose proof (mem_u8_magreeL1 segs M0 Mc rs a e (proj1 HAG) SF ltac:(solve [zsideL])) as name
  | mem_is _ M0 ?a ?bs => pose proof (mem_is_magreeL1 segs M0 Mc rs a bs (proj1 HAG) SF ltac:(solve [zsideL])) as name
  | mem_zero _ M0 ?a ?len => pose proof (mem_zero_magreeL1 segs M0 Mc rs a len (proj1 HAG) SF ltac:(solve [zsideL])) as name
  end end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma zzero_out : forall M a n (x : word), 0 <= a -> a + n < two64 -> 0 <= n ->
  ~ (a <= bv_unsigned x < a + n) -> zzero M a n x = M x.
Proof.
  intros M a n x Ha Han Hn Hx. rewrite zzero_pt. unfold zmem.
  rewrite !w64_unsigned, !mod_small_u64 by lia.
  destruct ((a <=? bv_unsigned x) && (bv_unsigned x <? a + n)) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. apply Hx. lia.
Qed.

Lemma framed_mpostL_weaken : forall segs M M0 rs rs',
  ranges_within rs rs' ->
  framed (fun X => mpostL segs M X rs) M0 ->
  framed (fun X => mpostL segs M X rs') M0.
Proof.
  intros segs M M0 rs rs' Hw [HA HW]. unfold framed. split; [| exact HW].
  intros x Hx. apply HA. eapply ranges_within_outside; eassumption.
Qed.

End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.



Lemma mem_u16_magree : forall segs M0 M lo1 hi1 lo2 hi2 a e,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_u16 segs M0 a e ->
  0 <= a -> a + 2 <= two64 ->
  (a + 2 <= lo1 \/ hi1 <= a) -> (a + 2 <= lo2 \/ hi2 <= a) ->
  mem_u16 segs M a e.
Proof. intros. unfold mem_u16 in *. eapply mem_is_magree; try eassumption; rewrite length_Z_to_le_bytes; lia. Qed.

Lemma mem_u8_magree : forall segs M0 M lo1 hi1 lo2 hi2 a e,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_u8 segs M0 a e ->
  0 <= a -> a + 1 <= two64 ->
  (a + 1 <= lo1 \/ hi1 <= a) -> (a + 1 <= lo2 \/ hi2 <= a) ->
  mem_u8 segs M a e.
Proof. intros. unfold mem_u8 in *. eapply mem_is_magree; try eassumption; rewrite length_Z_to_le_bytes; lia. Qed.

Lemma mem_zero_magree : forall segs M0 M lo1 hi1 lo2 hi2 a len,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_zero segs M0 a len ->
  0 <= a -> a + len <= two64 ->
  (a + len <= lo1 \/ hi1 <= a) -> (a + len <= lo2 \/ hi2 <= a) ->
  mem_zero segs M a len.
Proof.
  intros segs M0 M lo1 hi1 lo2 hi2 a len HA Hz Ha Hn H1 H2 i Hi.
  pose proof (Hz i Hi) as Hb. change (mem_is segs M0 (a + i) [Z_to_bv 8 0]) in Hb.
  change (mem_is segs M (a + i) [Z_to_bv 8 0]).
  eapply mem_is_magree; [exact HA | exact Hb | lia | cbn [length Z.of_nat Pos.of_succ_nat]; lia | cbn [length Z.of_nat Pos.of_succ_nat]; lia | cbn [length Z.of_nat Pos.of_succ_nat]; lia].
Qed.

Lemma framed_mpostL_trans2 : forall segs M0 Mo Mn rs a1 b1 a2 b2,
  framed (fun X => mpostL segs M0 X rs) Mo -> mpost segs Mo Mn a1 b1 a2 b2 ->
  in_some a1 (b1 - a1) rs \/ b1 <= a1 -> in_some a2 (b2 - a2) rs \/ b2 <= a2 ->
  framed (fun X => mpostL segs M0 X rs) Mn.
Proof.
  intros segs M0 Mo Mn rs a1 b1 a2 b2 [HF HWF] [HA HW] H1 H2. unfold framed. split; [| auto].
  intros x Hx. rewrite (HA x).
  - apply HF. exact Hx.
  - destruct H1 as [H1|H1]; [| lia]. intros Hin. exact (in_some_not_outside _ _ _ (bv_unsigned x) H1 ltac:(lia) Hx).
  - destruct H2 as [H2|H2]; [| lia]. intros Hin. exact (in_some_not_outside _ _ _ (bv_unsigned x) H2 ltac:(lia) Hx).
Qed.

End FXG.
Ltac zreattach_extra HA Mo Mn := idtac.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma mem_u64_magree1 : forall segs M0 M lo1 hi1 lo2 hi2 a e,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_u64 segs M0 a e ->
  (0 <= a /\ a + 8 <= two64 /\ (a + 8 <= lo1 \/ hi1 <= a) /\ (a + 8 <= lo2 \/ hi2 <= a)) ->
  mem_u64 segs M a e.
Proof. intros segs M0 M lo1 hi1 lo2 hi2 a e HA H (H1 & H2 & H3 & H4). exact (mem_u64_magree segs M0 M lo1 hi1 lo2 hi2 a e HA H H1 H2 H3 H4). Qed.
Lemma mem_u32_magree1 : forall segs M0 M lo1 hi1 lo2 hi2 a e,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_u32 segs M0 a e ->
  (0 <= a /\ a + 4 <= two64 /\ (a + 4 <= lo1 \/ hi1 <= a) /\ (a + 4 <= lo2 \/ hi2 <= a)) ->
  mem_u32 segs M a e.
Proof. intros segs M0 M lo1 hi1 lo2 hi2 a e HA H (H1 & H2 & H3 & H4). exact (mem_u32_magree segs M0 M lo1 hi1 lo2 hi2 a e HA H H1 H2 H3 H4). Qed.
Lemma mem_u16_magree1 : forall segs M0 M lo1 hi1 lo2 hi2 a e,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_u16 segs M0 a e ->
  (0 <= a /\ a + 2 <= two64 /\ (a + 2 <= lo1 \/ hi1 <= a) /\ (a + 2 <= lo2 \/ hi2 <= a)) ->
  mem_u16 segs M a e.
Proof. intros segs M0 M lo1 hi1 lo2 hi2 a e HA H (H1 & H2 & H3 & H4). exact (mem_u16_magree segs M0 M lo1 hi1 lo2 hi2 a e HA H H1 H2 H3 H4). Qed.
Lemma mem_u8_magree1 : forall segs M0 M lo1 hi1 lo2 hi2 a e,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_u8 segs M0 a e ->
  (0 <= a /\ a + 1 <= two64 /\ (a + 1 <= lo1 \/ hi1 <= a) /\ (a + 1 <= lo2 \/ hi2 <= a)) ->
  mem_u8 segs M a e.
Proof. intros segs M0 M lo1 hi1 lo2 hi2 a e HA H (H1 & H2 & H3 & H4). exact (mem_u8_magree segs M0 M lo1 hi1 lo2 hi2 a e HA H H1 H2 H3 H4). Qed.
Lemma mem_is_magree1 : forall segs M0 M lo1 hi1 lo2 hi2 a bs,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_is segs M0 a bs ->
  (0 <= a /\ a + Z.of_nat (length bs) <= two64 /\ (a + Z.of_nat (length bs) <= lo1 \/ hi1 <= a) /\ (a + Z.of_nat (length bs) <= lo2 \/ hi2 <= a)) ->
  mem_is segs M a bs.
Proof. intros segs M0 M lo1 hi1 lo2 hi2 a bs HA H (H1 & H2 & H3 & H4). exact (mem_is_magree segs M0 M lo1 hi1 lo2 hi2 a bs HA H H1 H2 H3 H4). Qed.
Lemma mem_zero_magree1 : forall segs M0 M lo1 hi1 lo2 hi2 a len,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_zero segs M0 a len ->
  (0 <= a /\ a + len <= two64 /\ (a + len <= lo1 \/ hi1 <= a) /\ (a + len <= lo2 \/ hi2 <= a)) ->
  mem_zero segs M a len.
Proof. intros segs M0 M lo1 hi1 lo2 hi2 a len HA H (H1 & H2 & H3 & H4). exact (mem_zero_magree segs M0 M lo1 hi1 lo2 hi2 a len HA H H1 H2 H3 H4). Qed.

End FXG.
Ltac zside2 := zlen_norm; zlia.
Ltac zreattach HP ::=
  let HA := fresh "HA" in let HW := fresh "HW" in
  destruct HP as [HA HW];
  lazymatch type of HA with magree ?Mo ?Mn _ _ _ _ =>
  repeat match goal with
  | H : mem_u64 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u64_magree1 segs Mo Mn _ _ _ _ a e HA) in H; [|solve [zside2]]
            | idtac "zreattach: dropped u64 fact at" a; clear H ]
  | H : mem_u32 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u32_magree1 segs Mo Mn _ _ _ _ a e HA) in H; [|solve [zside2]]
            | idtac "zreattach: dropped u32 fact at" a; clear H ]
  | H : mem_u16 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u16_magree1 segs Mo Mn _ _ _ _ a e HA) in H; [|solve [zside2]]
            | idtac "zreattach: dropped u16 fact at" a; clear H ]
  | H : mem_u8 ?segs Mo ?a ?e |- _ =>
      first [ apply (mem_u8_magree1 segs Mo Mn _ _ _ _ a e HA) in H; [|solve [zside2]]
            | idtac "zreattach: dropped u8 fact at" a; clear H ]
  | H : mem_is ?segs Mo ?a ?bs |- _ =>
      first [ apply (mem_is_magree1 segs Mo Mn _ _ _ _ a bs HA) in H; [|solve [zside2]]
            | idtac "zreattach: dropped mem_is fact at" a; clear H ]
  | H : mem_zero ?segs Mo ?a ?len |- _ =>
      first [ apply (mem_zero_magree1 segs Mo Mn _ _ _ _ a len HA) in H; [|solve [zside2]]
            | idtac "zreattach: dropped mem_zero fact at" a; clear H ]
  | H : framed (fun X => mpostL _ _ X _) Mo |- _ =>
      first [ let H' := fresh in
              pose proof (framed_mpostL_trans2 _ _ Mo Mn _ _ _ _ _ H (conj HA HW)
                            ltac:(first [right; zlia | left; in_some_tac]) ltac:(first [right; zlia | left; in_some_tac])) as H';
              clear H; rename H' into H
            | idtac "zreattach: could not transfer framed mpostL"; clear H ]
  | H : framed _ Mo |- _ =>
      first [ let H' := fresh in
              pose proof (framed_mpost_trans _ _ Mo Mn _ _ _ _ _ _ _ _ H (conj HA HW) ltac:(zlia) ltac:(zlia)) as H';
              clear H; rename H' into H
            | idtac "zreattach: could not transfer framed mpost"; clear H ]
  | H : mem_wr ?segs Mo ?a ?n |- _ => apply (HW a n) in H
  end;
  zreattach_extra HA Mo Mn;
  clear HA HW; try clear Mo end.
End ZCallL.

Module ZArr.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.omega.PreOmega.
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
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_MmapAndAllocSim.AllocSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import ZSysLiteAndIXfer.ZSysLite ZCall ZCallL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Definition zfupd (f : Z -> Z) (i v : Z) : Z -> Z :=
  fun j => if Z.eqb j i then v else f j.

Lemma zfupd_same : forall f i v, zfupd f i v i = v.
Proof. intros. unfold zfupd. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma zfupd_other : forall f i v j, j <> i -> zfupd f i v j = f j.
Proof. intros f i v j H. unfold zfupd. rewrite (proj2 (Z.eqb_neq j i) H). reflexivity. Qed.

Definition cell_mod (k : Z) : Z := 2 ^ (8 * k).

Lemma Z_to_le_bytes_mod_cell : forall (k : Z) z, 0 <= k ->
  Z_to_le_bytes (Z.to_nat k) (z mod cell_mod k) = Z_to_le_bytes (Z.to_nat k) z.
Proof.
  intros k z Hk. unfold cell_mod.
  replace (z mod 2 ^ (8 * k)) with (bv_wrap (Z.to_N (8 * k)) z).
  - apply Z_to_le_bytes_wrap. lia.
  - unfold bv_wrap, bv_modulus. f_equal. f_equal. lia.
Qed.


Definition mem_arr (k : Z) (segs : list Segment) (M : mem) (base n : Z) (f : Z -> Z) : Prop :=
  0 <= base /\ 0 <= n /\ 0 < k /\ base + k * n <= two64 /\
  forall i, 0 <= i < n -> mem_is segs M (base + k * i) (Z_to_le_bytes (Z.to_nat k) (f i)).

Section Basic.
Variable segs : list Segment.

Lemma mem_arr_bounds : forall k M base n f,
  mem_arr k segs M base n f -> 0 <= base /\ 0 <= n /\ 0 < k /\ base + k * n <= two64.
Proof. intros k M base n f (A & B & C & D & _). auto. Qed.

Lemma mem_arr_get : forall k M base n f i,
  mem_arr k segs M base n f -> 0 <= i < n ->
  mem_is segs M (base + k * i) (Z_to_le_bytes (Z.to_nat k) (f i)).
Proof. intros k M base n f i (_ & _ & _ & _ & H) Hi. apply H. exact Hi. Qed.

Lemma mem_arr_rdn : forall k M base n f i a,
  mem_arr k segs M base n f -> 0 <= i < n -> a = base + k * i ->
  rdn segs M (w64 a) (Z.to_nat k) = Some (Z_to_le_bytes (Z.to_nat k) (f i)).
Proof.
  intros k M base n f i a H Hi ->. pose proof (mem_arr_get k M base n f i H Hi) as E.
  unfold mem_is in E. rewrite length_Z_to_le_bytes in E. exact E.
Qed.

Lemma mem_arr32_get : forall M base n f i,
  mem_arr 4 segs M base n f -> 0 <= i < n -> mem_u32 segs M (base + 4 * i) (f i).
Proof. intros. eapply mem_arr_get in H; eauto. Qed.
Lemma mem_arr64_get : forall M base n f i,
  mem_arr 8 segs M base n f -> 0 <= i < n -> mem_u64 segs M (base + 8 * i) (f i).
Proof. intros. eapply mem_arr_get in H; eauto. Qed.

Lemma mem_arr_ext : forall k M base n f g,
  mem_arr k segs M base n f -> (forall i, 0 <= i < n -> f i = g i) -> mem_arr k segs M base n g.
Proof.
  intros k M base n f g (A & B & C & D & H) E. repeat split; try assumption.
  intros i Hi. rewrite <- (E i Hi). apply H. exact Hi.
Qed.

Lemma mem_arr_ext_mod : forall k M base n f g,
  mem_arr k segs M base n f -> (forall i, 0 <= i < n -> f i mod cell_mod k = g i mod cell_mod k) ->
  mem_arr k segs M base n g.
Proof.
  intros k M base n f g (A & B & C & D & H) E. repeat split; try assumption.
  intros i Hi. rewrite <- (Z_to_le_bytes_mod_cell k (g i)), <- (E i Hi), Z_to_le_bytes_mod_cell by lia.
  apply H. exact Hi.
Qed.

Lemma mem_arr_nil : forall k M base f, 0 <= base <= two64 -> 0 < k -> mem_arr k segs M base 0 f.
Proof. intros k M base f Hb Hk. repeat split; try lia. Qed.

Lemma mem_arr_of_elems : forall k M base n f,
  0 <= base -> 0 <= n -> 0 < k -> base + k * n <= two64 ->
  (forall i, 0 <= i < n -> mem_is segs M (base + k * i) (Z_to_le_bytes (Z.to_nat k) (f i))) ->
  mem_arr k segs M base n f.
Proof. intros. repeat split; assumption. Qed.

Lemma mem_arr8_of_bytes : forall M base (bs : list byte),
  mem_is segs M base bs -> 0 <= base -> base + Z.of_nat (length bs) <= two64 ->
  mem_arr 1 segs M base (Z.of_nat (length bs)) (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros M base bs H Hb Hn. repeat split; try lia.
  intros i Hi. unfold mem_is. change (Z.to_nat 1) with 1%nat. cbn [Z_to_le_bytes length].
  rewrite Z_to_bv_bv_unsigned. replace (base + 1 * i) with (base + i) by lia.
  apply (mem_is_byte segs M base bs i H). lia.
Qed.

Definition le_cell (k : Z) (bs : list byte) (i : Z) : Z :=
  bytes_le_to_Z (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs)).

Lemma lor_shiftl8_mod : forall (b : byte) z, 0 <= z ->
  Z.lor (bv_unsigned b) (Z.shiftl z 8) mod 256 = bv_unsigned b.
Proof.
  intros b z Hz. pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R.
  change 256 with (2 ^ 8). rewrite <- Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lor_spec.
  destruct (Z.ltb_spec n 8).
  - rewrite Z.ones_spec_low, Z.shiftl_spec_low by lia. rewrite Bool.orb_false_r, Bool.andb_true_r. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite Bool.andb_false_r.
    symmetry. apply Z.bits_above_log2; [lia|].
    destruct (Z.eq_dec (bv_unsigned b) 0) as [->|]; [cbn; lia|].
    apply (Z.lt_le_trans _ 8); [|lia]. apply Z.log2_lt_pow2; [lia|]. change (2^8) with 256. lia.
Qed.

Lemma lor_shiftl8_shiftr : forall (b : byte) z, 0 <= z ->
  Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl z 8)) 8 = z.
Proof.
  intros b z Hz. pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R.
  rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
  replace (Z.shiftr (bv_unsigned b) 8) with 0; [apply Z.lor_0_l|].
  symmetry. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. change (2^8) with 256. lia.
Qed.

Lemma bytes_roundtrip : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bytes_le_to_Z_nonneg bs) as Hz. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    apply lor_shiftl8_mod. exact Hz.
  - rewrite lor_shiftl8_shiftr by exact Hz. exact IH.
Qed.

Lemma bytes_roundtrip_len : forall bs k, length bs = k -> Z_to_le_bytes k (bytes_le_to_Z bs) = bs.
Proof. intros bs k <-. apply bytes_roundtrip. Qed.

Lemma mem_arr_of_bytes : forall k M base n (bs : list byte),
  mem_is segs M base bs -> 0 < k -> 0 <= n -> Z.of_nat (length bs) = k * n ->
  0 <= base -> base + k * n <= two64 ->
  mem_arr k segs M base n (le_cell k bs).
Proof.
  intros k M base n bs H Hk Hn Hlen Hb Hbn. repeat split; try lia.
  intros i Hi. unfold le_cell, mem_is.
  assert (Hsub := mem_is_sub segs M base bs (k * i) (Z.to_nat k) H ltac:(nia) ltac:(nia)).
  assert (L : length (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs)) = Z.to_nat k).
  { rewrite length_firstn, length_skipn. nia. }
  rewrite (bytes_roundtrip_len _ _ L). rewrite L. exact Hsub.
Qed.

Lemma mem_arr_split : forall k M base n f m,
  mem_arr k segs M base n f -> 0 <= m <= n ->
  mem_arr k segs M base m f /\ mem_arr k segs M (base + k * m) (n - m) (fun j => f (m + j)).
Proof.
  intros k M base n f m (A & B & C & D & H) Hm. split.
  - repeat split; try lia; try nia. intros i Hi. apply H. lia.
  - repeat split; try nia. intros i Hi.
    replace (base + k * m + k * i) with (base + k * (m + i)) by lia. apply H. lia.
Qed.

Lemma mem_arr_join : forall k M base n m f g,
  mem_arr k segs M base m f -> mem_arr k segs M (base + k * m) (n - m) g -> 0 <= m <= n ->
  mem_arr k segs M base n (fun j => if j <? m then f j else g (j - m)).
Proof.
  intros k M base n m f g (A & B & C & D & H) (A' & B' & C' & D' & H') Hm. repeat split; try nia.
  intros i Hi. destruct (Z.ltb_spec i m).
  - apply H. lia.
  - replace (base + k * i) with (base + k * m + k * (i - m)) by lia. apply H'. lia.
Qed.

Lemma mem_arr_sub : forall k M base n f lo len,
  mem_arr k segs M base n f -> 0 <= lo -> 0 <= len -> lo + len <= n ->
  mem_arr k segs M (base + k * lo) len (fun j => f (lo + j)).
Proof.
  intros k M base n f lo len H Hlo Hlen Hhi.
  destruct (mem_arr_split k M base n f lo H ltac:(lia)) as [_ H2].
  destruct (mem_arr_split k M _ _ _ len H2 ltac:(lia)) as [H3 _]. exact H3.
Qed.

Fixpoint zseq (s : Z) (n : nat) : list Z :=
  match n with O => [] | S n' => s :: zseq (s + 1) n' end.

Lemma zseq_length : forall s n, length (zseq s n) = n.
Proof. intros s n. revert s. induction n; intros; cbn; [reflexivity|]. rewrite IHn. reflexivity. Qed.

Lemma mem_arr8_mem_is : forall M base n f,
  mem_arr 1 segs M base n f ->
  mem_is segs M base (map (fun j => Z_to_bv 8 (f j)) (zseq 0 (Z.to_nat n))).
Proof.
  intros M base n f (A & B & C & D & H).
  assert (G : forall (m : nat) s, 0 <= s -> s + Z.of_nat m <= n ->
            mem_is segs M (base + s) (map (fun j => Z_to_bv 8 (f j)) (zseq s m))).
  { induction m as [|m IH]; intros s Hs Hm.
    - unfold mem_is. reflexivity.
    - cbn [zseq map]. change (Z_to_bv 8 (f s) :: ?r) with ([Z_to_bv 8 (f s)] ++ r).
      apply mem_is_app.
      + replace (base + s) with (base + 1 * s) by lia. apply (H s). lia.
      + lazymatch goal with |- mem_is _ _ ?a _ => replace a with (base + (s + 1)) by (cbn; lia) end.
        apply IH; lia.
      + lia.
      + cbn [length]. rewrite length_map, zseq_length. lia. }
  replace base with (base + 0) by lia. apply G; lia.
Qed.

End Basic.

Section Stores.
Variable segs : list Segment.

Lemma mem_arr_upd : forall k M base n f a i v,
  mem_arr k segs M base n f -> a = base + k * i -> 0 <= i < n ->
  mem_arr k segs (wbytes M (w64 a) (Z_to_le_bytes (Z.to_nat k) v)) base n (zfupd f i v).
Proof.
  intros k M base n f a i v (A & B & C & D & H) -> Hi. repeat split; try assumption.
  intros j Hj. unfold zfupd. destruct (Z.eqb_spec j i) as [->|Hne].
  - apply mem_is_stored; rewrite ?length_Z_to_le_bytes; nia.
  - apply mem_is_frame; [apply H; exact Hj|].
    unfold zdisj. rewrite !length_Z_to_le_bytes. nia.
Qed.

Lemma mem_arr_frame : forall k M base n f a bs,
  mem_arr k segs M base n f ->
  zdisj a (Z.of_nat (length bs)) base (k * n) ->
  mem_arr k segs (wbytes M (w64 a) bs) base n f.
Proof.
  intros k M base n f a bs (A & B & C & D & H) Hd. repeat split; try assumption.
  intros j Hj. apply mem_is_frame; [apply H; exact Hj|].
  destruct Hd as (D1 & D2 & D3 & D4 & D5). unfold zdisj. rewrite length_Z_to_le_bytes. nia.
Qed.

Lemma mem_arr_magree : forall k M0 M lo1 hi1 lo2 hi2 base n f,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_arr k segs M0 base n f ->
  (base + k * n <= lo1 \/ hi1 <= base) -> (base + k * n <= lo2 \/ hi2 <= base) ->
  mem_arr k segs M base n f.
Proof.
  intros k M0 M lo1 hi1 lo2 hi2 base n f HA (A & B & C & D & H) H1 H2. repeat split; try assumption.
  intros j Hj. eapply mem_is_magree; [exact HA | apply H; exact Hj | nia | rewrite length_Z_to_le_bytes; nia | |];
    rewrite length_Z_to_le_bytes; nia.
Qed.

Lemma mem_arr_magreeL : forall k M0 M rs base n f,
  magreeL M0 M rs -> mem_arr k segs M0 base n f -> disj_all base (k * n) rs ->
  mem_arr k segs M base n f.
Proof.
  intros k M0 M rs base n f HA (A & B & C & D & H) Hd. repeat split; try assumption.
  intros j Hj. eapply mem_is_magreeL; [exact HA | apply H; exact Hj | nia | rewrite length_Z_to_le_bytes; nia |].
  rewrite length_Z_to_le_bytes.
  clear HA H. induction rs as [|[lo len] rs IH]; cbn in *; [exact I|].
  destruct Hd as [Hd1 Hd2]. split; [nia | apply IH; exact Hd2].
Qed.

End Stores.

Section Loads.
Variable segs : list Segment.

Lemma bytes_le_cell : forall k v, 0 <= k <= 8 ->
  bytes_le_to_Z (Z_to_le_bytes (Z.to_nat k) v) = v mod cell_mod k.
Proof.
  intros k v Hk. rewrite bytes_le_Z_to_le_any by lia. unfold cell_mod. f_equal. f_equal. lia.
Qed.

Lemma zu_ld_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 8 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 8 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_ld_u64; [exact F | exact E | exact D | exact Hh | | exact Hk].
  rewrite Heq. exact (mem_arr64_get segs M base n f i Ha Hi).
Qed.

Lemma zu_lwu_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i mod two32) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lwu_u32; [exact F | exact E | exact D | exact Hh | | exact Hk].
  rewrite Heq. exact (mem_arr32_get segs M base n f i Ha Hi).
Qed.

Lemma zu_lw_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 32 (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lw_u32; [exact F | exact E | exact D | exact Hh | | exact Hk].
  rewrite Heq. exact (mem_arr32_get segs M base n f i Ha Hi).
Qed.

Lemma zu_lhu_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i mod 65536) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lhu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 2 M base n f i _ Ha Hi eq_refl).
  - rewrite (bytes_le_cell 2) by lia. exact Hk.
Qed.

Lemma swrap16_mod : forall v, bv_swrap 16 (v mod 65536) = bv_swrap 16 v.
Proof. intros. change (v mod 65536) with (bv_wrap 16 v). apply bv_swrap_wrap. Qed.

Lemma zu_lh_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 16 (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lh; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 2 M base n f i _ Ha Hi eq_refl).
  - rewrite (bytes_le_cell 2), swrap16_mod by lia. exact Hk.
Qed.

Lemma zu_lbu_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 1 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 1 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i mod 256) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lbu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 1 M base n f i _ Ha Hi eq_refl).
  - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. exact Hk.
Qed.

Lemma swrap8_mod : forall v, bv_swrap 8 (v mod 256) = bv_swrap 8 v.
Proof. intros. change (v mod 256) with (bv_wrap 8 v). apply bv_swrap_wrap. Qed.

Lemma zu_lb_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 1 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 1 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 8 (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lb; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 1 M base n f i _ Ha Hi eq_refl).
  - unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite swrap8_mod. exact Hk.
Qed.

Lemma zu_lbu_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 1 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 1 * i -> 0 <= i < n ->
  0 <= f i < 256 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lbu_arr; try eassumption. rewrite Z.mod_small by exact Hr. exact Hk.
Qed.

Lemma zu_lhu_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  0 <= f i < 65536 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lhu_arr; try eassumption. rewrite Z.mod_small by exact Hr. exact Hk.
Qed.

Lemma zu_lh_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  -32768 <= f i < 32768 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lh_arr; try eassumption.
  rewrite bv_swrap_small by (change (bv_half_modulus 16) with 32768; lia). exact Hk.
Qed.

Lemma zu_lwu_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  0 <= f i < two32 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lwu_arr; try eassumption. rewrite Z.mod_small by exact Hr. exact Hk.
Qed.

Lemma zu_lw_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  -2147483648 <= f i < 2147483648 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lw_arr; try eassumption. rewrite swrap32_small by lia. exact Hk.
Qed.

End Loads.
End FXG.
End ZArr.

Module ZArr4.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import InflateState.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Import StoreOkAnd2More.StoreOk.
Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Import ZStepAnd3More.ZStep ZStepAnd3More.ZMem ZSysLiteAndIXfer.ZSysLite ZCall ZArr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.

Lemma code_op_eq : forall e, code_op e = e mod 256.
Proof. intros e. unfold code_op. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma code_bits_eq : forall e, code_bits e = (Z.shiftr e 8) mod 256.
Proof. intros e. unfold code_bits. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma code_val_eq : forall e, code_val e = (Z.shiftr e 16) mod 65536.
Proof. intros e. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma code_op_range : forall e, 0 <= code_op e < 256.
Proof. intros e. rewrite code_op_eq. apply Z.mod_pos_bound. lia. Qed.
Lemma code_bits_range : forall e, 0 <= code_bits e < 256.
Proof. intros e. rewrite code_bits_eq. apply Z.mod_pos_bound. lia. Qed.
Lemma code_val_range : forall e, 0 <= code_val e < 65536.
Proof. intros e. rewrite code_val_eq. apply Z.mod_pos_bound. lia. Qed.

Lemma le4_split : forall e,
  Z_to_le_bytes 4 e = Z_to_le_bytes 1 e ++ Z_to_le_bytes 1 (Z.shiftr e 8) ++ Z_to_le_bytes 2 (Z.shiftr e 16).
Proof.
  intros e. change 4%nat with (1 + (1 + 2))%nat. rewrite Z_to_le_bytes_add.
  change (8 * Z.of_nat 1) with 8. rewrite (Z_to_le_bytes_add 1 2).
  change (8 * Z.of_nat 1) with 8. rewrite Z.shiftr_shiftr by lia. reflexivity.
Qed.

Lemma Z_to_bv8_mod256 : forall v, Z_to_bv 8 (v mod 256) = Z_to_bv 8 v.
Proof.
  intros v. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
  apply Z.mod_mod. lia.
Qed.
Lemma Z_to_le_bytes_1_mod : forall v, Z_to_le_bytes 1 (v mod 256) = Z_to_le_bytes 1 v.
Proof. intros v. cbn [Z_to_le_bytes]. rewrite Z_to_bv8_mod256. reflexivity. Qed.
Lemma mod_mul_mod : forall v a b, 0 < a -> 0 < b -> (v mod (a * b)) mod a = v mod a.
Proof.
  intros v a b Ha Hb.
  rewrite (Z.rem_mul_r v a b) by lia.
  replace (v mod a + a * ((v / a) mod b)) with (v mod a + ((v / a) mod b) * a) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma Z_to_le_bytes_2_mod : forall v, Z_to_le_bytes 2 (v mod 65536) = Z_to_le_bytes 2 v.
Proof.
  intros v. cbn [Z_to_le_bytes]. f_equal.
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    change 65536 with (256 * 256). apply mod_mul_mod; lia.
  - f_equal. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    rewrite <- (Z_to_bv8_mod256 (v / 256)). rewrite <- (Z_to_bv8_mod256 (v mod 65536 / 256)). f_equal.
    change 65536 with (256 * 256).
    pose proof (Z.div_mod v (256 * 256) ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound v (256 * 256) ltac:(lia)) as B.
    set (q := v / (256 * 256)) in *. set (r := v mod (256 * 256)) in *.
    rewrite E. replace (256 * 256 * q + r) with (r + (256 * q) * 256) by lia.
    rewrite Z.div_add by lia. replace (r / 256 + 256 * q) with (r / 256 + q * 256) by lia.
    rewrite Z.mod_add by lia. reflexivity.
Qed.

Section A4.
Variable segs : list Segment.

Lemma mem_arr4_cells : forall M base n f i,
  mem_arr 4 segs M base n f -> 0 <= i < n ->
  mem_u8 segs M (base + 4 * i) (code_op (f i)) /\
  mem_u8 segs M (base + 4 * i + 1) (code_bits (f i)) /\
  mem_u16 segs M (base + 4 * i + 2) (code_val (f i)).
Proof.
  intros M base n f i Ha Hi.
  pose proof (mem_arr_get segs 4 M base n f i Ha Hi) as H. change (Z.to_nat 4) with 4%nat in H.
  rewrite le4_split in H.
  pose proof (mem_is_app_l segs M _ _ _ H) as H0.
  pose proof (mem_is_app_r segs M _ _ _ H) as H12. rewrite length_Z_to_le_bytes in H12. change (Z.of_nat 1) with 1 in H12.
  pose proof (mem_is_app_l segs M _ _ _ H12) as H1.
  pose proof (mem_is_app_r segs M _ _ _ H12) as H2. rewrite length_Z_to_le_bytes in H2. change (Z.of_nat 1) with 1 in H2.
  unfold mem_u8, mem_u16. rewrite code_op_eq, code_bits_eq, code_val_eq.
  rewrite Z_to_le_bytes_1_mod, Z_to_le_bytes_1_mod, Z_to_le_bytes_2_mod.
  replace (base + 4 * i + 2) with (base + 4 * i + 1 + 1) by lia.
  split; [exact H0 | split; [exact H1 | exact H2]].
Qed.

Lemma zu_lbu_arr4_op : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (code_op (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  destruct (mem_arr4_cells M base n f i Ha Hi) as (H0 & _ & _).
  eapply zu_lbu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. exact (mem_u8_rdn _ _ _ _ H0).
  - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite Z.mod_small by (apply code_op_range). exact Hk.
Qed.

Lemma zu_lbu_arr4_bits : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i + 1 -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (code_bits (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  destruct (mem_arr4_cells M base n f i Ha Hi) as (_ & H1 & _).
  eapply zu_lbu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. exact (mem_u8_rdn _ _ _ _ H1).
  - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite Z.mod_small by (apply code_bits_range). exact Hk.
Qed.

Lemma zu_lhu_arr4_val : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i + 2 -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (code_val (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  destruct (mem_arr4_cells M base n f i Ha Hi) as (_ & _ & H2).
  eapply zu_lhu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. exact (mem_u16_rdn _ _ _ _ H2).
  - pose proof (bytes_le_cell 2 (code_val (f i)) ltac:(lia)) as B. change (Z.to_nat 2) with 2%nat in B.
    rewrite B. unfold cell_mod. change (2 ^ (8 * 2)) with 65536.
    rewrite Z.mod_small by (apply code_val_range). exact Hk.
Qed.
Lemma le2_split : forall e, Z_to_le_bytes 2 e = Z_to_le_bytes 1 e ++ Z_to_le_bytes 1 (Z.shiftr e 8).
Proof.
  intros e. change 2%nat with (1 + 1)%nat. rewrite Z_to_le_bytes_add.
  change (8 * Z.of_nat 1) with 8. reflexivity.
Qed.

Lemma mem_arr2_lo8 : forall M base n f i,
  mem_arr 2 segs M base n f -> 0 <= i < n ->
  mem_u8 segs M (base + 2 * i) ((f i) mod 256).
Proof.
  intros M base n f i Ha Hi.
  pose proof (mem_arr_get segs 2 M base n f i Ha Hi) as H. change (Z.to_nat 2) with 2%nat in H.
  rewrite le2_split in H.
  pose proof (mem_is_app_l segs M _ _ _ H) as H0.
  unfold mem_u8. rewrite Z_to_le_bytes_1_mod. exact H0.
Qed.

Lemma zu_lbu_arr2_lo : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd ((f i) mod 256) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  pose proof (mem_arr2_lo8 M base n f i Ha Hi) as H0.
  eapply zu_lbu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. exact (mem_u8_rdn _ _ _ _ H0).
  - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite Z.mod_mod by lia. exact Hk.
Qed.
End A4.

Section A4W.
Variable segs : list Segment.

Lemma code_pack_small : forall op bits val, 0 <= op < 256 -> 0 <= bits < 256 -> 0 <= val < 65536 ->
  code_pack op bits val = op + 256 * bits + 65536 * val.
Proof.
  intros op bits val Ho Hb Hv. unfold code_pack, ZIface.wrap8, ZIface.wrap16.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  rewrite !Z.mod_small by lia. reflexivity.
Qed.

Lemma mem_arr4_pack : forall M a op bits val,
  mem_u8 segs M a op -> mem_u8 segs M (a + 1) bits -> mem_u16 segs M (a + 2) val ->
  0 <= a -> a + 4 <= two64 -> 0 <= op < 256 -> 0 <= bits < 256 -> 0 <= val < 65536 ->
  mem_is segs M a (Z_to_le_bytes 4 (code_pack op bits val)).
Proof.
  intros M a op bits val H0 H1 H2 Ha Ha4 Ho Hb Hv.
  rewrite le4_split. unfold mem_u8, mem_u16 in *.
  assert (E0 : Z_to_le_bytes 1 (code_pack op bits val) = Z_to_le_bytes 1 op).
  { rewrite <- (Z_to_le_bytes_1_mod (code_pack _ _ _)), <- (Z_to_le_bytes_1_mod op). f_equal.
    rewrite code_pack_small by lia. rewrite Z.mod_small with (a := op) by lia.
    replace (op + 256 * bits + 65536 * val) with (op + (bits + 256 * val) * 256) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (E1 : Z_to_le_bytes 1 (Z.shiftr (code_pack op bits val) 8) = Z_to_le_bytes 1 bits).
  { rewrite <- (Z_to_le_bytes_1_mod (Z.shiftr _ _)), <- (Z_to_le_bytes_1_mod bits). f_equal.
    rewrite code_pack_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (op + 256 * bits + 65536 * val) with (op + (bits + val * 256) * 256) by lia.
    rewrite Z.div_add by lia. rewrite (Z.div_small op 256) by lia. rewrite Z.add_0_l.
    rewrite Z.mod_add by lia. rewrite !Z.mod_small by lia. reflexivity. }
  assert (E2 : Z_to_le_bytes 2 (Z.shiftr (code_pack op bits val) 16) = Z_to_le_bytes 2 val).
  { f_equal. rewrite code_pack_small by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
    replace (op + 256 * bits + 65536 * val) with ((op + 256 * bits) + val * 65536) by lia.
    rewrite Z.div_add by lia. rewrite (Z.div_small (op + 256 * bits) 65536) by lia. lia. }
  rewrite E0, E1, E2.
  apply mem_is_app; [exact H0 | | lia | rewrite !length_app, !length_Z_to_le_bytes; cbn; lia].
  rewrite length_Z_to_le_bytes. change (Z.of_nat 1) with 1.
  apply mem_is_app; [exact H1 | | lia | rewrite !length_Z_to_le_bytes; cbn; lia].
  rewrite length_Z_to_le_bytes. change (Z.of_nat 1) with 1. replace (a + 1 + 1) with (a + 2) by lia. exact H2.
Qed.

Lemma arr4_hole : forall M base n f i,
  mem_arr 4 segs M base n f -> 0 <= i < n ->
  mem_arr 4 segs M base i f /\ mem_arr 4 segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)).
Proof.
  intros M base n f i H Hi.
  destruct (mem_arr_split segs 4 M base n f i H ltac:(lia)) as [H1 H23].
  destruct (mem_arr_split segs 4 M _ _ _ 1 H23 ltac:(lia)) as [_ H3].
  split; [exact H1|].
  replace (base + 4 * i + 4 * 1) with (base + 4 * (i + 1)) in H3 by lia.
  replace (n - i - 1) with (n - (i + 1)) in H3 by lia.
  eapply mem_arr_ext; [exact H3|]. intros j Hj. cbv beta. f_equal. lia.
Qed.

Lemma mem_arr4_fill : forall M base n f i v,
  mem_arr 4 segs M base i f ->
  mem_is segs M (base + 4 * i) (Z_to_le_bytes 4 v) ->
  mem_arr 4 segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => f (i + 1 + j)) ->
  0 <= i < n -> base + 4 * n <= two64 ->
  mem_arr 4 segs M base n (zfupd f i v).
Proof.
  intros M base n f i v H1 Hc H3 Hi Hn.
  pose proof (mem_arr_bounds _ _ _ _ _ _ H1) as (B0 & _).
  assert (H2 : mem_arr 4 segs M (base + 4 * i) (i + 1 - i) (fun j => zfupd f i v (i + j))).
  { split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros j Hj. replace j with 0 by lia. rewrite Z.mul_0_r, !Z.add_0_r. rewrite zfupd_same. exact Hc. }
  assert (H1' : mem_arr 4 segs M base i (zfupd f i v)).
  { eapply mem_arr_ext; [exact H1|]. intros j Hj. rewrite zfupd_other by lia. reflexivity. }
  pose proof (mem_arr_join segs 4 M base (i + 1) i _ _ H1' H2 ltac:(lia)) as H12.
  assert (H3' : mem_arr 4 segs M (base + 4 * (i + 1)) (n - (i + 1)) (fun j => zfupd f i v (i + 1 + j))).
  { eapply mem_arr_ext; [exact H3|]. intros j Hj. cbv beta. rewrite zfupd_other by lia. reflexivity. }
  pose proof (mem_arr_join segs 4 M base n (i + 1) _ _ H12 H3' ltac:(lia)) as H.
  eapply mem_arr_ext; [exact H|]. intros j Hj. cbv beta.
  destruct (Z.ltb_spec j (i + 1)); [destruct (Z.ltb_spec j i); [reflexivity | f_equal; lia] | f_equal; lia].
Qed.
End A4W.
End FXG.
End ZArr4.
