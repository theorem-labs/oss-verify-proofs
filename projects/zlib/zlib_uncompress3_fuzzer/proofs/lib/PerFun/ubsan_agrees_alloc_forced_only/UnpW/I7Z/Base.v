(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/Base.v, SHA-256
   dcfc36617da68bee539b0cde995838088170440f90425b0638527bdf8ae94e17; stated over the image's own segments in place of
   one run's; names of files that are joined now; a table that no file reads is gone; lemmas name the section variables
   that they use. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/Base.v, SHA-256
   50b93431571682ce688723fe1151becf194a04881549e7dae2c1acbd6ff4e87e; with the module paths of this target. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World.Plain.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
Import StoreOkAnd2More.StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StreamSim.
Import StoreOkAnd2More.WsegFast.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZSysLiteAndIXfer.
Export ZSysLiteAndIXfer.ZSysLite.
Require Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZCall.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZArrAnd2More.
Export ZArrAnd2More.ZCallL.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZStepAnd3More.
Export ZStepAnd3More.TSet.
Export ZArrAnd2More.ZArr.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IGlueAnd2More.
Export IGlueAnd2More.ZRd.
Export IGlueAnd2More.ZRom.
Require Export
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.i7s_code_0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Base_general.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Abbreviation R := R_segs (only parsing).

Definition ROM_LO : Z := 65536.
Definition ROM_HI : Z := 135168.
Definition A_MEMCPY : Z := 131564.
Definition A_ZCALLOC : Z := 94848.
Definition A_ZCFREE : Z := 94864.

Definition rom_ok (M : mem) : Prop := rom_okG ROM_LO ROM_HI M.

Lemma rom_ok_frame : forall M a bs,
  rom_ok M -> 0 <= a -> a + Z.of_nat (length bs) <= two64 ->
  zdisj a (Z.of_nat (length bs)) ROM_LO (ROM_HI - ROM_LO) ->
  rom_ok (wbytes M (w64 a) bs).
Proof. intros. apply rom_okG_frame; assumption. Qed.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma rom_is  : forall M a bs,
  rom_ok M -> ROM_LO <= a -> a + Z.of_nat (length bs) <= ROM_HI ->
  rdn R_segs (fun _ => None) (w64 a) (length bs) = Some bs ->
  mem_is R_segs M a bs.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros. eapply rom_isG; try eassumption; unfold ROM_LO, ROM_HI in *; lia. Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma rom_u64  : forall M a e,
  rom_ok M -> ROM_LO <= a -> a + 8 <= ROM_HI ->
  rdn R_segs (fun _ => None) (w64 a) 8 = Some (Z_to_le_bytes 8 e) -> mem_u64 R_segs M a e.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros. unfold mem_u64. apply rom_is; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma rom_u32  : forall M a e,
  rom_ok M -> ROM_LO <= a -> a + 4 <= ROM_HI ->
  rdn R_segs (fun _ => None) (w64 a) 4 = Some (Z_to_le_bytes 4 e) -> mem_u32 R_segs M a e.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros. unfold mem_u32. apply rom_is; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma rom_u16  : forall M a e,
  rom_ok M -> ROM_LO <= a -> a + 2 <= ROM_HI ->
  rdn R_segs (fun _ => None) (w64 a) 2 = Some (Z_to_le_bytes 2 e) -> mem_u16 R_segs M a e.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros. unfold mem_u16. apply rom_is; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
End FXG.
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma rom_u8  : forall M a e,
  rom_ok M -> ROM_LO <= a -> a + 1 <= ROM_HI ->
  rdn R_segs (fun _ => None) (w64 a) 1 = Some (Z_to_le_bytes 1 e) -> mem_u8 R_segs M a e.
Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros. unfold mem_u8. apply rom_is; rewrite ?length_Z_to_le_bytes'; assumption. Qed.
End FXG.

Ltac rom_fact_tac :=
  lazymatch goal with
  | |- mem_u64 _ ?M _ _ => eapply rom_u64
  | |- mem_u32 _ ?M _ _ => eapply rom_u32
  | |- mem_u16 _ ?M _ _ => eapply rom_u16
  | |- mem_u8 _ ?M _ _ => eapply rom_u8
  | |- mem_is _ ?M _ _ => eapply rom_is
  end;
  [ match goal with H : rom_ok _ |- _ => exact H end
  | unfold ROM_LO; lia
  | unfold ROM_HI; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; zlen_norm; lia
  | lazymatch goal with
    | |- ?G => apply (@bool_decide_eq_true_1 G _);
              first [ assert_succeeds (vm_compute; reflexivity) | fail 1 "rom_fact: the image does not contain these bytes" ];
              vm_cast_no_check (@eq_refl bool true)
    end ].
Tactic Notation "rom_fact" constr(P) "as" ident(H) := assert (H : P) by rom_fact_tac.

Lemma rom_ok_magree : forall M0 M lo1 hi1 lo2 hi2,
  rom_ok M0 -> magree M0 M lo1 hi1 lo2 hi2 -> (ROM_HI <= lo1 \/ hi1 <= ROM_LO) -> (ROM_HI <= lo2 \/ hi2 <= ROM_LO) -> rom_ok M.
Proof. intros. eapply rom_okG_magree; eassumption. Qed.
Lemma rom_ok_magreeL : forall M0 M rs,
  rom_ok M0 -> magreeL M0 M rs -> disj_all ROM_LO (ROM_HI - ROM_LO) rs -> rom_ok M.
Proof. intros. eapply rom_okG_magreeL; eassumption. Qed.
Lemma rom_ok_zzero : forall M a n,
  rom_ok M -> 0 <= a -> a + n < two64 -> 0 <= n -> (a + n <= ROM_LO \/ ROM_HI <= a) -> rom_ok (zzero M a n).
Proof. intros. apply rom_okG_zzero; assumption. Qed.

Ltac zreattach_extra HA Mo Mn ::=
  try match goal with
  | H : rom_ok Mo |- _ =>
      first [ let H' := fresh in
              pose proof (rom_ok_magree Mo Mn _ _ _ _ H HA ltac:(unfold ROM_LO, ROM_HI; zlia) ltac:(unfold ROM_LO, ROM_HI; zlia)) as H';
              clear H; rename H' into H
            | idtac "zreattach: dropped rom_ok"; clear H ]
  end.
Ltac zreattachL_extra HA Mo Mn ::=
  try match goal with
  | H : rom_ok Mo |- _ =>
      first [ let H' := fresh in
              pose proof (rom_ok_magreeL Mo Mn _ H HA ltac:(unfold ROM_LO, ROM_HI; disj_all_tac)) as H';
              clear H; rename H' into H
            | idtac "zreattachL: dropped rom_ok"; clear H ]
  end.

Ltac zmem_transport_zero M a n ::=
  repeat match goal with
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u64_zzero_frame segs M a n a' e) in H; [|zdisj_tac|zlia] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u32_zzero_frame segs M a n a' e) in H; [|zdisj_tac|zlia] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u16_zzero_frame segs M a n a' e) in H; [|zdisj_tac|zlia] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u8_zzero_frame segs M a n a' e) in H; [|zdisj_tac|zlia] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      first [ apply (mem_is_zzero_frame segs M a n a' bs') in H; [|zdisj_tac|zlia] | clear H ]
  | H : mem_zero ?segs M ?a' ?len |- _ =>
      first [ apply (mem_zero_zzero_frame segs M a n a' len) in H; [|zdisj_tac|zlia] | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_zzero_mono segs M a n a' len) in H
  | H : rom_ok M |- _ =>
      first [ apply (rom_ok_zzero M a n) in H; [| zlia | zlia | zlia | unfold ROM_LO, ROM_HI; zlia ]
            | idtac "WARNING: rom_ok dropped at zero-fill" a; clear H ]
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.

Ltac zmem_transport M a bs ::=
  repeat match goal with
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u64_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u32_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u16_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u8_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      first [ apply (mem_is_frame segs M a bs a' bs') in H; [|zdisj_tac] | clear H ]
  | H : mem_zero ?segs M ?a' ?len |- _ =>
      first [ apply (mem_zero_frame segs M a bs a' len) in H; [|zdisj_tac]
            | let H1 := fresh "Zl" in let H2 := fresh "Zh" in
              destruct (mem_zero_split_store segs M a bs a' len H ltac:(zlia) ltac:(zlen_norm; zlia) ltac:(zlia) ltac:(zlia) ltac:(zlen_norm; zlia)) as [H1 H2];
              clear H;
              rewrite ?length_app, ?repeat_length, ?length_map, ?length_Z_to_le_bytes', ?Nat2Z.inj_add in H2;
              cbn [length] in H1, H2; znat_lits_in H1; znat_lits_in H2; zfold_in H1; zfold_in H2;
              znorm_zero_len H1; znorm_zero_len H2;
              try (lazymatch type of H1 with mem_zero _ _ _ ?z => lazymatch z with 0 => clear H1 end end);
              try (lazymatch type of H2 with mem_zero _ _ _ ?z => lazymatch z with 0 => clear H2 end end)
            | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_frame segs M a bs a' len) in H
  | H : rom_ok M |- _ =>
      first [ apply (rom_ok_frame M a bs) in H; [| zlia | zlen_norm; zlia | unfold ROM_LO, ROM_HI; zdisj_tac]
            | idtac "WARNING: rom_ok dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable ?Fr ?lo ?hi |- _ =>
      first [ apply (HS M a bs) in H; [|zlia|zlen_norm; zlia]
            | idtac "WARNING: framed fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable2 ?Fr _ _ _ _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; zlia]
            | idtac "WARNING: framed2 fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stableL ?Fr _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; in_some_tac]
            | idtac "WARNING: framedL fact dropped at store" a; clear H ]
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.

Definition order_bytes : list byte := [Z_to_bv 8 16; Z_to_bv 8 0; Z_to_bv 8 17; Z_to_bv 8 0; Z_to_bv 8 18; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 8; Z_to_bv 8 0; Z_to_bv 8 7; Z_to_bv 8 0; Z_to_bv 8 9; Z_to_bv 8 0; Z_to_bv 8 6; Z_to_bv 8 0; Z_to_bv 8 10; Z_to_bv 8 0; Z_to_bv 8 5; Z_to_bv 8 0; Z_to_bv 8 11; Z_to_bv 8 0; Z_to_bv 8 4; Z_to_bv 8 0; Z_to_bv 8 12; Z_to_bv 8 0; Z_to_bv 8 3; Z_to_bv 8 0; Z_to_bv 8 13; Z_to_bv 8 0; Z_to_bv 8 2; Z_to_bv 8 0; Z_to_bv 8 14; Z_to_bv 8 0; Z_to_bv 8 1; Z_to_bv 8 0; Z_to_bv 8 15; Z_to_bv 8 0].

Import Base_general.Base.

Definition order_f (i : Z) : Z := le_cell 2 order_bytes i.

Lemma order_f_model : forall i, 0 <= i < 19 -> order_f i = ZIface.arr_get InflateState.order_a i.
Proof.
  intros i Hi. pose proof (allb_spec (fun i => order_f i =? ZIface.arr_get InflateState.order_a i) 19 0
    ltac:(vm_compute; reflexivity) i ltac:(lia)) as E. apply Z.eqb_eq in E. exact E.
Qed.


