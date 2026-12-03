(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/P/F_vsnprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 60 of its 121 lines of code are new or changed and 1340 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFPA/P/F_printf_snfp.v of this fuzz target, with its module paths changed; 3 of its 122 lines of code are new or changed and 2 lines of the source are left out. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad SoftFloat FmtFp FmtFpDig FmtFpF FpWidenF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import Printf_lib F_memset F_memcpy F_fwritex F_fmt_fp FmtFp_factsF FmtFp_factsNF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import F_printf_iface F_printf_snsink Printf_sn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import PrintfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section SnFp.
  Variables (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (frest : list cell) (B TOP : Z).
  Let SINK := SINK_sn Fp fl0 j1 j2 lbfw frest B TOP.


  Lemma sn_fpcall_facts : forall y w p fl t, fmt_fp_facts y fl p t ->
    fpcall_stmt Fp B 80 SINK (TOPOK_sn TOP) (OUTFP_sn) (y, w, p, fl, t).
  Proof.
    intros y w p fl t FACTS. unfold fpcall_stmt. intros until canary.
    intros HS Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO SPHI TQ SSP MI FRM D1 D2. rename st into o.
    destruct HS as (junk & WF & FR & FRL & LEN & SEPB & T1 & T2). unfold TOPOK_sn in TQ. unfold F_printf_iface.FMT_FP_DEPTH, GLOBALS_TOP, SN_CAP in *.
    pose proof WF as WF'. destruct WF' as (FC & BUF & FL & LBF & Bpos & Bhi & SEPfb).
    pose proof (zb_length o) as LZo. rewrite LZo in *. unfold zlength in *.
    pose proof (rw_cells_bound _ _ _ _ FC) as FB. cbn [cells_size FILE_cells csize Nat.add] in FB.
    assert (EFp : bv_unsigned a0 = Fp) by (subst a0; apply unsigned_lit; lia).
    unfold OUTFP_sn. apply implM_get_l.
    destruct (fmt_fp o y w p fl t) as [[o1 r]|] eqn:HM; [|apply implM_unr].
    unfold zlength, SN_CAP. destruct (Z.leb_spec0 (Z.of_nat (length o1)) 80) as [FIT|NOFIT]; [|apply implM_unr].
    apply implM_put_l. apply implM_ret.
    destruct (stk_split _ _ _ (bv_unsigned sp - 4640) _ ST ltac:(lia)) as [ST1 ST2].
    pose proof (zb_length o1) as LZ1.
    eapply evt_mono.
    { pose proof (fmt_fp_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fl0 j1 j2 lbfw B junk canary w p fl t o o1 r) as SP.
      change F_fmt_fp_lib.zb with Printf_lib.zb in SP.
      cbv zeta in SP. rewrite <- Hy, EFp, ?LZ1, ?LZo in SP.
      apply SP; first [exact HM | exact FACTS | exact ST2 | exact MI | exact FRM | exact WF | exact SSP | assumption | unfold F_fmt_fp.FMT_FP_DEPTH; lia]. }
    cbv beta. intros ms' P. unfold fmt_fp_post in P. change F_fmt_fp_lib.zb with Printf_lib.zb in P. rewrite ?EFp, ?LZo, ?LZ1 in P. unfold F_fmt_fp.FMT_FP_DEPTH in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & m' & -> & MU & WM & MI' & FRM' & ST' & WF2 & SSP' & FOK).

    assert (LEN' : Z.of_nat (length o1) + Z.of_nat (length (skipn (length o1 - length o) junk)) = 80).
    { destruct WF2 as (FC2 & _ & _ & _ & _ & Bhi2 & _). rewrite LZ1 in FC2, Bhi2.
      apply (proj1 (rw_cells_app psegs _ Fp [CB 1 [fl0]; CB 31 j1] _)) in FC2. destruct FC2 as [_ FC2].
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FC2. destruct FC2 as [FC2 _]. cbn [cells_size csize Nat.add app] in FC2.
      pose proof FC as FC1.
      apply (proj1 (rw_cells_app psegs _ Fp [CB 1 [fl0]; CB 31 j1] _)) in FC1. destruct FC1 as [_ FC1].
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in FC1. destruct FC1 as [FC1 _]. cbn [cells_size csize Nat.add app] in FC1.
      eapply rw_cells_transport in FC1; [ | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia ].
      pose proof (C8_func _ _ _ _ FC1 FC2) as E.
      apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia. }
    unfold fpcall_post, SR. exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [|exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact FRM'|]. split; [exact FOK|].
    split. { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split. { exists (skipn (length o1 - length o) junk). split; [exact WF2|].
             split. { eapply rw_cells_transport; [exact FR | exact MU | exact WM | cbn [disjoint_from]; lia]. }
             split; [exact FRL|]. unfold zlength, SN_CAP. split; [exact LEN'|]. split; [lia|]. split; assumption. }
    exact SSP'.
  Qed.
End SnFp.





Definition promoted_double (d : Z) : Prop := exists (md : rmode) (a : Z), d = fst (fp_convert fmt_single fmt_double md a).
Lemma promoted_double_range : forall d, promoted_double d -> 0 <= d < 2^64.
Proof. intros d (md & a & ->). exact (proj1 (widen_dflt3 md a)). Qed.
Lemma promoted_double_cases : forall d, promoted_double d -> dnonfin d \/ dflt d.
Proof. intros d (md & a & ->). destruct (widen_dflt3 md a) as [_ [H|H]]; [left; exact H | right; exact H]. Qed.


Definition fpc_f (c : Z * Z * Z * Z * Z) : Prop :=
  let '(y, w, p, fl, t) := c in exists d, promoted_double d /\ y = f128_of_d d /\ w = 0 /\ p = -1 /\ fl = 0 /\ t = 102.

Lemma fpc_f_facts : forall d, promoted_double d -> fmt_fp_facts (f128_of_d d) 0 (-1) 102.
Proof.
  intros d PD. destruct (promoted_double_cases d PD) as [NF|FI].
  - exact (fmt_f_facts_nonfin d NF).
  - exact (fmt_f_facts_proof d FI).
Qed.


Lemma fmt_fp_f_run : forall d, promoted_double d ->
  exists txt ret, fmt_fp [] (f128_of_d d) 0 (-1) 0 102 = Some (txt, ret) /\ zlength txt <= 62 /\ 0 <= ret <= 2100.
Proof.
  intros d PD. destruct (promoted_double_cases d PD) as [NF|FI].
  - exact (fmt_fp_f_total_nonfin d NF).
  - exact (fmt_fp_f_total d FI).
Qed.


Theorem sn_fpcall : forall Fp fl0 j1 j2 lbfw frest B TOP c, fpc_f c ->
  fpcall_stmt Fp B 80 (SINK_sn Fp fl0 j1 j2 lbfw frest B TOP) (TOPOK_sn TOP) OUTFP_sn c.
Proof.
  intros Fp fl0 j1 j2 lbfw frest B TOP [[[[y w] p] fl] t] (d & PD & -> & -> & -> & -> & ->).
  apply sn_fpcall_facts. exact (fpc_f_facts d PD).
Qed.




Definition FMT_f : list Z := [37; 102; 0].

Lemma OUTFP_sn_eq : forall y w p fl t o o1 r, fmt_fp o y w p fl t = Some (o1, r) -> zlength o1 <= SN_CAP ->
  OUTFP_sn y w p fl t o = ITree.Ret (Ok (r, o1)).
Proof.
  intros y w p fl t o o1 r E H. unfold OUTFP_sn. rewrite (mbind_eq mget _ o o o) by reflexivity.
  rewrite E. replace (zlength o1 <=? SN_CAP) with true by (symmetry; apply Z.leb_le; exact H). reflexivity.
Qed.

Ltac lhs_cbvf1 := match goal with |- ?l = _ => let l' := eval cbv -[fmt_fp f128_of_d conv OUT_sn OUTFP_sn mbind mret] in l in change l with l' end.
Ltac lhs_cbvf2 := match goal with |- ?l = _ => let l' := eval cbv -[fmt_fp f128_of_d OUT_sn OUTFP_sn mbind mret munr Z.ltb Z.leb orb Z.sub Z.add] in l in change l with l' end.

Lemma printf_sn_f : forall d o l,
  fmt_fp [] (f128_of_d d) 0 (-1) 0 102 = Some (o, l) -> 0 <= l <= INT_MAX -> zlength o <= SN_CAP ->
  printf_model OUT_sn OUTFP_sn FMT_f [PA_g d] [] = ITree.Ret (Ok (l, o)).
Proof.
  intros d o l F Hl Ho.
  unfold printf_model, FMT_f; lhs_cbvf1;
    (pose proof (OUT_sn_eq [] [] ltac:(rewrite zlength_nil; unfold SN_CAP; lia)) as E0; msn E0; clear E0);
    unfold conv; lhs_cbvf2.
  replace ((1 <? 0) || (1048576 <=? -1))%bool with false by reflexivity.
  pose proof (OUTFP_sn_eq _ _ _ _ _ _ _ _ F Ho) as E1. msn E1.
  replace ((l <? 0) || (2147483647 - 0 <? l))%bool with false by (symmetry; apply Bool.orb_false_intro; apply Z.ltb_ge; unfold INT_MAX in Hl; lia).
  rewrite mbind_mret. cbv -[Z.add]. rewrite Z.add_0_l. reflexivity.
Qed.


Theorem printf_f_model : forall d, promoted_double d ->
  exists r o, printf_model OUT_sn OUTFP_sn FMT_f [PA_g d] [] = ITree.Ret (Ok (r, o))
    /\ zlength o <= 62 /\ 0 <= r <= 2100
    /\ pass1_ok FMT_f = true
    /\ Forall fpc_f (fp_calls (length FMT_f) FMT_f [PA_g d]).
Proof.
  intros d PD. destruct (fmt_fp_f_run d PD) as (txt & ret & RUN & LEN & RET).
  exists ret, txt. split.
  - apply printf_sn_f; [exact RUN | unfold INT_MAX; lia | unfold SN_CAP; lia].
  - split; [exact LEN|]. split; [exact RET|]. split; [reflexivity|].
    change (fp_calls (length FMT_f) FMT_f [PA_g d]) with [(f128_of_d d, 0, -1, 0, 102)].
    constructor; [|constructor]. exists d. repeat split; try reflexivity. exact PD.
Qed.
