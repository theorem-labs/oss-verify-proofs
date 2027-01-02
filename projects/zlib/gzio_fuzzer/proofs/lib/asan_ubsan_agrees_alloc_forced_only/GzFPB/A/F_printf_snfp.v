(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/B/F_vsnprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 52 of its 95 lines of code are new or changed and 2097 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzFPB/A/F_printf_snfp.v of this fuzz target, with its module paths changed; 2 of its 95 lines of code are new or changed and 2 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad SoftFloat FmtFp FmtFpDig FmtFpF FpWidenF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import FX_lib F_memset F_memcpy F_fwritex R_m2s I_consts I_qck F_achk F_fpA_kit F_ifrexpl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_fmt_fp FmtFp_factsF FmtFp_factsNF F_printf_iface F_printf_snsink.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Notation promoted_double := P.F_printf_snfp.promoted_double (only parsing).
Notation fpc_f := P.F_printf_snfp.fpc_f (only parsing).


Lemma frx_cell_low : (0xca7a8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0xba714)]) <= SFILE_LO)%Z.
Proof. unfold SFILE_LO. cbn [cells_size csize Nat.add]. lia. Qed.

Section SnFpA.
  Hypothesis RIP : rip_stmt.
  Hypothesis IFX : ifrexpl_stmt.
  Variables (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (frest : list cell) (B TOP : Z).
  Let SINK := SINK_sn Fp fl0 j1 j2 lbfw frest B TOP.


  Lemma sn_fpcall_facts : forall (me : mem) y w p fl t, rod_chk_fp me -> frx_cell me -> fmt_fp_facts y fl p t ->
    fpcall_stmt Fp B 80 SINK (TOPOK_sn TOP) (OUTFP_sn) me (y, w, p, fl, t).
  Proof using RIP IFX.
    intros me y w p fl t ROD0 FRX0 FACTS. unfold fpcall_stmt. intros until canary.
    intros HS Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO SPHI TQ SSP MI FRM D1 D2 HSH IC STKC CKB CKT ROT. rename st into o.
    destruct HS as (junk & WF & FR & FRL & LEN & SEPB & T1 & T2). unfold TOPOK_sn in TQ. unfold F_printf_iface.FMT_FP_DEPTH, GLOBALS_TOP, SN_CAP in *.
    pose proof WF as WF'. destruct WF' as (FC & BUF & FL & LBF & Bpos & Bhi & SEPfb).
    pose proof (zb_length o) as LZo. rewrite LZo in *. unfold zlength in *.
    pose proof (rw_cells_bound _ _ _ _ FC) as FB. cbn [cells_size FILE_cells csize Nat.add] in FB.
    assert (EFp : bv_unsigned a0 = Fp) by (subst a0; apply unsigned_lit; lia).

    assert (CTX : fpA_ctx m (bv_unsigned sp - 4640) (bv_unsigned sp)).
    { split; [unfold kHighShadowEnd in *; lia|]. split; [exact IC|]. split; [intros p0 n0 H1 H2; apply STKC; lia|].
      split; [| unfold frx_cell in *; exact (ROT _ _ FRX0 frx_cell_low)].
      destruct ROD0 as (R1 & R2 & R3 & R4 & R5 & R6).
      split; [exact (CKT _ _ R1)|]. split; [exact (CKT _ _ R2)|]. split; [exact (CKT _ _ R3)|]. split; [exact (CKT _ _ R4)|]. split; [exact (CKT _ _ R5) | exact (CKT _ _ R6)]. }
    assert (CKBm : chkr m B (Z.of_nat (length o) + Z.of_nat (length junk))) by (rewrite LEN; exact CKB).
    unfold OUTFP_sn. apply implM_get_l.
    destruct (fmt_fp o y w p fl t) as [[o1 r]|] eqn:HM; [|apply implM_unr].
    unfold zlength, SN_CAP. destruct (Z.leb_spec0 (Z.of_nat (length o1)) 80) as [FIT|NOFIT]; [|apply implM_unr].
    apply implM_put_l. apply implM_ret.
    destruct (stk_split _ _ _ (bv_unsigned sp - 4640) _ ST ltac:(lia)) as [ST1 ST2].
    pose proof (zb_length o1) as LZ1.
    eapply evt_mono.
    { pose proof (fmt_fp_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fl0 j1 j2 lbfw B junk canary w p fl t o o1 r) as SP.
      change F_fmt_fp_lib.zb with FX_lib.zb in SP.
      cbv zeta in SP. rewrite <- Hy, EFp, ?LZ1, ?LZo in SP.
      apply SP; first [exact HM | exact FACTS | exact ST2 | exact MI | exact (fc_ok fc) | exact WF | exact SSP | exact RIP | exact IFX | exact CTX | exact CKBm
                      | assumption | unfold F_fmt_fp.FMT_FP_DEPTH; lia]. }
    cbv beta. intros ms' P. unfold fmt_fp_post in P. change F_fmt_fp_lib.zb with FX_lib.zb in P. rewrite ?EFp, ?LZo, ?LZ1 in P. unfold F_fmt_fp.FMT_FP_DEPTH in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & m' & -> & MU & WM & MI' & FRM' & ST' & WF2 & SSP' & FOK).

    assert (LEN' : Z.of_nat (length o1) + Z.of_nat (length (skipn (length o1 - length o) junk)) = 80).
    { destruct WF2 as (FC2 & _ & _ & _ & _ & Bhi2 & _). rewrite LZ1 in FC2, Bhi2.
      apply (proj1 (rw_cells_app bsegs _ Fp [CB 1 [fl0]; CB 31 j1] _)) in FC2. destruct FC2 as [_ FC2].
      apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in FC2. destruct FC2 as [FC2 _]. cbn [cells_size csize Nat.add app] in FC2.
      pose proof FC as FC1.
      apply (proj1 (rw_cells_app bsegs _ Fp [CB 1 [fl0]; CB 31 j1] _)) in FC1. destruct FC1 as [_ FC1].
      apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in FC1. destruct FC1 as [FC1 _]. cbn [cells_size csize Nat.add app] in FC1.
      eapply rw_cells_transport in FC1; [ | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia ].
      pose proof (C8_func _ _ _ _ FC1 FC2) as E.
      apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia. }
    unfold fpcall_post, SR. exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [|exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact I|]. split; [exact FOK|].
    split. { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split. { exists (skipn (length o1 - length o) junk). split; [exact WF2|].
             split. { eapply rw_cells_transport; [exact FR | exact MU | exact WM | cbn [disjoint_from]; lia]. }
             split; [exact FRL|]. unfold zlength, SN_CAP. split; [exact LEN'|]. split; [lia|]. split; assumption. }
    exact SSP'.
  Qed.
End SnFpA.


Lemma fpc_f_facts : forall d, promoted_double d -> fmt_fp_facts (f128_of_d d) 0 (-1) 102.
Proof.
  intros d PD. destruct (P.F_printf_snfp.promoted_double_cases d PD) as [NF|FI].
  - exact (fmt_f_facts_nonfin d NF).
  - exact (fmt_f_facts_proof d FI).
Qed.


Theorem sn_fpcall : rip_stmt -> ifrexpl_stmt -> forall Fp fl0 j1 j2 lbfw frest B TOP (me : mem) c, rod_chk_fp me -> frx_cell me -> fpc_f c ->
  fpcall_stmt Fp B 80 (SINK_sn Fp fl0 j1 j2 lbfw frest B TOP) (TOPOK_sn TOP) OUTFP_sn me c.
Proof.
  intros RIP IFX Fp fl0 j1 j2 lbfw frest B TOP me [[[[y w] p] fl] t] ROD FRX (d & PD & -> & -> & -> & -> & ->).
  apply (sn_fpcall_facts RIP IFX); [exact ROD | exact FRX | exact (fpc_f_facts d PD)].
Qed.


Theorem printf_f_model : forall d, promoted_double d ->
  exists r o, printf_model OUT_sn OUTFP_sn P.F_printf_snfp.FMT_f [PA_g d] [] = ITree.Ret (Ok (r, o))
    /\ zlength o <= 62 /\ 0 <= r <= 2100
    /\ pass1_ok P.F_printf_snfp.FMT_f = true
    /\ Forall fpc_f (fp_calls (length P.F_printf_snfp.FMT_f) P.F_printf_snfp.FMT_f [PA_g d]).
Proof. exact P.F_printf_snfp.printf_f_model. Qed.
