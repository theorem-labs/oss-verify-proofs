(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_pop_arg F_printf_iface F_printf_ifaceL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model2 Printf_sn2 Printf_ref2r.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_ifaceG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_core_common F_printf_core_commonL F_printf_core_commonM2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_coreM2 F_printf_coreLM2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
Lemma fp_calls2_nog : forall (fuel : nat) (s : list Z) (args : list parg),
  Forall (fun a => match a with PA_g _ => False | _ => True end) args ->
  F_printf_core_commonM2.fp_calls2 fuel s args = [].
Proof.
  induction fuel as [|fuel IH]; intros s args NG; [reflexivity|].
  rewrite F_printf_core_commonM2.fp_calls2_S.
  destruct s as [|c s']; [reflexivity|]. cbv zeta.
  destruct (c =? 0)%Z; [reflexivity|].
  destruct (0 <? zlength (lit_run (c :: s')))%Z; [apply IH; exact NG|].
  destruct (skipn (Datatypes.length (lit_run (c :: s'))) (c :: s')) as [|c1 s2]; [reflexivity|].
  destruct (parse_dir s2) as [[d s3]|].
  - destruct args as [|a args']; [reflexivity|]. inversion NG as [|a0 l0 Ha NG']; subst.
    destruct a; try (apply IH; exact NG'). contradiction.
  - destruct (parse_dir_new s2) as [[[d b] s3]|]; [|reflexivity].
    destruct b.
    + destruct args as [|a0 args0]; [reflexivity|]. destruct a0; try reflexivity.
      destruct args0 as [|a args']; [reflexivity|].
      inversion NG as [|a1 l1 _ NG1]; subst. inversion NG1 as [|a2 l2 Ha NG']; subst.
      destruct a; try (apply IH; exact NG'). contradiction.
    + destruct args as [|a args']; [reflexivity|]. inversion NG as [|a0 l0 Ha NG']; subst.
      destruct a; try (apply IH; exact NG'). contradiction.
Qed.

 
Lemma printf_core_stmtG_2r : forall (fmt : list Z) (args : list parg),
  F_printf_core_commonM2.fp_calls2 (length fmt) fmt args = [] ->
  printf_core_stmtG (fun St OUT OUTFP => printf_model2r OUT OUTFP fmt args) fmt args.
Proof.
  intros fmt args FPC0 St Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT.
  unfold printf_core_atG.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo canary
         VA i slots HS BY HF Ha0 APC VAA Hi AOK ST LO GLO SPHI TQ SSP MI FRM HA BS0 SEPF SEPB DS0 SEPD HAP HVA VAHI.
  assert (FPC : Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (F_printf_core_commonM2.fp_calls2 (length fmt) fmt args))
    by (rewrite FPC0; apply Forall_nil).
  unfold dst_okL in SEPD.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  destruct SEPD as [SD | [(SD0 & SD1 & SDA) | SD]].
  - pose proof (F_printf_coreM2.L_CORE2M2 Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                        (bv_unsigned a1) fmt (bv_unsigned a2) VA slots a3 a4 HF LO GLO SPHI TQ FRM HA SEPF SEPB HAP HVA (proj1 Ra1) VAHI BS0 (or_introl SD) DS0
                        t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 st i args HS ST MI BY VAA SSP APC Hi AOK FPC) as C.
    cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
    eapply implM_mono.
    { apply C; unfold PC_DEPTH, GLOBALS_TOP, zlength in *; lia. }
    cbv beta. intros r st' ms' P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.POST, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.W in P. unfold printf_core_post3, SR3.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & apv & m' & -> & MU & WM & MI' & FRM' & FOK & ST' & HS' & SSP' & APC' & Hr).
    exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', apv, m'.
    rewrite Z_to_bv_bv_unsigned.
    repeat (split; [assumption || reflexivity|]). exact Hr.
  - pose proof (F_printf_coreLM2.L_CORE2M2 Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                        (bv_unsigned a1) fmt (bv_unsigned a2) VA slots a3 a4 HF LO GLO SPHI TQ FRM HA SEPF SEPB HAP HVA SDA VAHI BS0 (conj SD0 SD1) DS0
                        t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 st i args HS ST MI BY VAA SSP APC Hi AOK FPC) as C.
    cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
    eapply implM_mono.
    { apply C; unfold PC_DEPTH, GLOBALS_TOP, zlength in *; lia. }
    cbv beta. intros r st' ms' P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_commonL.POST, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_commonL.W in P. unfold printf_core_post3, SR3.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & apv & m' & -> & MU & WM & MI' & FRM' & FOK & ST' & HS' & SSP' & APC' & Hr).
    exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', apv, m'.
    rewrite Z_to_bv_bv_unsigned.
    repeat (split; [assumption || reflexivity|]). exact Hr.
  - pose proof (F_printf_coreM2.L_CORE2M2 Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                        (bv_unsigned a1) fmt (bv_unsigned a2) VA slots a3 a4 HF LO GLO SPHI TQ FRM HA SEPF SEPB HAP HVA (proj1 Ra1) VAHI BS0 (or_intror SD) DS0
                        t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 st i args HS ST MI BY VAA SSP APC Hi AOK FPC) as C.
    cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
    eapply implM_mono.
    { apply C; unfold PC_DEPTH, GLOBALS_TOP, zlength in *; lia. }
    cbv beta. intros r st' ms' P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.POST, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.W in P. unfold printf_core_post3, SR3.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & apv & m' & -> & MU & WM & MI' & FRM' & FOK & ST' & HS' & SSP' & APC' & Hr).
    exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', apv, m'.
    rewrite Z_to_bv_bv_unsigned.
    repeat (split; [assumption || reflexivity|]). exact Hr.
Qed.

 
Lemma printf_core1_at_2 : forall (fmt : list Z), pass1_ok2 fmt = true -> printf_core1_at fmt.
Proof.
  intros fmt P1. unfold printf_core1_at.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo canary
         BY HF Ha0 ST LO GLO SPHI SSP MI HA HAP A2HI.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in LO, GLO, HA.
  pose proof (F_printf_coreM2.L_CORE1M2 AddrPS.a___libc_exit_fini_1 0 0 0 0 ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) (bv_unsigned a2 + 8)%Z [] a3 a4 HF
                      ltac:(unfold PC_DEPTH; lia) ltac:(unfold GLOBALS_TOP; lia) SPHI HA ltac:(lia) HAP ltac:(lia) (proj1 Ra1) ltac:(lia) ltac:(lia)
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 ST MI BY) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply evt_mono.
  { apply C; [ | exact SSP | exact P1 ]. unfold va_area. cbn [u64s map concat]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.bytes_at_nil; lia. }
  cbv beta. intros ms' P. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.POST1 in P. unfold printf_core1_post.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SSP').
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact SSP'.
Qed.
