(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg F_snfileA F_vfprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import I_printf_commonG F_vsnprintf_snA I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import I_vsnprintf_hA.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import I_vsnprintf_hA3.

 
Lemma fp_calls_of_loop2 : forall fuel s args cnt x,
  Printf_model2.printf_pieces_loop2 fuel s args cnt = Some x -> fp_calls fuel s args = [].
Proof.
  induction fuel as [|fuel IH]; intros s args cnt x H; [discriminate H|].
  destruct s as [|c s0]; [discriminate H|].
  cbn [Printf_model2.printf_pieces_loop2 fp_calls] in H |- *.
  destruct (c =? 0); [reflexivity|].
  cbv zeta in H |- *.
  destruct (skipn (Datatypes.length (lit_run (c :: s0))) (c :: s0)) as [|c1 s2]; [discriminate H|].
  cbn [Printf_model2.printf_pieces_loop2 fp_calls] in H |- *.
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate H|].
  cbn [Printf_model2.printf_pieces_loop2 fp_calls] in H |- *.
  destruct (0 <? zlength (lit_run (c :: s0))); cbn [Printf_model2.printf_pieces_loop2 fp_calls] in H |- *.
  - destruct (INT_MAX - cnt <? zlength (lit_run (c :: s0))); [discriminate H|].
    destruct (Printf_model2.printf_pieces_loop2 fuel (c1 :: s2) args (cnt + zlength (lit_run (c :: s0)))) as [[ps r]|] eqn:LP;
      [|discriminate H].
    exact (IH _ _ _ _ LP).
  - destruct (parse_dir s2) as [[d s3]|]; cbn [Printf_model2.printf_pieces_loop2 fp_calls] in H |- *.
    + destruct args as [|a args']; [discriminate H|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:CP; [|discriminate H].
      destruct (Printf_model2.printf_pieces_loop2 fuel s3 args' cnt') as [[ps r]|] eqn:LP; [|discriminate H].
      destruct a as [s'|i|u|dd|i|u]; try exact (IH _ _ _ _ LP).
      cbn in CP. discriminate CP.
    + reflexivity.
Qed.

Lemma fp_calls_of_pieces2 : forall fmt args x,
  Printf_model2.printf_pieces2 fmt args = Some x -> fp_calls (length fmt) fmt args = [].
Proof. intros fmt args x H. exact (fp_calls_of_loop2 _ _ _ _ _ H). Qed.

 
Lemma pass1_d___str__103 : Printf_model2.pass1_ok2 ([37; 100] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__103 : forall args x, Printf_model2.printf_pieces2 ([37; 100] ++ [0]) args = Some x ->
  fp_calls (length ([37; 100] ++ [0])) ([37; 100] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__104 : Printf_model2.pass1_ok2 ([37; 117] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__104 : forall args x, Printf_model2.printf_pieces2 ([37; 117] ++ [0]) args = Some x ->
  fp_calls (length ([37; 117] ++ [0])) ([37; 117] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__105 : Printf_model2.pass1_ok2 ([37; 120] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__105 : forall args x, Printf_model2.printf_pieces2 ([37; 120] ++ [0]) args = Some x ->
  fp_calls (length ([37; 120] ++ [0])) ([37; 120] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__106 : Printf_model2.pass1_ok2 ([37; 115] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__106 : forall args x, Printf_model2.printf_pieces2 ([37; 115] ++ [0]) args = Some x ->
  fp_calls (length ([37; 115] ++ [0])) ([37; 115] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__107 : Printf_model2.pass1_ok2 ([37; 99] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__107 : forall args x, Printf_model2.printf_pieces2 ([37; 99] ++ [0]) args = Some x ->
  fp_calls (length ([37; 99] ++ [0])) ([37; 99] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__108 : Printf_model2.pass1_ok2 ([37; 108; 100; 124; 37; 53; 100; 124; 37; 45; 53; 100] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__108 : forall args x, Printf_model2.printf_pieces2 ([37; 108; 100; 124; 37; 53; 100; 124; 37; 45; 53; 100] ++ [0]) args = Some x ->
  fp_calls (length ([37; 108; 100; 124; 37; 53; 100; 124; 37; 45; 53; 100] ++ [0])) ([37; 108; 100; 124; 37; 53; 100; 124; 37; 45; 53; 100] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__109 : Printf_model2.pass1_ok2 ([37; 46; 42; 115] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__109 : forall args x, Printf_model2.printf_pieces2 ([37; 46; 42; 115] ++ [0]) args = Some x ->
  fp_calls (length ([37; 46; 42; 115] ++ [0])) ([37; 46; 42; 115] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__110 : Printf_model2.pass1_ok2 ([37; 115; 37; 115] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__110 : forall args x, Printf_model2.printf_pieces2 ([37; 115; 37; 115] ++ [0]) args = Some x ->
  fp_calls (length ([37; 115; 37; 115] ++ [0])) ([37; 115; 37; 115] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.

 
Lemma pass1_d___str__111 : Printf_model2.pass1_ok2 ([37; 48; 56; 120; 58; 37; 111] ++ [0]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fpc_d___str__111 : forall args x, Printf_model2.printf_pieces2 ([37; 48; 56; 120; 58; 37; 111] ++ [0]) args = Some x ->
  fp_calls (length ([37; 48; 56; 120; 58; 37; 111] ++ [0])) ([37; 48; 56; 120; 58; 37; 111] ++ [0]) args = [].
Proof. intros args x H. exact (fp_calls_of_pieces2 _ _ _ H). Qed.
