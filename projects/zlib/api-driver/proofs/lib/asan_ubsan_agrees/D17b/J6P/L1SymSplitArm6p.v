(*        L1SymSplitArm6p (               speed block, for          ;               ; statement-free): the InflArmLib6p
   walk front ends (arm_symexP, arm_symex, j11_symex, j1011_symex: InflArmLib6p l.387-400) over Lib/L1SymSplitE1's
   l1sx_open (         's symex_open). Same pins / vb / pvals as arm_symexP, same arguments (R HR Hfr Hms included): the
   five symex assertions are left as goals 1-5 for l1sx_ob_* / l1sx_cut_* + l1sx_go, the main goal is finished. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Export L1SymSplitE1.
Import ListNotations.
Local Open Scope Z_scope.

Ltac l1sx_armP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  l1sx_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Ltac l1sx_arm C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  l1sx_armP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Ltac l1sx_j11 C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  l1sx_armP j11_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Ltac l1sx_j1011 C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  l1sx_armP j1011_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
