(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: made from the start-up certificate lemmas of proofs/cgif/cgif_file_fuzzer/lib/A (AD1g.v tfib_holes_chk and tfib_holes_if, AD2i.v entry_check_all, AD1d.v tfib_holes_chkB, AD1f.v tfib_holes_imgsh, AD2k.v finv_check_all, each by computation, and AB01.v / AB1n.v's hand-off states and tfib_startup_T1) for plugin-hostd/fuzz_command: the instances of the start-up classes of lib/A/CmdStartCert.v, AD1g.v, AD2i.v, AD1d.v, AD1f.v and AD2k.v from fuzz_command's ASan start-up certificate (lib/A/AB01.v HS_tfib_list, lib/A/AB1n.v tfib_startup_T1); TfibHolesIf joins the per-state checks of lib/A/CmdStartIf0.v .. CmdStartIf4.v, and TfibHolesStkAux is lib/A/StartStkAux.v's tfib_holes_stkaux; TfibAvis8 (lib/A/CmdWorldH8.v, the page alignment of the a_vis entries, a Theorem Labs lane's FMworldH8.v avis8_all) is cmd_avis8_c, by computation. *)
(* Modified by Theorem Labs, 2026-10: copied from this harness's lib/A/CmdStartInst.v, with its module paths changed (lib/A to lib/B, image Asan to AsanUbsan) and its addresses moved to plugin-hostd/fuzz_command's ASan+UBSan build. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the instances are over the hand-off states B/YB01r.v computes in the build and B/YB1n.v's tfib_startup_T1 at that revision, each check by computation over both flags' states. *)
(* Modified by Theorem Labs, 2026-12: all but cmd_start_thm moved to CmdStartInstBc.v, which does not load YB1n, so that its checks compile beside the start-up certificate. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.plugin_hostd.fuzz_command.images Require Import AsanUbsan.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YK11 YK15 YK18 YK0c YK0e YK09 YA01 YA0c YA0e YA02 PlanRegen.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require Import YB12 YB1h CmdStartCertB.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require YB01r YB1n.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require Import YD1g YD2i YD1d YD1f YD2k YCmdWorldH8.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require StartStkAux.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
(* The checks are a file of their own that does not load YB1n, so that they compile beside the start-up certificate. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require Export CmdStartInstBc.
(* The start-up theorem over those states (lib/B/YB1n.v, its certificate lib/B/YB1m.v). *)
#[export] Instance cmd_start_thm : StartThm := {| tfib_startup_T1 := YB1n.tfib_startup_T1 |}.
