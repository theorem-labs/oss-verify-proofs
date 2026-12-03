(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU LiteralDataAU LiteralReportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
#[export] Abbreviation note := DriverAstrCallsAU.literal.
Lemma report {rc : RunConst.runConstT} : LiteralReportAU.report_literal_stmt DriverAstrRepAU.rep LibRepA.hpA AInstanceFSAU.AI_SA.
Proof. apply LiteralReportAU.report_literal;first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|exact DriverAstrCallsAU.runtime]. Qed.
Ltac format fp inv :=
  split; [|split;vm_compute;reflexivity];
  eapply LiteralDataAU.literal_checked; [vm_compute;reflexivity| | |exact (proj1 (proj2 (proj2 (proj2 fp))))];
  let la:=fresh in let lbl:=fresh in let er:=fresh in let opened:=fresh in
  destruct inv as (la & lbl & er & opened);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;
  first [tauto | apply (fun h:ArmStmtSAU.glob_shzSAU _=>proj1 h);tauto].
