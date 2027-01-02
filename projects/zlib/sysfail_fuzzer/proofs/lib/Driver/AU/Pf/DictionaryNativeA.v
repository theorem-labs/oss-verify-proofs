(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU LiteralDataAU LiteralReportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
#[export] Abbreviation note := CoreCallsAU.note_literal_call.
#[export] Abbreviation report := LiteralReportAU.report_call.
Ltac format fp inv :=
  split; [|split;vm_compute;reflexivity];
  eapply LiteralDataAU.literal_checked; [vm_compute;reflexivity| | |exact (proj1 (proj2 (proj2 (proj2 fp))))];
  let la:=fresh in let lbl:=fresh in let er:=fresh in let opened:=fresh in
  destruct inv as (la & lbl & er & opened);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;
  first [tauto | apply (fun h:ArmStmtSAU.glob_shzSAU _=>proj1 h);tauto].
