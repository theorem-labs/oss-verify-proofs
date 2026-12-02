(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_model Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_pcgWalkH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require I_vsnprintf_hA3F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require InspectComplete
  PrintfSuffixPost PrintfSuffixWrappers PrintfSuffixFile.
Import ListNotations.
Open Scope Z_scope.

Theorem inspect {rc : runConstT} : PrintfSuffixWrappers.inspect_args.
Proof.
  unfold PrintfSuffixWrappers.inspect_args. intros.
  match goal with H : (_ \/ _) /\ _ |- _ => destruct H as [[extra | [pass pieces]] star] end.
  - eapply InspectComplete.inspect_fixed; first [eassumption | split; eassumption].
  - eapply I_pcgWalkH.pcgH_proof; eassumption.
Qed.

Theorem preserve {rc : runConstT} : PrintfSuffixPost.gzv_icv_ifaceA GzipPrintfFormats.format_result.
Proof.
  unfold PrintfSuffixPost.gzv_icv_ifaceA. intros.
  match goal with H : GzipPrintfFormats.format_result _ _ _ _ |- _ =>
    destruct H as (k & value & string & width & ps & used & -> & -> & pieces & -> & precision) end.
  unfold GzipPrintfFormats.supported in used.
  assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
  pose proof (I_vsnprintf_hA3F.fp_calls_of_pieces2 _ _ _ pieces) as nofp.
  assert (nul : GzipPrintfFormats.text k ++ [0] = GzPrintfArmS.pf_fmt k).
  { repeat destruct cases as [-> | cases]; try reflexivity. subst; reflexivity. }
  assert (pass : Printf_model2.pass1_ok2 (GzPrintfArmS.pf_fmt k) = true).
  { repeat destruct cases as [-> | cases]; try reflexivity. subst; reflexivity. }
  assert (kind : PrintfSuffixWrappers.fixed_format (GzipPrintfFormats.text k) \/
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.pass1_ok (GzPrintfArmS.pf_fmt k) = true /\
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.printf_pieces (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k value string width) = Some (ps,r))).
  { repeat destruct cases as [-> | cases]; try subst k.
    all: first [right; split; [reflexivity | exact pieces] | left; first [left; reflexivity | right; left; reflexivity | right; right; reflexivity]]. }
  assert (star : Printf_ref2s.star_args_ok (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k value string width)).
  { repeat destruct cases as [-> | cases]; try subst k; try exact I.
    apply Printf_ref2s.star_args_ok_of_Forall. cbn [GzPrintfArmS.pf_args].
    apply Forall_cons; [exact (precision eq_refl) | apply Forall_cons; [exact I | apply Forall_nil]]. }
  assert (file : PrintfSuffixWrappers.print_to_file).
  { exact PrintfSuffixFile.file_formatter. }
  eapply (PrintfSuffixWrappers.vsnprintf_interceptor inspect file) with (ps:=ps) (r:=r)
    (fmt:=GzipPrintfFormats.text k) (args:=GzPrintfArmS.pf_args k value string width)
    (junk:=junk) (rstk:=rstk) (rpfx:=rpfx) (RDst:=RDst).
  all: first [eassumption | rewrite nul; assumption | rewrite nul; split; assumption].
Qed.
