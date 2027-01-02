(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_bytes2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Section Bytes.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation arguments := (GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI)).
Lemma strings m map p g bs sp tp slots args :
  arguments m map p g bs sp tp slots args -> Forall (fun a=>match a with
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s s=>Forall (fun c=>0<=c<256) s | _=>True end) args.
Proof.
  revert slots. induction args as [|a args IH]; intros slots valid; [constructor|]. destruct slots as [|w slots]; [contradiction|].
  destruct valid as (value & rest). constructor; [|exact (IH slots rest)]. destruct a; try exact I.
  destruct value as (pad & _ & chars & _). eapply Forall_impl; [|exact chars]. intros ch [lo hi]. lia.
Qed.
Theorem output resv ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary :
  GzipPrintfHeadFrameAU.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g
    lo B A VA fmt slots args ps r canary -> GzWrite_m.byte_list (concat ps).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & chars & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & values
           & (k & n & str & w & pieces & range & F & _ & rendered & result & _) & _).
  rewrite result. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_bytes2.printf_pieces2_bytes; [exact rendered| |exact (strings _ _ _ _ _ _ _ _ _ values)].
  rewrite (proj1 (GzipPrintfFormats.format_model k 0 [] 0 range ltac:(lia))), <-F. apply Forall_app. split.
  - eapply Forall_impl; [|exact chars]. intros c [low high]. lia.
  - constructor; [lia|constructor].
Qed.
End Bytes.
