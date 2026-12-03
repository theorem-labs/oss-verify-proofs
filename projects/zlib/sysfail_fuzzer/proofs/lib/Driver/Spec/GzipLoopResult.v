(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzCompModelL GzErrorS GzWrite_m StrError ZHooksS.
Local Open Scope Z_scope.
#[local] Abbreviation hk := (ZHooksS.hooksS ZHooksD.G0).

Lemma outcome g ext flush gh co h tail post :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g = 0 ->
  GzWrite_m.dloop hk (GzWrite_m.dfuel g) g ext flush 0 gh = MRet ((co,h,tail),post) ->
  GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush gh =
    match co with
    | GzWrite_m.CoOk =>
        MRet ((0, if flush =? GzWrite_m.ZW_FINISH then gz_set_reset 1 h else h, tail),post)
    | GzWrite_m.CoWrite ret =>
        let errno := ZHooksS.gs_errno post in
        sbind (GzErrorS.gz_error_h hk (GzCompModelL.comp_wrg flush ret errno h)
          GzWrite_m.ZW_ERRNO (Some (StrError.strerror_m errno))) (fun h' => sret (-1,h',tail)) post
    | GzWrite_m.CoCorrupt =>
        sbind (GzErrorS.gz_error_h hk h GzWrite_m.ZW_STREAM_ERROR (Some GzWrite_m.MSG_CORRUPT))
          (fun h' => sret (-1,h',tail)) post
    end.
Proof.
  intros size direct finish reset loop.
  rewrite (GzCompModelL.comp_x_tail g ext flush gh size direct finish).
  unfold GzWrite_m.gz_comp_tail. rewrite reset.
  cbn -[GzWrite_m.dloop GzWrite_m.dfuel ZHooksS.hooksS GzErrorS.gz_error_h sbind].
  unfold sbind at 1. cbv beta. rewrite loop. destruct co; reflexivity.
Qed.



Lemma diagnostic g err msg (tail : list Z) gh :
  err <> Z_MEM_ERROR ->
  let tick := ZHooksS.gs_tick gh in
  let denied := DslState.aef_bit (ZHooksS.gs_sched32 gh) (DslState.sched_ext (ZHooksS.gs_cfg gh)) tick in
  let log := match gz_msg_freed g with
             | Some b => ZHooksD.ZF b :: ZHooksS.gs_log gh
             | None => ZHooksS.gs_log gh
             end in
  let alloc := if denied then None else Some (Z.to_N tick) in
  let event := if denied then ZHooksD.ZD tick else ZHooksD.ZA (Z.to_N tick) (gz_msg_size g msg) in
  sbind (GzErrorS.gz_error_h hk g err (Some msg)) (fun h => sret (-1,h,tail)) gh =
    MRet ((-1,gz_error_m g err (Some msg) alloc,tail),
      ZHooksS.gs_with gh (DslBytes.m32 (tick + 1)) (ZHooksS.gs_sys gh)
        (if denied then DslZlibS.ENOMEM else ZHooksS.gs_errno gh) (event :: log)).
Proof.
  intros nonmem. cbv zeta. unfold GzErrorS.gz_error_h,GzErrorS.gz_msg_free_h.
  rewrite (proj2 (Z.eqb_neq _ _) nonmem).
  destruct gh as [tick sched cfg sys errno events], (gz_msg_freed g);
    cbv [ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys
         ZHooksS.gs_errno ZHooksS.gs_log ZHooksS.hooksS ZHooksS.gh_free ZHooksS.gh_malloc
         ZHooksS.tramp_free ZHooksS.tramp_alloc sbind sret mbind fst snd option_map];
    destruct (DslState.aef_bit sched (DslState.sched_ext cfg) tick); reflexivity.
Qed.
