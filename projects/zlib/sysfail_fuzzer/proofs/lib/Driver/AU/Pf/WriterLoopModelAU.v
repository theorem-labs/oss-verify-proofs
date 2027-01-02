(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWriteRun GzWritePf GzErrorS SysState DslZlibS GzRunFacts ZHooksS DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
Import ListNotations. Open Scope Z_scope.

Lemma drain g : GzWriteRun.gz_wokw g -> gz_size g<>0 ->
  GzRunFacts.gz_runLd GzCompRunPf.ntk 1 ZHooksD.G0
    (fun hk=>gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH)
    (gz_blks g) (GzCompRunPf.dr_rel g (gz_blks g)).
Proof.
  intros W NZ. apply GzCompRunPf.comp_x_drain;[exact DeflMuFuel.dloop_fuel|exact W| |apply Permutation_refl].
  destruct W as ((M & S & _ & _ & _ & _ & _ & _ & _ & WD) & _).
  destruct (WD NZ) as (EQ & _). lia.
Qed.

Lemma continuation f src n put r g2 :
  GzWriteRun.gz_wokw g2 -> gz_size g2<>0 -> 0<n<=put -> n<=zlen src -> byte_list src ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk=>wbkA f src n put (r,g2) hk) (gz_blks g2) (fun _ _ => True).
Proof.
  intros W NZ N LEN BY. unfold wbkA. cbn [fst snd]. destruct (r=?-1).
  - apply GzRunFacts.gz_runL_ret; [lia|lia|exact I].
  - apply (GzRunFacts.gz_runL_of_runLd (GzWritePf.GzWbuf_p2.wbt put) 1);
      [intros r0; unfold GzWritePf.GzWbuf_p2.wbt;destruct (fst r0 <? put);lia|].
    eapply GzCompRunPf.runLd_weaken_rel with (n:=GzWritePf.GzWbuf_p2.wbt put) (j:=1);
      [lia|intros r0 k0 _;split;[lia|exact I]|].
    exact (GzWritePf.GzWbuf_p2.wbuf_runLd f g2 src n put (gz_blks g2) W NZ (Permutation_refl _) N LEN BY).
Qed.

Lemma continuation_eq {A} (K : Z*gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    g gh :
  let hk:=ZHooksS.hooksS ZHooksD.G0 in
  GzWriteRun.gz_wokw g -> gz_size g<>0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
    (fun rg => K rg hk) gh =
  ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH)
    (fun rg => K (fst rg) hk) gh.
Proof.
  cbv zeta. intros W NZ SW. destruct (drain g W NZ gh SW) as ([[r g'] ext] & s & es & ER & _).
  unfold gz_comp_m,ZIface.sbind. rewrite ER. reflexivity.
Qed.

Lemma step_position g src n :
  gz_have g=0 -> 0<=gz_pos g -> 0<=gz_skip g -> 0<=gzw_copyA g n<=n ->
  gz_pos g+gz_skip g+gz_have g+n<=GZ_OFF_MAX ->
  gz_pos (gzw_bstepA g src n) = gz_pos g+gzw_copyA g n /\
  gz_skip (gzw_bstepA g src n)=gz_skip g /\ gz_have (gzw_bstepA g src n)=gz_have g.
Proof.
  intros HAVE P SK K END. unfold gzw_bstepA,gzw_g1A; destruct (gz_avail_in g =? 0);
    cbn [gz_pos gz_skip gz_have gz_set_in gz_set_next_in gz_set_avail_in gz_set_pos].
  all: split;[apply GzCompRunPf.s64_id;unfold GZ_OFF_MAX in *;lia|auto].
Qed.

Lemma fit_empty g n : gz_wok g -> gz_size g<>0 -> gz_avail_in g=0 -> 0<n<gz_size g -> gzw_copyA g n=n.
Proof. intros W NZ E N. destruct (bufA_copy g n W NZ ltac:(lia)) as (HH & K & HT). specialize (HT E). lia. Qed.

Lemma skip_twice {A} a b (l:list A) :
  0<=a -> 0<=b -> skipn (Z.to_nat b) (skipn (Z.to_nat a) l) = skipn (Z.to_nat (a+b)) l.
Proof.
  intros A0 B0. rewrite skipn_skipn. f_equal;lia.
Qed.
