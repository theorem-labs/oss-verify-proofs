(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzRunFacts GzRunS GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC2U GzZrC2fU GzZrC4bU.
Import ListNotations.
Open Scope Z_scope.
#[local] Notation HK := (ZHooksS.hooksS ZHooksD.G0).

 
Definition zpass_in (first : bool) (g : gzst) : gzst :=
  let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
  gz_set_next_in (GpBuf 0) (gz_set_avail_in n
    (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g else g)).

Lemma zpass_in_ok : forall first g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
  GzWriteRun.gz_wokw (zpass_in first g) /\ gz_size (zpass_in first g) = gz_size g
  /\ gz_skip (zpass_in first g) = gz_skip g
  /\ gz_avail_in (zpass_in first g) = (if gz_skip g <? gz_size g then gz_skip g else gz_size g).
Proof.
  intros first g [W WX] Hs. unfold zpass_in. cbv zeta.
  set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
  pose proof W as W'. unfold gz_wok in W'.
  destruct W' as (_ & Hw2 & _ & _ & Hsk & _ & _ & _ & _ & W10).
  destruct (W10 Hs) as (Esw & (b & bs & Ein & Hzl & Hbl) & _).
  assert (Hn : 0 <= n <= gz_size g) by (unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
  assert (W1 : gz_wok (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                         (repeat 0 (Z.to_nat n)))) g else g)
               /\ GzWriteRun.gz_wokx (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                         (repeat 0 (Z.to_nat n)))) g else g)).
  { destruct first; [| split; [exact W| exact WX]].
    rewrite Ein. cbn [buf_set buf_bytes]. split.
    - apply (GzZrC2fU.wok_set_in g b bs _ W Ein); [| exact (GzZrC4bU.byte_list_splice0 bs _ Hbl)].
      unfold zlen in Hzl. rewrite (GzZrC2U.splice0_repeat bs (Z.to_nat n)) by lia.
      rewrite app_length, repeat_length, skipn_length. lia.
    - exact (GzZrC2fU.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX). }
  destruct W1 as [W1 WX1].
  assert (Es1 : gz_size (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                    (repeat 0 (Z.to_nat n)))) g else g) = gz_size g) by (destruct first; reflexivity).
  assert (Ek1 : gz_skip (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                    (repeat 0 (Z.to_nat n)))) g else g) = gz_skip g) by (destruct first; reflexivity).
  split; [split|].
  - apply GzZrC4bU.wok_pass0; [exact W1| rewrite Es1; exact Hs| rewrite Es1; exact Hn].
  - exact (GzZrC2fU.wokx_frame _ _ eq_refl eq_refl eq_refl eq_refl WX1).
  - cbn [gz_set_next_in gz_set_avail_in gz_size gz_skip gz_avail_in]. split; [exact Es1|]. split; [exact Ek1| reflexivity].
Qed.

Lemma zero_loop_run : GzZrC0U.CNZ_stmt -> forall f first g (gh : ZHooksS.zgS),
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m f first g gh = Prog.MRet (a, gh')
    /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
    /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros CNZ f. induction f as [|f IH]; intros first g gh WW Hs SW.
  - exists (0, g), gh. cbn [zero_loop]. unfold ZIface.sret. auto.
  - destruct (zpass_in_ok first g WW Hs) as (WWc & Esc & Ekc & Eac).
    change (zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m (S f) first g gh) with
      (ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m (zpass_in first g) ZW_NO_FLUSH)
         (fun rg => let '(r, g2) := rg in
            let k := (if gz_skip g <? gz_size g then gz_skip g else gz_size g) - gz_avail_in g2 in
            let g3 := gz_set_skip (gz_skip g2 - k) (gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2) in
            if r =? -1 then ZIface.sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))
            else if gz_skip g3 =? 0 then ZIface.sret (0, g3)
            else zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m f false g3) gh).
    destruct (CNZ (zpass_in first g) ZW_NO_FLUSH (gz_blks (zpass_in first g)) WWc ltac:(cbv; split; discriminate)
                ltac:(rewrite Esc; exact Hs) (Permutation_refl _) gh SW)
      as ([r g2] & gh1 & es & Erun & _ & Esch & Ecfg & _ & _ & _ & _ & _ & SW1 & Hcm).
    unfold ZIface.sbind. rewrite Erun. cbn [Prog.mbind fst snd]. cbv beta iota zeta.
    destruct Hcm as (WW2 & _ & (_ & Es2 & _ & _ & Ek2 & _ & Ea2 & _) & _).
    cbn [snd] in WW2, Es2, Ek2, Ea2.
    destruct (r =? -1).
    + eexists; exists gh1. split; [reflexivity|]. auto.
    + match goal with |- context [if ?c then _ else _] => destruct c end.
      * eexists; exists gh1. split; [reflexivity|]. auto.
      * destruct (IH false (gz_set_skip (gz_skip g2 - ((if gz_skip g <? gz_size g then gz_skip g else gz_size g)
                    - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + ((if gz_skip g <? gz_size g
                    then gz_skip g else gz_size g) - gz_avail_in g2))) g2)) gh1) as (a' & gh' & E' & S' & C' & W');
          [| | exact SW1|].
        -- destruct WW2 as [W2 WX2]. split.
           ++ apply (GzZrC2fU.wok_zupd g2 _ W2). rewrite Ek2, Ekc in *. rewrite Eac in Ea2.
              destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia.
           ++ exact (GzZrC2fU.wokx_frame g2 _ eq_refl eq_refl eq_refl eq_refl WX2).
        -- cbn [gz_set_skip gz_set_pos gz_size]. rewrite Es2, Esc. exact Hs.
        -- exists a', gh'. split; [exact E'|]. rewrite S', C', Esch, Ecfg. auto.
Qed.
