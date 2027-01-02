(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateApi2 DeflateParams DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog Api14 DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdZbTopU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNoGuardU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiLf2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdRdiBlkDefU.
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Local Open Scope Z_scope.

 
 
 

Theorem blk_params_pm : forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (out_cap level st : Z),
  ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
  0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
  0 <= out_cap < 2^31 ->
  DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
  (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
  dsk_blk ds ->
  dsk_blk (fst (deflateParams_pm gzh ds (mkZCall [] out_cap z) level st)).
Proof.
  intros gzh ds z out_cap level st R4 RD TI TO DT OC HP NUL BYX (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_params_pm gzh ds (mkZCall [] out_cap z) level st LF) |].
   
  pose proof (ZdNoGuardU.rdi_deflate_bad_false gzh ds z 0 out_cap Z_BLOCK RD) as BAD.
  pose proof (ZdRdiDeflU.rdi_deflate_ok gzh ds z [] out_cap Z_BLOCK R4 RD TI TO DT (Forall_nil _)
                ltac:(reflexivity) OC ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) BAD HP NUL BYX) as RDy.
  pose proof (ZdRdiSymLoU.symlo_deflate_gm_rdi gzh ds z (mkZCall [] out_cap z) Z_BLOCK RD SL) as SLy.
  rewrite ZdDeflResGU.gm_fstG in RDy, SLy.
  unfold deflateParams_pm, deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call (mkZCall [] out_cap z)) as cs eqn:Ecs.
  assert (SL0 : r_symlo (set_strm ds cs)) by exact (ZdRdiSymLoU.symlo_set_strm ds cs SL).
  assert (Z0 : ds_level (set_strm ds cs) = 0 -> ds_sym_next (set_strm ds cs) = 0)
    by exact (ZdZbTopU.sn0_rdi ds z RD).
  destruct (deflateStateCheck (set_strm ds cs)); [cbn [fst]; exact SL0 |].
  destruct (((if level =? Z_DEFAULT_COMPRESSION then 6 else level) <? 0)
            || (9 <? (if level =? Z_DEFAULT_COMPRESSION then 6 else level)) || (st <? 0) || (Z_FIXED <? st));
    [cbn [fst]; exact SL0 |].
  destruct ((negb (st =? ds_strategy (set_strm ds cs))
             || negb (cfg_func (ds_level (set_strm ds cs)) =? cfg_func (if level =? Z_DEFAULT_COMPRESSION then 6 else level)))
            && negb (ds_last_flush (set_strm ds cs) =? -2)).
  -  
    subst cs.
    destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call (mkZCall [] out_cap z))) Z_BLOCK) as [y e].
    cbn [fst] in RDy, SLy.
    destruct (e =? Z_STREAM_ERROR); [cbn [fst]; exact SLy |].
    destruct (negb (cs_avail_in (ds_strm y) =? 0)
              || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)); [cbn [fst]; exact SLy |].
    cbn [fst]. exact (ZdRdiSymLoU.symlo_params_switch_rdi y _ _ st RDy SLy).
  -  
    cbn [fst]. exact (ZdRdiSymLoU.symlo_params_switch (set_strm ds cs) _ st Z0 SL0).
Qed.

 
 
 

Lemma blk_copy_run : forall {G} (hk : zhooks G) s g a g' dd,
  Api14.deflateCopy14_m hk s g = Prog.MRet (a, g') -> fst a = Some dd -> dsk_blk s -> dsk_blk dd.
Proof.
  intros G hk s g a g' dd E Hs (LF & SL). unfold Api14.deflateCopy14_m in E. destruct (deflateStateCheck s).
  { cbn in E. injection E as <- _. discriminate Hs. }
  unfold sbind in E. apply BudApi.prog_bind_ret in E as ([r0 g1] & _ & E). cbn [fst snd] in E.
  destruct r0 as [[b0 x0]|]; [| cbn in E; injection E as <- _; discriminate Hs].
  apply BudApi.prog_bind_ret in E as ([rw g2] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rp g3] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rh g4] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rb g5] & _ & E). cbn [fst snd] in E.
  destruct rw as [[bw ?]|], rp as [[bp ?]|], rh as [[bh ?]|], rb as [[bb ?]|];
    try (cbn in E; injection E as <- _; injection Hs as <-;
         split; [apply (ZdRdiLf2U.lf2_of_lf4 s); [reflexivity | exact LF]
                | apply (ZdRdiSymLoU.symlo_of_sl4 s); [reflexivity | exact SL]]);
    unfold sbind in E;
    repeat (apply BudApi.prog_bind_ret in E as ([? ?] & _ & E); cbn [fst snd] in E);
    cbn in E; injection E as <- _; discriminate Hs.
Qed.

 
 
 

Lemma sLM_blk : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method,
  dsk_blk (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method).
Proof.
  intros. destruct (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method)
    as (S1 & S2 & _ & S4 & _ & _ & _ & _ & _ & _ & _ & _ & S13 & _).
  split; [apply ZdRdiLf2U.lf2_bnd; [rewrite S1, S4; reflexivity | exact S2] | exact (ZdRdiSymLoU.symlo_sn0 _ S13)].
Qed.

Lemma blk_init2_run : forall t sc cf zc lvl method wb ml st a g' ds,
  deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> dsk_blk ds.
Proof.
  intros t sc cf zc lvl method wb ml st a g' ds E Hs.
  destruct (ZLogDefInit.deflateInit2_run ZHooksD.req_fa t sc cf zc lvl method wb ml st ZLogDefInit.req_fa_ok)
    as (r & g2 & E2 & _ & _ & CASES).
  change (ZLogDefInit.ggh t sc cf 0 []) with (ZHooksD.mkG t sc cf []) in E2. rewrite E2 in E. injection E as <- _.
  destruct CASES as [[N _]|(_ & _ & _ & _ & _ & _ & Hr & _)]; [rewrite N in Hs; discriminate Hs|].
  rewrite Hr in Hs. injection Hs as <-.
  unfold ZLogDefInit.gsOK. apply sLM_blk.
Qed.

Lemma blk_init2_14_run : forall t sc cf zc lvl method wb ml st a g' ds,
  Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> dsk_blk ds.
Proof. intros t sc cf zc lvl method wb ml st a g' ds. rewrite ZLogCompress.deflateInit2_14_G0. apply blk_init2_run. Qed.
