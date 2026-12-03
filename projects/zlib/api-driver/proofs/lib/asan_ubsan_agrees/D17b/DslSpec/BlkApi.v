(*        (          ; "U-MODEL rows 18 / 19",             's        of         the predicate ZdRdiBlkDefU.dsk_blk
   rides in the arm budget, BudDef.dbud's per-slot fact): what each deflate API model call the ARMS run does to
   [dsk_blk], in the shapes the budget's keep lemmas read (BudApi's shapes, for BudKeepB / BudKeepC's arm lemmas).
   The rows over a plain model call are DU/Zd/ZdRdiSymLoU's last section, used as they are:
     arm 5 tune            ZdRdiSymLoU.blk_tune
     arm 6 set-dictionary  ZdRdiSymLoU.blk_setdict14        (needs dsk_rdi: the slot's Pdef)
     arm 8 set-header      ZdRdiSymLoU.blk_sethdr, blk_reset14
     arm 9 prime           ZdRdiSymLoU.blk_prime14, blk_reset14
     arm 10 deflate        ZdRdiSymLoU.blk_deflate_gm       (needs dsk_rdi and 0 <= flush)
     arm 13 reset          ZdRdiSymLoU.blk_reset14, blk_resetkeep14 (the keep-reset needs dsk_rdi)
   HERE, the three calls whose arm-side shape is not a plain model call:
     arm 4 params          [blk_params_pm]: DeflateGz.deflateParams_pm whole (its inner deflate(Z_BLOCK), then the
                           switch), under ZdCpParamsU.CPRIME_PARAMS's premises without its guard disjunct (ZdNoGuardU
                           gives `dslp_deflate_bad .. = false` from dsk_rdi);
     arm 12 copy           [blk_copy_run]: over a run of Api14.deflateCopy14_m under any hooks (as BudApi.copy_sp3);
     want_def / arm 3      [blk_init2_run], [blk_init2_14_run]: a stream deflateInit2_ returns under the DSL's hooks
                           (as BudApi.init2_sp3 / init2_14_sp3), from [sLM_blk].
   Model level, image free. No Admitted, no Axiom. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz Deflate
  DeflateApi2 DeflateParams DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog Api14 DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdZbTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdNoGuardU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiLf2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiBlkDefU.
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** arm 4: deflateParams as the arm calls it *)
(* ===================================================================== *)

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
  (* the inner flush's result: dsk_rdi (RDI_DEFLATE) and r_symlo *)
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
  - (* the flush, then maybe the switch on its result *)
    subst cs.
    destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call (mkZCall [] out_cap z))) Z_BLOCK) as [y e].
    cbn [fst] in RDy, SLy.
    destruct (e =? Z_STREAM_ERROR); [cbn [fst]; exact SLy |].
    destruct (negb (cs_avail_in (ds_strm y) =? 0)
              || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)); [cbn [fst]; exact SLy |].
    cbn [fst]. exact (ZdRdiSymLoU.symlo_params_switch_rdi y _ _ st RDy SLy).
  - (* no flush: the switch on the call's state *)
    cbn [fst]. exact (ZdRdiSymLoU.symlo_params_switch (set_strm ds cs) _ st Z0 SL0).
Qed.

(* ===================================================================== *)
(** ** arm 12: a copy deflateCopy returns has the source's fields *)
(* ===================================================================== *)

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

(* ===================================================================== *)
(** ** want_def / arm 3: a stream deflateInit2_ returns under the DSL's hooks *)
(* ===================================================================== *)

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
