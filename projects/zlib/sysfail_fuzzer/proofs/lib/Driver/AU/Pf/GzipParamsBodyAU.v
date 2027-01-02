(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Module Guard := GzipParamsGuardAU.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation segs := psegsAUS.

Section Body.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (m:word -> option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variables (p lv sv:Z).
  Local Notation ev pc regs := (evtF segs R Q (MS regs F pc fc None m (seg_rom segs))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzsetparams+ofs+8))).
  Local Notation reg link v0 v1 v2 v3 r3 r7 :=
    (mkR link sp gp tp t0 t1 t2 s0 (wz sv) v0 v1 v2 v3 a4 a5 a6 a7 (wz lv) r3 (wz p) (wz SHB) s6 r7 s8 s9 s10 s11 t3 t4 t5 t6).
  Local Notation out link v0 v1 v2 v3 := (reg link v0 v1 v2 v3 (wz (p+96)) (wz (shadow_of (p+96)))).
  Local Notation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Lemma settings level strategy :
    0<p -> p+248<=2^47 -> -2^31<=lv<2^31 -> -2^31<=sv<2^31 ->
    Guard.field R m p 96 level -> Guard.field R m p 100 strategy -> image_range ->
    (lv=level -> sv=strategy -> ev (pc 0x200) (out ra (wz 0) (wz p) (wz sv) (wz 0))) ->
    (lv<>level \/ sv<>strategy -> forall u v w, ev (pc 0x118) (out ra u (wz p) v w)) ->
    ev (pc 0xd0) (reg ra a0 a1 a2 a3 s3 s7).
  Proof.
    intros pos bound lrange srange (lr & rl & sl & xl & cl) (sr & rt & st & xt & ct) img same changed.
    unfold GzStateS.gz_s32 in lr,sr. change (rng R (p+96) 4) in rl. change (rng R (p+100) 4) in rt.
    unfold shadow_of in *. do 6 zstep. if_false. zstep. rewrite (F_fmt_fp_lib.sx32_lit level) by lia. zstep.
    rewrite Guard.signed_eqb by lia. destruct (Z.eqb_spec lv level) as [->|different].
    - cbn [negb]. do 6 zstep. if_false. zstep. rewrite (F_fmt_fp_lib.sx32_lit strategy) by lia. zstep.
      rewrite Guard.signed_eqb by lia. destruct (Z.eqb_spec sv strategy) as [->|different].
      + cbn [negb]. do 2 zstep. apply same;reflexivity.
      + cbn [negb]. apply changed. auto.
    - cbn [negb]. apply changed. auto.
  Qed.

  Lemma skip pending :
    0<p -> p+248<=2^47 -> -2^63<=pending<2^63 -> image_range ->
    rng R (p+112) 8 -> rng R (shadow_of (p+112)) 1 ->
    ov_read_bytes segs m (wa (shadow_of (p+112))) 1=Some [Z_to_bv 8 0] -> rw_cells segs m (p+112) [C8 (wz pending)] ->
    (pending=0 -> ev (pc 0x148) (out ra (wz 0) (wz p) (wz 0) a3)) ->
    (pending<>0 -> ev (wz AddrAUS.f_gz_zero) (out (pc 0x13c) (wz p) (wz p) (wz 0) a3)) ->
    ev (pc 0x118) (out ra a0 (wz p) a2 a3).
  Proof.
    intros pos bound signed img data shade zero value empty fill. unfold shadow_of in *.
    do 5 zstep. if_false. zstep. zstep. rewrite Guard.signed_eqb by lia.
    destruct (Z.eqb_spec pending 0) as [->|nonzero].
    - apply empty. reflexivity.
    - do 2 zstep. now apply fill.
  Qed.
  Lemma buffer size avail :
    0<p -> p+248<=2^47 -> image_range ->
    GzStateS.gz_u32 size -> Guard.access R m p 40 (C4 (wz size)) ->
    GzStateS.gz_u32 avail -> Guard.access R m p 144 (C4 (wz avail)) ->
    (size=0 -> ev (pc 0x1ac) (out ra (wz 0) (wz p) (wz 0) a3)) ->
    (size<>0 -> avail=0 -> ev (wz AddrAUS.f_deflateParams)
      (out (pc 0x1a8) (wz (p+136)) (wz lv) (wz sv) a3)) ->
    (size<>0 -> avail<>0 -> ev (wz AddrAUS.f_gz_comp)
      (out (pc 0x18c) (wz p) (wz 5) (wz 0) a3)) ->
    ev (pc 0x148) (out ra a0 (wz p) a2 a3).
  Proof.
    intros pos bound img size_range (rs & ss & xs & cs) avail_range (ra' & sa & xa & ca) store params compress.
    unfold GzStateS.gz_u32 in *. change (rng R (p+40) 4) in rs. change (rng R (p+144) 4) in ra'.
    unfold shadow_of in *. do 5 zstep. if_false. zstep. zstep.
    rewrite gzgets_sitePSU_walk.sx32_eqb0 by lia. destruct (Z.eqb_spec size 0) as [->|live].
    - apply store. reflexivity.
    - do 5 zstep. if_false. zstep. zstep. rewrite gzgets_sitePSU_walk.sx32_eqb0 by lia.
      destruct (Z.eqb_spec avail 0) as [->|pending].
      + do 4 zstep. apply params;auto.
      + do 3 zstep. apply compress;auto.
  Qed.

  Lemma zero_result r :
    -2^31<=r<2^31 -> image_range ->
    (r = -1 -> ev (pc 0x1d8) (out ra (wz (-1)) (wz p) (wz (-1)) a3)) ->
    (r <> -1 -> ev (pc 0x148) (out ra (wz r) (wz p) (wz (-1)) a3)) ->
    ev (pc 0x13c) (out ra (wz r) a1 a2 a3).
  Proof.
    intros range img failed passed. do 3 zstep. rewrite Guard.signed_eqb by lia.
    destruct (Z.eqb_spec r (-1)) as [->|other];[apply failed|apply passed];auto.
  Qed.

  Lemma drain_result r :
    -2^31<=r<2^31 -> image_range ->
    (r = -1 -> ev (pc 0x1f4) (out ra (wz (-1)) (wz p) (wz (-1)) a3)) ->
    (r <> -1 -> ev (wz AddrAUS.f_deflateParams) (out (pc 0x1a8) (wz (p+136)) (wz lv) (wz sv) a3)) ->
    ev (pc 0x18c) (out ra (wz r) a1 a2 a3).
  Proof.
    intros range img failed passed. do 3 zstep. rewrite Guard.signed_eqb by lia.
    destruct (Z.eqb_spec r (-1)) as [->|other].
    - apply failed;auto.
    - do 4 zstep. apply passed;auto.
  Qed.
  Lemma error_value err (from_zero:bool) :
    0<p -> p+248<=2^47 -> s0=wz (p+120) -> s6=wz (shadow_of (p+120)) ->
    Guard.field R m p 120 err -> image_range ->
    ev (pc 0x200) (out ra (wz err) a1 a2 a3) ->
    ev (if from_zero then pc 0x1d8 else pc 0x1f4) (out ra a0 a1 a2 a3).
  Proof.
    intros pos bound -> -> (range & rdata & rshade & xshade & cell) img done.
    change (rng R (p+120) 4) in rdata. unfold shadow_of in *. unfold GzStateS.gz_s32 in range.
    destruct from_zero;do 2 zstep;[if_true|if_false];zstep;rewrite F_fmt_fp_lib.sx32_lit by lia;exact done.
  Qed.

  Lemma params_return : image_range ->
    ev (pc 0x1ac) (out ra a0 (wz p) a2 a3) -> ev (pc 0x1a8) (out ra a0 a1 a2 a3).
  Proof. intros img done. zstep. exact done. Qed.

  Lemma store level strategy :
    0<p -> p+248<=2^47 -> gz_blkA m p -> gz_fpA R p -> mem_inv segs m -> image_range ->
    rw_cells segs m (p+96) [C4 (wz level)] -> rw_cells segs m (p+100) [C4 (wz strategy)] ->
    (forall mx, munch [(p+96,p+104)] m mx -> wmono segs m mx -> mem_inv segs mx ->
      rw_cells segs mx (p+96) [C4 (wz lv)] -> rw_cells segs mx (p+100) [C4 (wz sv)] ->
      evtF segs R Q (MS (out ra (wz 0) (wz (p+100)) a2 a3) F (pc 0x200) fc None mx (seg_rom segs))) ->
    ev (pc 0x1ac) (out ra a0 (wz p) a2 a3).
  Proof.
    intros pos bound ordinary fp inv img level_cell strategy_cell done.
    pose proof (Guard.access_at R m p 96 (C4 (wz level)) ordinary fp ltac:(lia) ltac:(cbn;lia) level_cell)
      as (wlevel & slevel & xlevel & _). change (rng R (p+96) 4) in wlevel.
    pose proof (munch_refl [(p+96,p+104)] m) as changed. pose proof (wmono_refl segs m) as mono.
    unfold shadow_of in *. do 2 zstep. if_false. zstep.
    match goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (ordinary1:gz_blkA mx p) by (eapply gz_blkA_munch;[lia| |exact ordinary|eassumption];
        intros x band;destruct ordinary as (_ & _ & addr);unfold amem_rng,HIGHMEM_LO,SHB in *;cbn [outside];intuition lia);
      pose proof (Guard.access_at R mx p 100 (C4 (wz strategy)) ordinary1 fp ltac:(lia) ltac:(cbn;lia) ltac:(eassumption)) as (wstrategy & sstrategy & xstrategy & _)
    end.
    change (rng R (p+100) 4) in wstrategy. unfold shadow_of in sstrategy,xstrategy.
    do 5 zstep. if_false. do 3 zstep. eapply done;eassumption.
  Qed.
End Body.
