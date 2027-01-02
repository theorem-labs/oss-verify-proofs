(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipReadFieldsAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module F := GzipReadFrameAU.
Module Leaf := GzRdOpsNrLeafPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAUS).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadWrapperAU GzipReadWrapperStatusAU GzipReadEmptyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Definition answer (err:Z) : Z := if ((err=?0) || (err=?(-5)))%bool then 0 else -1.

Lemma finish_when R m fr fc ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 p err :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> (err=0 \/ err=(-5) -> rw_cells psegsAUS m (p+76) [C4 (wz 0)]) -> -2^31<=err<2^31 ->
  ev R (fun ms=>exists b0 b1,
    ms=MS (mkR ra sp gp tp t0 t1 t2 (wz (answer err)) (wz (p+120)) b0 b1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 432) fc None m (seg_rom psegsAUS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (p+120)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 268) fc None m (seg_rom psegsAUS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG error again small.
  unfold answer. GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  zstep. zstep. zstep. if_false.
  unfold shadow_of. GzWKitAU.vsh p 120 SV ESV. GzWKitAU.vsh p 76 SV ESV. GzWKitAU.shz_rd SZ 15. GzWKitAU.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eqb_spec err 0) as [->|nonzero].
  - specialize (again (or_introl eq_refl)). if_true. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. if_true.
    zstep. zstep. apply evtF_done. repeat eexists.
  - rewrite (GzipReadWrapperStatusAU.distinct err 0) by lia. cbv iota. zstep. zstep. zstep.
    destruct (Z.eqb_spec err (-5)) as [->|serious].
    + specialize (again (or_intror eq_refl)). if_false. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. if_true.
      zstep. zstep. apply evtF_done. repeat eexists.
    + rewrite (GzipReadWrapperStatusAU.distinct err (-5)) by lia. apply evtF_done. repeat eexists.
Qed.

Lemma finish R m fr fc ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 p err :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] -> -2^31<=err<2^31 ->
  ev R (fun ms=>exists b0 b1,
    ms=MS (mkR ra sp gp tp t0 t1 t2 (wz (answer err)) (wz (p+120)) b0 b1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 432) fc None m (seg_rom psegsAUS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (p+120)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 268) fc None m (seg_rom psegsAUS)).
Proof. intros;apply finish_when;auto. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
Module Status := GzipReadWrapperStatusAU.
Module Wr := GzipReadWrapperAU.

Local Lemma fields_after bottom top m mm p err have :
  0<=p -> HIGHMEM_LO<=bottom -> p+248<=bottom ->
  gz_blkA m p -> rw_cells psegsAUS m (p+120) [C4 (wz err)] -> rw_cells psegsAUS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAUS m p [C4 (wz have)] -> munch [(bottom,top)] m mm -> wmono psegsAUS m mm ->
  gz_blkA mm p /\ rw_cells psegsAUS mm (p+120) [C4 (wz err)] /\ rw_cells psegsAUS mm (p+76) [C4 (wz 0)] /\
  rw_cells psegsAUS mm p [C4 (wz have)].
Proof.
  intros pos high apart block er ag hv changed wm. split.
  - eapply gz_blkA_munch;[exact pos| |exact block|exact changed].
    intros x band;cbn [outside];intuition lia.
  - split;[|split];eapply rw_cells_transport;[exact er|exact changed|exact wm| |exact ag|exact changed|exact wm| |exact hv|exact changed|exact wm|];
      cbn [disjoint_from cells_size csize];intuition lia.
Qed.

Lemma native R m fr fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo dest p L g request :
  0<p<2^64 -> GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m L p g -> GzReadM.gz_rhinv g ->
  gz_mode g=GZ_READ -> gz_again g=0 -> (Status.destination (gz_err g) 0 (gz_have g)=196 -> request=0) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> Leaf.nrl_geoA 320 (bv_unsigned sp) lo ->
  Leaf.nrl_fpA R 320 (bv_unsigned sp) -> p+248<=bv_unsigned sp-320 -> shbase_ok psegsAUS m -> gz_fpA R p ->
  ev R (fun ms=>exists y1 y3 mf,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (answer (gz_err g))) y1 (wz request) y3 (wz 0) (wz (-5)) a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAUS) /\
    munch [(bv_unsigned sp-320,bv_unsigned sp)] m mf /\ wmono psegsAUS m mf /\
    mem_inv psegsAUS mf /\ stk psegsAUS mf lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) dest (wz request) a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom psegsAUS)).
Proof.
  intros pos rep rh read idle empty valid stack geo cover apart shadow gzfp.
  destruct (GzipReadFieldsAU.status_fields m L p g rep) as (ranges & block & mode & err & again & have).
  rewrite read in mode. rewrite idle in again.
  pose proof (GzipReadFieldsAU.have_range g rh) as have_bound.
  pose proof (rdk_ranges_err g ranges) as err_bound. set (top:=bv_unsigned sp) in *.
  pose proof geo as (room & align & limit & high & img).
  pose proof cover as (image & allowed).
  assert (outer:Leaf.nrl_geoA 80 top lo) by (unfold Leaf.nrl_geoA;intuition lia).
  assert (foot:Leaf.nrl_fpA R 80 top) by (split;[exact image|eapply rng_sub;[exact allowed|lia|lia]]).
  assert (inner_sp:bv_unsigned (wz (top-80))=top-80) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  eapply evtF_cut.
  { eapply Wr.enter with (p:=p)(lo:=lo);try solve [eassumption|apply unsigned_lit;lia|left;lia|lia]. }
  intros ms (m1 & -> & saved & st1 & mi1 & wm1 & writes1). fold top in saved,st1,writes1 |- *.
  destruct (fields_after (top-80) top m m1 p (gz_err g) (gz_have g) ltac:(lia) ltac:(lia) ltac:(lia)
    block err again have writes1 wm1) as (blk1 & er1 & ag1 & hv1).
  eapply evtF_cut.
  { eapply Status.inspect with (err:=gz_err g)(again:=0)(have:=gz_have g);try solve [eassumption|lia]. }
  intros ms (v3 & ->).
  destruct (Z.eq_dec (Status.destination (gz_err g) 0 (gz_have g)) 196) as [next|stop].
  2:{ assert (dest_pc:Status.destination (gz_err g) 0 (gz_have g)=432).
      { unfold Status.destination in *;destruct (_ || _) %bool;congruence. }
      assert (ans:answer (gz_err g)=(-1)).
      { unfold answer,Status.destination in *. destruct (gz_err g=?0),(gz_err g=?-5);cbn in *;congruence. }
      rewrite dest_pc,ans. eapply evtF_mono.
      { eapply Wr.leave with (lo:=lo)(orig_ra:=ra)(len:=(-1));try eassumption;lia. }
      intros ms (-> & restored). exists dest,v3,m1. split;[unfold top;now rewrite Z_to_bv_bv_unsigned|].
      split;[|exact (conj wm1 (conj mi1 restored))].
      eapply munch_weaken;[|exact writes1]. intros x out;cbn [outside fst snd] in *;intuition lia. }
  specialize (empty next);subst request. rewrite next. eapply evtF_cut.
  { eapply Status.call;try eassumption. change (0<=0);lia. }
  intros ms (u3 & ->). eapply evtF_cut.
  { eapply GzipReadEmptyAU.native with (lo:=lo);[reflexivity|].
    unfold F.grd_fr_preA. rewrite inner_sp. split;[exact mi1|]. split;[exact st1|]. split.
    - unfold Leaf.nrl_geoA. replace ((top-80) mod 16) with (top mod 16) by (Z.div_mod_to_equations;lia).
      intuition lia.
    - split;[exact image|eapply rng_sub;[exact allowed|lia|lia]]. }
  intros ms (mf & -> & inner_writes & validf & inner_stack & wmf).
  replace (ret_pc (pc 268)) with (pc 268) by (apply bv_eq;vm_compute;reflexivity).
  unfold F.frame_size in inner_writes. rewrite inner_sp in inner_writes,inner_stack.
  destruct (fields_after (top-80-240) (top-80) m1 mf p (gz_err g) (gz_have g)
    ltac:(lia) ltac:(lia) ltac:(lia) blk1 er1 ag1 hv1 inner_writes wmf) as (blkf & erf & agf & _).
  assert (savedf:rw_cells psegsAUS mf (top-80) (Wr.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8)).
  { eapply rw_cells_transport;[exact saved|exact inner_writes|exact wmf|].
    change (disjoint_from [(top-80-240,top-80)] (top-80) 80);cbn [disjoint_from];intuition lia. }
  eapply evtF_cut.
  { eapply finish;try eassumption. }
  intros ms (b0 & b1 & ->). eapply evtF_mono.
  { eapply Wr.leave with (lo:=lo)(orig_ra:=ra)(len:=answer (gz_err g));try eassumption.
    unfold answer;destruct ((_ =? _) || (_ =? _))%bool;lia. }
  intros ms (-> & restored). exists b1,u3,mf. split;[unfold top;now rewrite Z_to_bv_bv_unsigned|]. split.
  - eapply munch_trans;eapply munch_weaken;[|exact writes1| |exact inner_writes];
      intros x out;cbn [outside fst snd] in *;intuition lia.
  - exact (conj (wmono_trans _ _ _ _ wm1 wmf) (conj validf restored)).
Qed.
