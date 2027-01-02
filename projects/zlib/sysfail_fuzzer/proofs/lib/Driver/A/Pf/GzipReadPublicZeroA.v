(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module F := GzipReadFrameA.
Module Leaf := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation ev := (ExecF.evtF psegsAS).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadWrapperA GzipReadWrapperStatusA GzipReadEmptyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Definition answer (err:Z) : Z := if ((err=?0) || (err=?(-5)))%bool then 0 else -1.

Lemma finish_when R m fr fc ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 p err :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> (err=0 \/ err=(-5) -> rw_cells psegsAS m (p+76) [C4 (wz 0)]) -> -2^31<=err<2^31 ->
  ev R (fun ms=>exists b0 b1,
    ms=MS (mkR ra sp gp tp t0 t1 t2 (wz (answer err)) (wz (p+120)) b0 b1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 412) fc None m (seg_rom psegsAS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (p+120)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 260) fc None m (seg_rom psegsAS)).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG error again small.
  unfold answer. F.gr_sv p AL SZ RV FPS.
  zstep. zstep. zstep. if_false.
  unfold shadow_of. F.vsh p 120 SV ESV. F.vsh p 76 SV ESV. F.shz_rd SZ 15. F.shz_rd SZ 9.
  zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep.
  destruct (Z.eqb_spec err 0) as [->|nonzero].
  - specialize (again (or_introl eq_refl)). if_true. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. if_true.
    zstep. zstep. apply evtF_done. repeat eexists.
  - rewrite (GzipReadWrapperStatusA.distinct err 0) by lia. cbv iota. zstep. zstep. zstep.
    destruct (Z.eqb_spec err (-5)) as [->|serious].
    + specialize (again (or_intror eq_refl)). if_false. zstep. zstep. if_false. zstep. rewrite sx32_small by lia. zstep. if_true.
      zstep. zstep. apply evtF_done. repeat eexists.
    + rewrite (GzipReadWrapperStatusA.distinct err (-5)) by lia. apply evtF_done. repeat eexists.
Qed.

Lemma finish R m fr fc ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 p err :
  gz_blkA m p -> gz_fpA R p -> ExecF.rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)] -> -2^31<=err<2^31 ->
  ev R (fun ms=>exists b0 b1,
    ms=MS (mkR ra sp gp tp t0 t1 t2 (wz (answer err)) (wz (p+120)) b0 b1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 412) fc None m (seg_rom psegsAS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (p+120)) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (p+76)) s3 (wz SHB)
          (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 260) fc None m (seg_rom psegsAS)).
Proof. intros;apply finish_when;auto. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadCallFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
Module Status := GzipReadWrapperStatusA.
Module Wr := GzipReadWrapperA.

Local Lemma fields_after bottom top m mm p err have :
  0<=p -> HIGHMEM_LO<=bottom -> p+248<=bottom ->
  gz_blkA m p -> rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)] ->
  rw_cells psegsAS m p [C4 (wz have)] -> munch [(bottom,top)] m mm -> wmono psegsAS m mm ->
  gz_blkA mm p /\ rw_cells psegsAS mm (p+120) [C4 (wz err)] /\ rw_cells psegsAS mm (p+76) [C4 (wz 0)] /\
  rw_cells psegsAS mm p [C4 (wz have)].
Proof.
  intros pos high apart block er ag hv changed wm. split.
  - eapply gz_blkA_munch;[exact pos| |exact block|exact changed].
    intros x band;cbn [outside];intuition lia.
  - split;[|split];eapply rw_cells_transport;[exact er|exact changed|exact wm| |exact ag|exact changed|exact wm| |exact hv|exact changed|exact wm|];
      cbn [disjoint_from cells_size csize];intuition lia.
Qed.

Lemma native R m fr fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo dest p L g :
  0<p<2^64 -> GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g -> GzReadM.gz_rhinv g ->
  gz_mode g=GZ_READ -> gz_again g=0 -> Status.destination (gz_err g) 0 (gz_have g)=188 ->
  mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) -> Leaf.nrl_geoA 352 (bv_unsigned sp) lo ->
  Leaf.nrl_fpA R 352 (bv_unsigned sp) -> p+248<=bv_unsigned sp-352 -> shbase_ok psegsAS m -> gz_fpA R p ->
  ev R (fun ms=>exists y1 y3 mf,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (answer (gz_err g))) y1 (wz 0) y3 (wz (-5)) a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    munch [(bv_unsigned sp-352,bv_unsigned sp)] m mf /\ wmono psegsAS m mf /\
    mem_inv psegsAS mf /\ stk psegsAS mf lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) dest (wz 0) a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom psegsAS)).
Proof.
  intros pos rep rh read idle next valid stack geo cover apart shadow gzfp.
  destruct (GzipReadCallFrameA.status_fields m L p g rep) as (ranges & block & mode & err & again & have).
  rewrite read in mode. rewrite idle in again.
  pose proof (GzipReadCallFrameA.have_range g rh) as have_bound.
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
  intros ms (v3 & ->). rewrite next. eapply evtF_cut.
  { eapply Status.call;try eassumption. change (0<=0);lia. }
  intros ms (u3 & ->). eapply evtF_cut.
  { eapply GzipReadEmptyA.native with (lo:=lo);[reflexivity|].
    unfold F.grd_fr_preA. rewrite inner_sp. split;[exact mi1|]. split;[exact st1|]. split.
    - unfold Leaf.nrl_geoA. replace ((top-80) mod 16) with (top mod 16) by (Z.div_mod_to_equations;lia).
      intuition lia.
    - split;[exact image|eapply rng_sub;[exact allowed|lia|lia]]. }
  intros ms (mf & -> & inner_writes & validf & inner_stack & wmf).
  replace (ret_pc (pc 260)) with (pc 260) by (apply bv_eq;vm_compute;reflexivity).
  unfold F.frame_size in inner_writes. rewrite inner_sp in inner_writes,inner_stack.
  destruct (fields_after (top-80-272) (top-80) m1 mf p (gz_err g) (gz_have g)
    ltac:(lia) ltac:(lia) ltac:(lia) blk1 er1 ag1 hv1 inner_writes wmf) as (blkf & erf & agf & _).
  assert (savedf:rw_cells psegsAS mf (top-80) (Wr.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8)).
  { eapply rw_cells_transport;[exact saved|exact inner_writes|exact wmf|].
    change (disjoint_from [(top-80-272,top-80)] (top-80) 80);cbn [disjoint_from];intuition lia. }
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
