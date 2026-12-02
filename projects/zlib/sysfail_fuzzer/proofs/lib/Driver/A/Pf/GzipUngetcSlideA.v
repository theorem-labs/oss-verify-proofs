(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCutsA GzRdOpsNrLeafPfA GzUngetcWalkRoomA GzUngetcWalkSlideA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Slide.
Context {rc:runConstT}.
Variables (R:ExecF.footprint) (Q:machine_state->Prop) (spz lo p:Z) (g:gzst) (m:word->option byte).
Variables (pa ma ia oa nx st0 jk hw ef rs fn ni no ao:Z) (pad1 pad2 zr1 zr2 fb bytes:list byte).
Variables (w n:nat) (r:Z).
Local Notation fields h := (gz_cells h pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Local Notation steps := (ExecF.evtF psegsAS R Q).
Theorem shift (ra gp tp t0 t1 t2 s0 a0 a1 a3 a4 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  gz_mode g=GZ_READ -> gz_next g=0 -> gz_have g=Z.of_nat n -> 2*gz_size g=Z.of_nat w ->
  (0<n<w)%nat -> gz_size g<2^30 -> length bytes=w -> 0<=spz<2^64 -> 0<p -> 0<oa ->
  amem_rng oa (Z.of_nat w) -> (oa+Z.of_nat w<=p \/ p+248<=oa) -> (oa+Z.of_nat w <= spz-192 \/ spz<=oa) ->
  mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) -> rw_cells psegsAS m (spz + -192) [CB 192 fb] ->
  nrl_geoA 192 spz lo -> nrl_fpA R 192 spz -> (p+248<=spz-192 \/ spz<=p) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAS m p (fields g) -> rw_cells psegsAS m oa [CB w bytes] -> rng R oa (Z.of_nat w) ->
  shz_last_ok oa (Z.of_nat w) r -> u8ro psegsAS m (shadow_of oa) (shz_bytes oa (Z.of_nat w) r) ->
  rng R (shadow_of oa) (Z.of_nat (nshz oa (Z.of_nat w))) ->
  (forall m' u1 v3 v4 v5,
     munch [(oa,oa+Z.of_nat w);(p+8,p+16)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
     stk psegsAS m' lo (spz + -192) -> rw_cells psegsAS m' (spz + -192) [CB 192 fb] -> gz_blkA m' p ->
     rw_cells psegsAS m' p (fields (GzRdOpsM.gz_slide g)) ->
     rw_cells psegsAS m' oa [CB w (firstn (w-n) bytes ++ firstn n bytes)] ->
     GzStateA.blk_shA m' oa (Z.of_nat w) ->
     steps (MS (mkR ra (wz(spz + -192)) gp tp (wz(oa+Z.of_nat w)) (wz(oa+Z.of_nat w-1))
       (wz(oa+Z.of_nat n-1)) s0 (wz p) (wz(p+8)) u1 (wz(Z.shiftr p 3+SHB)) (wz(Z.shiftr p 3+SHB+1))
       (wz(Z.shiftr p 3+SHB+7)) (wz(oa+(Z.of_nat w-Z.of_nat n))) (wz(oa+Z.of_nat n)) (wz(-Z.of_nat n))
       (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 t6) fr (wz GZUA_INS) fc None m' (seg_rom psegsAS))) ->
  steps (MS (mkR ra (wz(spz + -192)) gp tp t0 t1 t2 s0 (wz p) a0 a1 (wz(Z.shiftr p 3+SHB))
      a3 a4 (wz(2*gz_size g)) (wz(gz_have g)) a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz GZUA_ROOM) fc None m (seg_rom psegsAS)).
Proof.
  intros mode next have cap room size length0 sp pos addr client apart below valid stack saved geo foot handles block hfp
    handle buffer buf_fp last shadow sh_fp K.
  eapply gzua_room with (g:=g)(oa:=oa); [exact mode|lia|lia|lia|exact pos|exact addr|
     unfold amem_rng,HIGHMEM_LO,SHB in client;lia|exact valid|exact (proj1 foot)|exact block|exact hfp|exact handle|congruence|].
  intros _ v0 v1 v2 v5 v6 -> -> -> -> ->;rewrite have,cap.
  eapply gzua_slide_loop with (j:=n)(k:=0%nat)(g:=g)(lo:=lo)(mI:=m)(r:=r)(o:=bytes);
    [lia|lia|lia|exact length0|exact sp|exact pos|exact addr|exact client|exact apart|exact below|exact valid|exact stack|
     exact saved|exact geo|exact foot|exact handles|exact block|exact hfp|exact handle| |exact buf_fp|exact last|exact shadow|
     exact sh_fp|apply munch_refl|apply wmono_refl|].
  { rewrite !Nat.sub_0_r,firstn_all2 by lia. rewrite skipn_all2 by (rewrite length_firstn;lia). now rewrite app_nil_r. }
  intros m1 b3 b4 b5 copied write1 valid1 stack1 saved1 blk1 handle1 buf1 sh1.
  eapply gzua_slide_done with (g:=g)(oa:=oa)(A5:=oa+Z.of_nat w)(A7:= -Z.of_nat n)(v:=Z.of_nat w-Z.of_nat n)(lo:=lo);
    [exact mode|lia|lia|exact sp|exact pos|exact valid1|exact stack1|exact saved1|exact geo|exact foot|exact handles|
     exact blk1|exact hfp|exact handle1|].
  intros m2 u1 pointer write2 valid2 stack2 saved2 handle2.
  apply K;try assumption.
  - intros x outside;cbn [Frame.outside fst snd] in outside. destruct outside as (out & field & _).
    rewrite (pointer x (conj field I));exact (copied x (conj out I)).
  - eapply wmono_trans;eassumption.
  - eapply gz_blkA_munch;[lia| |exact blk1|exact pointer].
    intros x shadowx. cbn [Frame.outside fst snd]. pose proof (proj2 (proj2 blk1)) as bounds.
    unfold amem_rng in bounds;destruct bounds;split;try exact I;lia.
  - rewrite <-cap,<-have in handle2. exact handle2.
  - eapply DrvAgree.rw_cells_magree;[apply DrvAgree.magree_of_munch;[exact pointer|exact write2]|exact buf1|].
    cbn [cells_size csize Frame.outside fst snd]. intros;split;[lia|exact I].
  - split;[|exact client]. assert (unchanged:forall x, oa<=x<oa+Z.of_nat w -> m2 (wa(shadow_of x))=m1 (wa(shadow_of x))).
    { intros x span. apply pointer. pose proof (proj2 (proj2 blk1)) as pb.
      assert (band:SHB<=shadow_of x<HIGHMEM_LO).
      { unfold shadow_of,amem_rng,HIGHMEM_LO,SHB in *. rewrite Z.shiftr_div_pow2 by lia.
        change (2^3) with 8;Z.div_mod_to_equations;lia. }
      rewrite wa_unsigned by (unfold HIGHMEM_LO,SHB in band;lia).
      cbn [Frame.outside fst snd]. unfold amem_rng in pb;destruct pb;split;try exact I;lia. }
    eapply GzStateA.shz_agreeA;[lia|exists r;exact (conj last sh1)|apply unchanged;lia|exact unchanged].
Qed.
End Slide.
