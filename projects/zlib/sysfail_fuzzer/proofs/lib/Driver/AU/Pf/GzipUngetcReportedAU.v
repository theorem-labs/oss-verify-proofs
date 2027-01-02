(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState ZBridge Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU AddrAUS GzOpenSAU GzCallInstSAU GzCallAU LibRepFullA GzRepsCAU GzRdOpsKSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzRhinvCAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcNativeFiledAU GzipReadRetryFrameAU GzipReadRetryFactsAU DriverAstrUngetcRoomFiledAU
  GzipGetcReadTraceAU GzipGetcCallerAU GzipGetcIdleAU SAU_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipUngetcNativeFiledAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation thread := (wz RATP_A).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.

Lemma count_cell m d lib p h : handle m d lib p h ->
  rw_cells image m p [C4 (wz(gz_have h))].
Proof.
  intros live. destruct (proj1 (proj1 live)) as (pa & ma & inn & out & nx & st & jk & hw & ef & rs & fn & ni & no & ao & p1 & p2 & z1 & z2 & self & cells & _).
  replace p with (p+Z.of_nat 0) by lia. exact (File.field m p _ 0%nat _ cells eq_refl).
Qed.

Local Notation errx d lib p g := (GzOpenSAU.gz_error_xA (table d lib) p g).
Local Notation room_message := (Some GzRdOpsM.msg_ungetc_room).

Theorem returned {rc:runConstT} resv D T F FB R Rx Ry m mm final s sx sy d dx dy c la lib libx liby fc fcx fcy p g h out ch
   t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s8 s9 s10  t3 t4 t5 t6 fr :
  0<D -> gz_mode g=GZ_READ -> gz_mode h=GZ_READ ->
  M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) ->
  pre resv D T (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> handle mm dx libx p h ->
  post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (fp d lib p g) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx ->
  GzCallAU.gz_bkeepA d dx lib (fp d lib p g) -> GzCallAU.gz_lkeepA d dx lib libx ->
  gz_self h=gz_self g -> (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) -> d_alloc_n d<=d_alloc_n dx ->
  post D (wz(ac_s1 F)) thread (ac_L F) Rx (ac_lb F++la) libx (win F FB) (errx dx libx p h) (ac_lo F) mm sy dy final liby fcy (ac_ab F) Ry ->
  GzCallAU.gz_bkeepA dx dy libx (errx dx libx p h) -> GzCallAU.gz_lkeepA dx dy libx liby ->
  GzipReadRetryFactsAU.fresh dx dy -> (exists allocated,out=gz_error_m h ZIface.Z_DATA_ERROR room_message allocated) ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA final (table dy liby) p out ->
  GzStateBlkA.gz_in_heapA (table dy liby) out liby ->
  File.returned_at D F FB R d s m c p g ch s9 s10  ((-1,out),dy) sy Ry
    (MS (arm_regsSAU F FB (wz(FB+224)) ret (wz(ac_gp F)) thread t0 t1 t2 (wz (-1)) b1 b2 b3 b4 b5 b6 b7
      (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (ret_pc ret) fcy None final (seg_rom image)).
Proof.
  intros depth mode read opened parent old current first kept listed self owned counter report after keep fresh [allocation ->] rep heap.
  assert (with_io:post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
    (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a) (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact first|intros;now left]. }
  destruct (GzipReadRetryFrameAU.diagnostic resv D T (ac_L F) R Rx Ry m s d (ac_lb F++la) lib (win F FB) ret
    (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) p g 0 sx dx mm libx fcx h sy dy final liby fcy
    depth ltac:(lia) parent with_io kept listed current self owned counter report after keep fresh) as (joined & _ & maps).
  exists la,lib,liby,final,fcy,fr,ret,t0,t1,t2,b1,b2,b3,b4,b5,b6,b7,s8,t3,t4,t5,t6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact old|]. split;[lia|]. split;[destruct allocation;change (gz_mode h=gz_mode g);congruence|].
  split;[exact (conj (DriverAstrUngetcRoomFiledAU.error_handle mm dx libx p h final dy liby allocation read current rep) heap)|]. split;[exact maps|].
  eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact joined|].
  intros a [inside|empty];[exact inside|unfold GzReadP.in_buf in empty;lia].
Qed.
