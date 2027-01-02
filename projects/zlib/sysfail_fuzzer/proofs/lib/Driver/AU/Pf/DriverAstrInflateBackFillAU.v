(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackNativeFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Bytes Frame ZBridge InitMem RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA GzMemsetLawAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AMemsetW AsanMemset6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackNativeFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Back := DriverAstrInflateBackFrameAU.
Module MSet := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Definition offset (stream:bool) := if stream then 544 else 696.
Definition width (stream:bool) := if stream then 112%nat else 32%nat.

Lemma byte_slice segs m a bs off n :
 bytes_at segs m a bs -> (off+n<=length bs)%nat -> bytes_at segs m (a+Z.of_nat off) (firstn n (skipn off bs)).
Proof.
 intros h inside. rewrite <- (firstn_skipn off bs) in h. apply Mem.bytes_at_app in h as [_ h].
 rewrite length_firstn in h. replace (Nat.min off (length bs)) with off in h by lia.
 rewrite <- (firstn_skipn n (skipn off bs)) in h. apply Mem.bytes_at_app in h as [h _]. exact h.
Qed.

Section Fill.
Context {rc:runConstT}.
Context {rep:mem->DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj->list Z->list (AsanCtrl.aptr*Z*Z)%type->list (AsanCtrl.aptr*Z*Z)%type->Prop}.
Variables (F:actxA) (fb:Z).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:Block.ablk fb (fb+1024)).
Lemma shadows R d s m c sv cl stream :
 DriverAstrInflateBackNativeFrameAU.frame F fb sv rep R d s m c cl 0 ->
 shz0 psegsAUS m (fb+offset stream) (Z.of_nat (width stream)) /\
 wr_at psegsAUS m (shadow_of fb+64) 32.
Proof.
 intros slot. pose proof slot as (_ & state & _ & (_ & _ & _ & pre & post) & _ & cells).
 pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb R d s m c state) as aligned.
 pose proof cells as [[_ data] center].
 split.
 - unfold shz0,u8ro. destruct stream;cbn [offset width].
   + replace (shadow_of (fb+544)) with (shadow_of fb+68+Z.of_nat 0) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
     replace (nshz (fb+544) (Z.of_nat 112)) with 14%nat by (unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;replace ((fb+544+Z.of_nat 112-1)/8-(fb+544)/8+1) with 14 by (Z.div_mod_to_equations;lia);reflexivity).
     exact (byte_slice _ _ _ _ 0 14 data ltac:(vm_compute;lia)).
   + replace (shadow_of (fb+696)) with (shadow_of fb+68+Z.of_nat 19) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
     replace (nshz (fb+696) (Z.of_nat 32)) with 4%nat by (unfold nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;replace ((fb+696+Z.of_nat 32-1)/8-(fb+696)/8+1) with 4 by (Z.div_mod_to_equations;lia);reflexivity).
     exact (byte_slice _ _ _ _ 19 4 data ltac:(vm_compute;lia)).
 - pose proof (proj2 pre) as left. pose proof (proj2 post) as right.
   change (wr_at psegsAUS m (shadow_of fb) 68) in left. change (wr_at psegsAUS m (shadow_of fb+68) 24) in center.
   change (wr_at psegsAUS m (shadow_of fb+68+24) 16) in right.
   assert (both : wr_at psegsAUS m (shadow_of fb+68) (24+16)).
   { apply (proj2 (Stdio_pure.wr_at_app psegsAUS m (shadow_of fb+68) 24 16 ltac:(lia) ltac:(lia)));split;assumption. }
   assert (whole : wr_at psegsAUS m (shadow_of fb) (68+(24+16))).
   { apply (proj2 (Stdio_pure.wr_at_app psegsAUS m (shadow_of fb) 68 (24+16) ltac:(lia) ltac:(lia)));split;assumption. }
   eapply InitMem.wr_at_sub;[exact whole|lia|lia].
Qed.

Variables (ra gp tp t0 t1 t2 x8 x9 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
Local Abbreviation return_regs D a b c v1 v2 v3 v4 v5 v6 v7 h i j k :=
 (mkR ra (wz (ac_s1 F)) gp tp a b c x8 x9 (wz D) v1 v2 v3 v4 v5 v6 v7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h i j k).
Lemma clear stream R d s m c sv cl junk :
 DriverAstrInflateBackNativeFrameAU.frame F fb sv rep R d s m c cl 0 -> rw_cells psegsAUS m (fb+offset stream) [CB (width stream) junk] ->
 let D:=fb+offset stream in let n:=width stream in
 evtF psegsAUS R (fun ms => exists a b v a1 a2 a3 a4 a5 a6 a7 h i j k mx,
    ms=MS (return_regs D a b v a1 a2 a3 a4 a5 a6 a7 h i j k) FR (ret_pc ra) fc None mx (seg_rom psegsAUS) /\
    munch [(ac_s1 F-2224,ac_s1 F);(D,D+Z.of_nat n)] m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\
    rw_cells psegsAUS mx D [CB n (repeat (Z_to_bv 8 0) n)])
 (MS (return_regs D t0 t1 t2 (wz 0) (wz (Z.of_nat n)) a3 a4 a5 a6 a7 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f___asan_memset) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot data. cbv zeta. pose proof slot as (fp & state & _).
 pose proof state as (la & lbl & err & opened).
 assert (kit:mem_inv psegsAUS m /\ stk psegsAUS m (ac_lo F) (ac_sp F) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m).
 { clear -opened. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in *.
   destruct opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & memok & st & _ & runtime & _). exact (conj memok (conj st runtime)). }
 destruct kit as (mi & stk0 & rt). destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzMemsetLawAU.gzc_rt_memset_lawA m rt) as (got & base & layout & ro1 & ro2 & ro3).
 pose proof ctx as (sp32 & floor & depth & above & limit & _ & _ & lay & _).
 unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 pose proof (@ATOP_lo rc) as low. pose proof (@ATOP_hi rc) as high. unfold ATOP_MIN in low.
 pose proof (LK.arm_slot_numA fb block) as (fbimg & fbhi & shimg & shhi).
 pose proof (Block.ablk_lin _ _ block) as (fbi & fblo & fbe & fbt).
 pose proof (FrameAlignment.AU.arm_frame_aligned rep HP F fb R d s m c state) as aligned.
 destruct (shadows R d s m c sv cl stream slot) as (zero & writable).
 set (dest:=fb+offset stream) in *. set (n:=Z.of_nat (width stream)) in *.
 assert (placement:fb+512<=dest /\ dest+n<=fb+768 /\ 0<n<=112 /\ dest mod 8=0).
 { destruct stream;unfold dest,n,offset,width;Z.div_mod_to_equations;lia. }
 assert (fit:LK.slot_okA 512 256 64 32) by (vm_compute;intuition congruence).
 destruct (LK.arm_slot_rngA rep HP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA F fb R d s m c 512 256 64 32 fit fp state) as (bodyfp & shadowfp).
 assert (cover:AsanEmbed.shad (fb+512)=shadow_of fb+64 /\ AsanEmbed.shad (fb+768)-AsanEmbed.shad (fb+512)=32).
 { unfold AsanEmbed.shad,AsanEmbed.ASHOFF;rewrite shadow_of_div;rewrite !Z.shiftr_div_pow2 by lia;unfold SHB;Z.div_mod_to_equations;lia. }
 destruct cover as [base_sh len_sh].
 assert (guard:Shadow.unpoisoned m dest (dest+n)).
 { apply Native.am_unpoisoned_of_shz;[lia|lia|unfold amem_rng,HIGHMEM_LO,SHB in *;lia|].
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz;[lia|lia|exact zero]. }
 pose proof fp as (stackfp & _ & imagefp & _).
 assert (stack:stk psegsAUS m (ac_lo F) (ac_s1 F)) by (eapply (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) stk0 ltac:(lia)))).
 assert (spval:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
 assert (dval:bv_unsigned (wz dest)=dest) by (apply unsigned_lit;lia).
 assert (nval:bv_unsigned (wz n)=n) by (apply unsigned_lit;lia).
 assert (natn:Z.to_nat n=width stream) by (unfold n;apply Nat2Z.id).
 eapply evtF_mono.
 - eapply (MSet.amemset_spec R ra (wz (ac_s1 F)) gp tp t0 t1 t2 x8 x9 (wz dest) (wz 0) (wz n)
     a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (ac_lo F) junk (fb+512) (fb+768)).
   all: rewrite ?spval,?dval,?nval,?natn,?len_sh,?base_sh.
   all: first [exact mi|exact stack|exact got|exact base|exact layout|exact ro1|exact ro2|exact ro3|exact data|exact guard|exact writable|exact shadowfp|exact imagefp|
      solve [unfold Shadow.app_blk,Shadow.KLOW,Shadow.KHIGH,Shadow.KEND,Block.ablk,Block.KLS,Block.AIMG_HI in *;intuition lia]|
      solve [eapply rng_sub;[exact bodyfp|lia|lia]]|solve [eapply rng_sub;[exact stackfp|lia|lia]]|
      solve [unfold Shadow.KHIGH,Shadow.KEND in *;repeat split;Z.div_mod_to_equations;lia]|solve [left;lia]|lia].
 - intros ms (a & b & v & u1 & u2 & u3 & u4 & u5 & u6 & u7 & h & i & j & k & mx & regs & mu & wm & mi' & stack' & cleared).
   rewrite spval,dval,nval in mu. rewrite dval,nval,natn in cleared.
   exists a,b,v,u1,u2,u3,u4,u5,u6,u7,h,i,j,k,mx. exact (conj regs (conj mu (conj wm (conj mi' cleared)))).
Qed.
End Fill.
