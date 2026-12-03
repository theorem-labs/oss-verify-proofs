(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Mem PropExec MState Step ZBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyDataAU GzipLookCopyTransferAU GzipLookMagicAU GzLookWalkPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLookWalkPfAU.
Module Data:=GzipLookCopyDataAU.
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation frame:=112.
Definition saved (pad:list byte) (s11:word) s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra:=
  W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition effects p dst n q:= [(p+8,p+16);(dst,dst+n);(q-4096,q);(p,p+4);(p+144,p+148);(p+72,p+76)].
Definition result m p dst n top lo bytes old ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc last :=
  exists u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 mf,
  last=MS (mkR ra (wz top) gp tp u0 u1 u2 s0 s1 (wz 0) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
    fr (ret_pc ra) fc None mf (seg_rom image) /\
  rw_cells image mf p [C4 (wz n)] /\ rw_cells image mf (p+8) [C8 (wz dst)] /\
  rw_cells image mf (p+72) [C4 (wz 1)] /\ rw_cells image mf (p+144) [C4 (wz 0)] /\
  rw_cells image mf dst [CB (length bytes) bytes] /\
  rw_cells image mf (dst+n) [CB (length old-length bytes) (skipn (length bytes) old)] /\
  munch (effects p dst n (top-frame)) m mf /\ wmono image m mf /\ mem_inv image mf /\ stk image mf lo top.

Theorem call_frame {rc:runConstT} R m p n src dst oldptr bytes old top lo hv hw pad ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    c2 c3 c4 c5 c7 (c8 c9:word) c10 link t0 t1 t2 b6 b7 t3 t4 t5 t6 fr fc ms current11 :
  let q:=top-frame in let spill:=saved pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  (frame=96 -> current11=s11) -> Data.buffers m R p n src dst oldptr bytes old ->
  AddrAUS.img_hi<=p -> p+248<=ATOP -> ATOP<=lo -> lo<=q-4096 -> top<=2^47 ->
  RtCellsA.rt_cellsA m -> stk_shz0 image m q 4096 -> rng R (q-4096) 4096 ->
  W.glk_st_preAU p m R top lo spill ->
  rw_cells image m (p+144) [C4 (wz n)] -> rw_cells image m p [C4 (wz hv)] -> rw_cells image m (p+72) [C4 (wz hw)] ->
  GzipLookMagicAU.destination false p n c2 c3 c4 c5 c7 c8 (wz (shadow_of p+18)) c10 current11 link gp tp t0 t1 t2 b6 b7 t3 t4 t5 t6 fr fc m top ms ->
  evtF image R (result m p dst n top lo bytes old ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc) ms.
Proof.
  intros q spill kept11 data address ceiling page room high rt sz stackfp ready count have mode (b0 & b1 & v34 & b5 & ->).
  pose proof data as [positive len src_range dst_range capacity buffers_separate src_away dst_away src_word dst_word prev _ old_bytes _ _ _ (_ & (dst_band & _) & _)].
  pose proof ready as [block [(stack0 & free0 & valid0 & geo & area) [apart handlefp]]].
  pose proof (proj2 (proj2 block)) as handle_band.
  assert (image_low:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  assert (app:HIGHMEM_LO<=lo) by (pose proof ATOP_lo;unfold HIGHMEM_LO;lia).
  eapply evtF_cut;[eapply W.gz_look_copy_call_walkAU with (a3:=v34)(a4:=v34);[exact ready|exact dst_word|exact prev|exact src_word]|].
  intros child (tmp & m1 & -> & cursor & store & post1). destruct post1 as (frame1 & valid1 & stack1 & mono1).
  eapply evtF_cut.
  - eapply (GzipLookCopyTransferAU.native R m m1 lo q p n src dst oldptr bytes old);first [eassumption|exact (proj1 area)|unfold q;lia].
  - intros after (u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & m2 & -> & moves & mono2 & valid2 & copied & clean2 & stack2).
    rewrite len in moves.
    assert (all12:munch [(p+8,p+16);(dst,dst+n);(q-4096,q)] m m2).
    { eapply munch_trans;eapply munch_weaken;[|exact store| |exact moves];intros x out;clear -out;cbn [outside] in *;tauto. }
    pose proof (wmono_trans image _ _ _ mono1 mono2) as both.
    assert (unchanged:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
       (a+Z.of_nat (cells_size cs)<=p+8 \/ p+16<=a) -> rw_cells image m a cs -> rw_cells image m2 a cs).
    { intros a cs start end_ elsewhere cells. eapply rw_cells_transport;[exact cells|exact all12|exact both|].
      clear -q start end_ elsewhere dst_away room page ceiling capacity;cbn [disjoint_from];intuition lia. }
    assert (frame2:rw_cells image m2 (top + -frame) spill).
    { eapply rw_cells_transport;[exact frame1|exact moves|exact mono2|].
      unfold q in *;cbn [disjoint_from];intuition lia. }
    assert (block2:gz_blkA m2 p).
    { eapply gz_blkA_munch;[lia| |exact block|exact all12].
      intros x band;clear -handle_band dst_band app room band;unfold amem_rng in handle_band,dst_band;cbn [outside];intuition lia. }
    assert (ready2:W.glk_st_preAU p m2 R top lo spill) by
      (exact (conj block2 (conj (conj frame2 (conj stack2 (conj valid2 (conj geo area)))) (conj apart handlefp)))).
    replace (ret_pc (wz (AddrAUS.f_gz_look+1204))) with (wz (AddrAUS.f_gz_look+1204)) by (apply bv_eq;vm_compute;reflexivity).
    eapply evtF_cut.
    + eapply W.gz_look_copy_ret_walkAU with (ain:=n)(hv:=hv)(hw:=hw)(s9:=wz (shadow_of p+18));[exact ready2| | | |lia].
      all:eapply unchanged;[lia|cbn;lia|cbn;lia|eassumption].
    + intros exited (mf & -> & have' & count' & mode' & stores & frame3 & valid3 & stack3 & mono3).
      assert (mid:W.glk_midAU mf R top lo spill) by exact (conj frame3 (conj stack3 (conj valid3 (conj geo area)))).
      eapply evtF_mono;[eapply W.gz_look_exit_walkAU;exact mid|].
      intros last (-> & restored);try rewrite (kept11 eq_refl);do 15 eexists;split;[reflexivity|]. split;[exact have'|]. split.
      * assert (remaining:munch [(dst,dst+n);(q-4096,q);(p,p+4);(p+144,p+148);(p+72,p+76)] m1 mf).
        { eapply munch_trans;eapply munch_weaken;[|exact moves| |exact stores];intros x out;clear -out;cbn [outside] in *;tauto. }
        eapply rw_cells_transport;[exact cursor|exact remaining|exact (wmono_trans image _ _ _ mono2 mono3)|].
        clear -dst_away capacity ceiling page room;cbn [disjoint_from cells_size csize];intuition lia.
      * split;[exact mode'|]. split;[exact count'|]. split.
        -- eapply rw_cells_transport;[exact copied|exact stores|exact mono3|].
           cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,len;intuition lia.
        -- assert (all:munch (effects p dst n q) m mf).
           { eapply munch_trans;eapply munch_weaken;[|exact all12| |exact stores];intros x out;clear -out;cbn [effects outside] in *;tauto. }
           pose proof (wmono_trans image _ _ _ both mono3) as mono.
           destruct (Data.parts m dst old (length bytes) ltac:(lia) old_bytes) as [_ suffix]. rewrite len in suffix.
           split;[|exact (conj all (conj mono (conj valid3 restored)))]. eapply rw_cells_transport;[exact suffix|exact all|exact mono|].
           cbn [effects disjoint_from cells_size csize];rewrite Nat.add_0_r,Nat2Z.inj_sub by lia;intuition lia.
Qed.
