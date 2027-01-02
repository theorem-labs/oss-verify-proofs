(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Bytes Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmSiteBridgeKitSA ArmLocalKitSA ASpPresSAU A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Back := DriverAstrInflateBackFrameAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Preserve.
Context {rc:runConstT}.
Variables (F : actxA) (fb : Z).
Hypotheses (ctx : actx_okA F) (block : Block.ablk fb (fb+1024)).

Lemma scratch R d s m c :
 MemInvAc LR HP AI (arm_ctxA F fb) R d s m c ->
 exists input window, 0<input<2^64 /\ 0<window<2^64 /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=input /\ input+8192<=ac_lo F /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=window /\ window+32768<=ac_lo F /\
 rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz input)] /\ rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [C8 (wz window)].
Proof.
 intros (la & lbl & err & _ & _ & _ & _ & scratch & heap & _).
 destruct scratch as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & i & o & dict & w & j1 & j2 & j3 & live & cin & _ & _ & cwin & _).
 pose proof ctx as (_ & floor & depth & cap & limit & _).
 assert (range : forall p a n, In (p,a,n) la -> 0<a+16<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=a+16 /\ a+n<=ac_lo F).
 { intros p a n member. assert (has : In (p,a,n) (ac_lb (arm_ctxA F fb) ++ la ++ lbl))
     by (apply in_or_app;right;apply in_or_app;left;exact member).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI (ac_L (arm_ctxA F fb)) R
     (psa_m s) (arm_ctxA F fb) la lbl m _ heap has) as (alloc & positive & _).
   cbn [ab3_addr ab3_size fst snd] in alloc,positive.
   pose proof (Block.ablk_lin _ _ alloc) as (start & low & end_ & high). unfold Block.AIMG_HI in start;lia. }
 assert (ii : In (p1,i,8208) la) by (rewrite live;apply in_or_app;right;cbn;tauto).
 assert (ww : In (p4,w,32784) la) by (rewrite live;apply in_or_app;right;cbn;tauto).
 destruct (range _ _ _ ii) as (il & ilo & ihi). destruct (range _ _ _ ww) as (wl & wlo & whi).
 exists (i+16),(w+16). refine (conj il (conj wl (conj ilo (conj _ (conj wlo (conj _ (conj cin cwin)))))));lia.
Qed.

Lemma vm_frame R R' d d' s s' m m' c c' sv cl tag :
 cells_size cl=192%nat -> Back.frame F fb R d s m c sv cl tag ->
 fpA F R' -> MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c' ->
 (exists lo mid,dframeA F fb lo mid sv m') ->
 presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m m' -> Back.frame F fb R' d' s' m' c' sv cl tag.
Proof.
 intros size slot fp' inv' (lo & mid & frame) pres.
 pose proof slot as (_ & inv & _ & _ & vals & _). pose proof inv as (la & lbl & err & opened).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c la lbl err ctx opened) as [_ apart].
 pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
 assert (clear:forall x,fb<=x<fb+1024 -> ~winVA (arm_ctxA F fb) x).
 { intros x h. change (~(V_A F<=x<V_A F+SAU_V_SIZE));lia. }
 eapply (BK.arm_slot_calleeA LR HP AI F fb R R' d d' s s' m m' c c' sv 544 68 cl cl (Back.shadow tag) lo mid (winVA (arm_ctxA F fb)));
   [exact slot|exact block|exact aligned|rewrite size;exact Back.slot_size|lia|rewrite size;cbn;lia|exact fp'|exact inv'|exact frame| |reflexivity|exact pres| | ].
 - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA;[exact pres|exact vals|].
   intros x bounds. right;right;left. exists (ds_fkblkA fb);split;[left;reflexivity|]. rewrite size in bounds.
   split;[change (fb<=x<fb+1024);lia|apply clear;lia].
 - intros x bounds _. apply clear. unfold SAU_DS_FKN in bounds;lia.
 - intros i bound. change (0<=i<24) in bound. exists (fb+8*(68+i));split;[lia|apply clear;lia].
Qed.

Lemma update_cells R d s m m' c sv cl cl' tag :
 ac_sp F=ac_s1 F+SAU_DS_FRAME -> length sv=13%nat -> cells_size cl=192%nat -> cells_size cl'=192%nat ->
 Back.frame F fb R d s m c sv cl tag -> munch [(fb+544,fb+736)] m m' -> wmono psegsAUS m m' ->
 mem_inv psegsAUS m' -> rw_cells psegsAUS m' (fb+544) cl' ->
 Back.frame F fb R d s m' c sv cl' tag /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
 intros top len size size' slot mu wm mi v. pose proof slot as (_ & state & _).
 pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c state) as aligned.
 eapply (LK.arm_slot_locA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
      F fb R d s m m' c sv 544 68 cl cl' (Back.shadow tag));
    [exact ctx|exact top|exact block|exact aligned|exact len|rewrite size;exact Back.slot_size|exact slot| |exact wm|exact mi|exact v|congruence].
 rewrite size. change (munch [(fb+544,fb+544+192)] m m'). replace (fb+544+192) with (fb+736) by lia;exact mu.
Qed.

Lemma parts m bytes :
 rw_cells psegsAUS m (fb+544) [CB 192 bytes] ->
 rw_cells psegsAUS m (fb+544) [CB 112 (firstn 112 bytes)] /\
 rw_cells psegsAUS m (fb+656) [CB 32 (firstn 32 (skipn 112 bytes))] /\
 rw_cells psegsAUS m (fb+688) [CB 48 (skipn 144 bytes)].
Proof.
 intros cells. pose proof (LK.rw_cells_CB_split3LK m (fb+544) 192 112 32 bytes ltac:(lia) cells) as pieces.
 replace (fb+656) with (fb+544+Z.of_nat 112) by lia. replace (fb+688) with (fb+544+Z.of_nat 112+Z.of_nat 32) by lia.
 exact pieces.
Qed.

Lemma join m stream gap callback :
 cells_size stream=112%nat -> rw_cells psegsAUS m (fb+544) stream ->
 rw_cells psegsAUS m (fb+656) [CB 32 gap] -> rw_cells psegsAUS m (fb+688) callback ->
 rw_cells psegsAUS m (fb+544) (stream++[CB 32 gap]++callback).
Proof.
 intros size st gz cb. apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ _ _));split;[exact st|].
 rewrite size. replace (fb+544+Z.of_nat 112) with (fb+656) by lia.
 apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _ _ _));split;[exact gz|].
 replace (fb+656+Z.of_nat (cells_size [CB 32 gap])) with (fb+688) by (cbn;lia);exact cb.
Qed.
End Preserve.
