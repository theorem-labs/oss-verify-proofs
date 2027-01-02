(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU DriverAstrUncompressStagingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LocalCursorA ArmLocalKitSA ArmFrameKitSA DriverDispatchA DriverRuntimeKitA A_minvA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressNativePostAU DriverAstrUncompressCalleeAU DriverAstrUncompressBuffersAU DriverAstrUncompressStagingAU CoreCallsAU UncompressArmAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module D := DriverAstrUncompressNativePostAU.
Module Callee := DriverAstrUncompressCalleeAU.
Module Staging := DriverAstrUncompressStagingAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation ok := (Z_to_bv 8 0).
Section Return.
Context {rc:runConstT}.
Lemma input_geometry resv F fb R d s m c sv la lbl err p :
  Arm.ctx02 resv F fb sv -> Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  0<p<2^64 -> rw_cells segs m AddrAUS.d_sc_in [C8 (wz p)] ->
  AddrAUS.img_hi<=p /\ p+8192<=ac_lo F /\ (p+8192<=V_A F \/ V_A F+SAU_V_SIZE<=p).
Proof.
  intros (ctx & _ & fake & _) opened range cell.
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (_ & _ & _ & _ & tail & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & layout & cin & _).
  assert (member: In (p1,a1,8208) (ac_lb (arm_ctxA F fb)++la++lbl)).
  { apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto. }
  pose proof (Opened.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (block & _).
  change (Block.ablk a1 (a1+8208)) in block. pose proof (Block.ablk_lin _ _ block) as (img & pos & upper & high).
  pose proof (Opened.V_apart_blk AI (arm_ctxA F fb) 0 R s la lbl m heap (actx_site_pushA F fb ctx fake) _ member) as apart.
  change (a1+8208<=V_A F \/ V_A F+SAU_V_SIZE<=a1) in apart.
  pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ cell cin)) as eq. rewrite !unsigned_lit in eq by lia.
  unfold Block.AIMG_HI in img. pose proof ctx as (_ & floor & _). lia.
Qed.

Lemma after_read resv F fb R d d' s m m' c' sv src dst wd ws bs depth :
  Arm.ctx02 resv F fb sv -> D.input F fb R d s m sv bs -> Arm.cells02 F fb R m src dst wd ws ok ok ->
  0<=depth<=32768 -> MemInvAc LR HP AI (arm_ctxA F fb) R d' s m' c' ->
  (exists lo mid, dframeA F fb lo mid sv m') -> presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m m' ->
  munch (Cursor.operand_writes F depth) m m' -> wmono segs m m' ->
  D.input F fb R d' s m' sv bs /\ Arm.cells02 F fb R m' src dst wd ws ok ok /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
  intros context ((kit & free & c & cl & size & slot) & p & p_ok & cp & contents & typed & bound)
    (_ & sr & dr & cin & cout & _ & _ & _ & _ & _ & word1 & word2 & _) depth_ok inv' real pres writes mono.
  pose proof context as (ctx & top & fake & _). pose proof slot as (fp & inv & _).
  pose proof inv as (la & lbl & err & opened).
  pose proof (input_geometry resv F fb R d s m c sv la lbl err p context opened p_ok cp) as (pimg & pstack & pvm).
  pose proof (Block.ablk_lin _ _ fake) as (fbimg & fbpos & fbtop & fbhigh). change (fb+1024<=ATOP) in fbtop.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c la lbl err ctx opened) as (_ & fbvm).
  pose proof ctx as (_ & floor & stack & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vimg & _).
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in stack. pose proof (@ATOP_lo rc) as atop;unfold ATOP_MIN in atop.
  assert (apart : forall a n,a+n<=ac_lo F -> (a+n<=V_A F \/ V_A F+SAU_V_SIZE<=a) ->
    disjoint_from (Cursor.operand_writes F depth) a n).
  { intros a n low win. cbn [Cursor.operand_writes disjoint_from];intuition lia. }
  assert (static : forall a v, a+8<=AddrAUS.img_hi -> rw_cells segs m a [C8 v] -> rw_cells segs m' a [C8 v]).
  { intros a v im cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|]. apply apart;cbn [cells_size csize];lia. }
  assert (local : forall a v,fb<=a -> a+8<=fb+1024 -> rw_cells segs m a [C8 v] -> rw_cells segs m' a [C8 v]).
  { intros a v flo fhi cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|]. apply apart;cbn [cells_size csize];lia. }
  pose proof (Callee.vm_frame resv F fb R R d d' s s m m' c c' sv cl ok context size slot fp inv' real pres) as slot'.
  assert (keep : presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pres|]. intros x h;right;exact h. }
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact keep|].
    destruct inv' as (l & lb & er & open'). unfold Opened.MemInvAo in open';tauto. }
  split.
  - split;[split;[exact kit'|split;[exact free|exists c',cl;exact (conj size slot')]]|]. exists p.
    split;[exact p_ok|]. split;[apply static;[lia|exact cp]|]. split;[|exact (conj typed bound)].
    eapply bytes_at_transport;[exact contents|exact writes|]. unfold to_bytes;rewrite length_map. change (Z.of_nat (length bs)<=8192) in bound. apply apart;lia.
  - split;[|exact keep].
    eapply (Callee.cells resv F fb R d' s m' c' sv cl ok src dst wd ws context slot' sr dr);
      first [apply static;[lia|exact cin]|apply static;[lia|exact cout]|apply local;[lia|lia|exact word1]|apply local;[lia|lia|exact word2]].
Qed.
Lemma store resv F fb R d s m m' sv src dst wd ws bs first last :
  Arm.ctx02 resv F fb sv -> D.input F fb R d s m sv bs -> Arm.cells02 F fb R m src dst wd ws ok ok ->
  munch [(fb+352,fb+360);(fb+384,fb+392)] m m' -> wmono segs m m' -> mem_inv segs m' ->
  rw_cells segs m' (fb+352) [C8 first] -> rw_cells segs m' (fb+384) [C8 last] ->
  D.input F fb R d s m' sv bs /\ Arm.cells02 F fb R m' src dst first last ok ok /\
  presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
  intros context ((kit & free & c & cl & size & slot) & p & p_ok & cp & contents & typed & bound)
    (_ & sr & dr & cin & cout & _) writes mono mi one two.
  pose proof context as (ctx & top & fake & saves & _). pose proof slot as (fp & inv & _ & _ & vals & _).
  pose proof inv as (la & lbl & err & opened).
  pose proof (f_equal bv_unsigned (DriverAstrUncompressBuffersAU.pointer_agrees _ _ _ _ cp cin)) as eq. rewrite !unsigned_lit in eq by lia. subst p.
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  pose proof (LK.rw_cells_to_CBLK m _ _ vals) as whole;rewrite size in whole.
  destruct (LK.rw_cells_CB_split3LK m (fb+352) 40 8 24 (cells_bytes cl) ltac:(lia) whole) as (_ & gap & _).
  set (middle := firstn 24 (skipn 8 (cells_bytes cl))) in *.
  assert (gap' : rw_cells segs m' (fb+352+8) [CB 24 middle]).
  { eapply rw_cells_transport;[exact gap|exact writes|exact mono|]. cbn [cells_size csize disjoint_from];intuition lia. }
  set (next := [C8 first;CB 24 middle;C8 last]).
  assert (both : rw_cells segs m' (fb+352) next).
  { apply (proj2 (rw_cells_app _ _ _ [C8 first] [CB 24 middle;C8 last]));split;[exact one|].
    apply (proj2 (rw_cells_app _ _ _ [CB 24 middle] [C8 last]));split;[exact gap'|].
    replace (fb+352+Z.of_nat (cells_size [C8 first])+Z.of_nat (cells_size [CB 24 middle])) with (fb+384) by (cbn;lia). exact two. }
  destruct (LK.arm_slot_locA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
    ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
    ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
    F fb R d s m m' c sv 352 44 cl next (Staging.shadows ok) ctx top fake aligned saves
    ltac:(rewrite size;vm_compute;intuition congruence) slot
    ltac:(eapply (munch_weaken [(fb+352,fb+360);(fb+384,fb+392)]);[rewrite size;unfold sub_fp;cbn [outside];intuition lia|exact writes])
    mono mi both ltac:(rewrite size;reflexivity)) as (slot' & kept).
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact kept|].
    destruct slot' as (_ & (l & lb & er & open') & _). unfold Opened.MemInvAo in open';tauto. }
  change (Z.of_nat (length bs)<=8192) in bound.
  destruct (DriverAstrUncompressBuffersAU.from_frame F fb R d s m c la lbl err src dst (zlength bs) 0 opened fake sr dr cin cout
    ltac:(unfold zlength in *;lia) ltac:(lia)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _ & _ & _ & fbimg & _).
  assert (static : forall a v,a+8<=AddrAUS.img_hi -> rw_cells segs m a [C8 v] -> rw_cells segs m' a [C8 v]).
  { intros a v im cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|]. cbn [cells_size csize disjoint_from];intuition lia. }
  pose proof (static AddrAUS.d_sc_in _ ltac:(lia) cin) as cin'. pose proof (static AddrAUS.d_sc_out _ ltac:(lia) cout) as cout'.
  split.
  - split;[split;[exact kit'|split;[exact free|exists c,next;split;[reflexivity|exact slot']]]|].
    exists src. split;[exact sr|]. split;[exact cin'|]. split;[|exact (conj typed bound)].
    eapply bytes_at_transport;[exact contents|exact writes|]. unfold to_bytes. rewrite length_map. unfold zlength in apart.
    cbn [disjoint_from];intuition lia.
  - split;[eapply (Callee.cells resv F fb R d s m' c sv next ok);eassumption|exact kept].
Qed.
End Return.
