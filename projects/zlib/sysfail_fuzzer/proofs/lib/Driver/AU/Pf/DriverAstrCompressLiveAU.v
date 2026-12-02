(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmSiteBridgeKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LocalCursorA ArmLocalKitSA ArmFrameKitSA DriverDispatchA DriverRuntimeKitA A_minvA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressBuffersAU DriverAstrCompressFrameAU CoreCallsAU UncompressArmAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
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
Section Live.
Context {rc:runConstT}.
Definition live F fb R d s m sv cl : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 /\
  exists c, LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 cl [ok].
Definition input F fb R d s m sv cl (bs:list Z) : Prop :=
  live F fb R d s m sv cl /\ exists p, 0<p<2^64 /\ rw_cells segs m AddrAUS.d_sc_in [C8 (wz p)] /\
    bytes_at segs m p (to_bytes bs) /\ Forall (fun b => 0<=b<256) bs /\ zlength bs<=8192.
Definition output F fb R d s m sv written (bs:list Z) : Prop :=
  live F fb R d s m sv [C8 (wz written)] /\ exists p, 0<p<2^64 /\ rw_cells segs m AddrAUS.d_sc_out [C8 (wz p)] /\
    bytes_at segs m p (to_bytes bs) /\ Forall (fun b => 0<=b<256) bs /\ written=zlength bs /\ 0<=written<=16384.
Definition resume F fb d0 R m ticks pc a0 s6 s7 s8 s9 s10 s11
  (holds:footprint -> _ -> PStateA -> (word -> option byte) -> Prop) d' s' R' ms' : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
  exists fc m', Arm.ret02 F fb (wz (fb+320)) pc a0 s6 s7 s8 s9 s10 s11 fc m' ms' /\ frm0 fc /\
    holds R' d' s' m' /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m' /\ Arm.room02 d0 ticks d'.

Lemma vm_frame resv F fb R R' d d' s s' m m' c c' sv cl :
  Arm.ctx02 resv F fb sv -> cells_size cl=8%nat ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 cl [ok] ->
  fpA F R' -> MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c' ->
  (exists lo mid, dframeA F fb lo mid sv m') ->
  presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m m' ->
  LK.arm_slotA LR HP AI F fb R' d' s' m' c' sv 320 40 cl [ok].
Proof.
  intros (ctx & _ & fake & _) size slot fp' inv' (lo & mid & frame) pres.
  pose proof slot as (_ & inv & _ & _ & vals & _).
  pose proof inv as (la & lbl & err & opened).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c la lbl err ctx opened) as [_ apart].
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  assert (clear : forall x,fb<=x<fb+1024 -> ~winVA (arm_ctxA F fb) x).
  { intros x bounds. change (~(V_A F<=x<V_A F+SAU_V_SIZE));lia. }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSiteBridgeKitSA.arm_slot_calleeA LR HP AI F fb R R' d d' s s' m m' c c' sv 320 40 cl cl [ok] lo mid (winVA (arm_ctxA F fb)));
    [exact slot|exact fake|exact aligned|rewrite size;vm_compute;intuition congruence|lia|rewrite size;cbn;lia|exact fp'|exact inv'|exact frame| |reflexivity|exact pres| | ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA;[exact pres|exact vals|].
    intros x bounds. right;right;left. exists (ds_fkblkA fb);split;[left;reflexivity|]. rewrite size in bounds.
    split;[change (fb<=x<fb+1024);lia|apply clear;lia].
  - intros x bounds _. apply clear. unfold SAU_DS_FKN in bounds;lia.
  - intros i bound. change (0<=i<1) in bound. exists (fb+8*(40+i));split;[lia|apply clear;lia].
Qed.
Lemma input_geometry resv F fb R d s m c sv la lbl err p :
  Arm.ctx02 resv F fb sv -> Opened.MemInvAo LR HP AI (arm_ctxA F fb) R d s m c la lbl err ->
  0<p<2^64 -> rw_cells segs m AddrAUS.d_sc_in [C8 (wz p)] ->
  AddrAUS.img_hi<=p /\ p+8192<=ac_lo F /\ (p+8192<=V_A F \/ V_A F+SAU_V_SIZE<=p) /\ (p+8192<=fb \/ fb+1024<=p).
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
  pose proof (Opened.In_LBa_l (arm_ctxA F fb) la lbl _ member) as in_heap.
  assert (in_frame:In (ds_fkblkA fb) (ac_fk (arm_ctxA F fb))) by (left;reflexivity).
  pose proof (Opened.In_LBa_fk (arm_ctxA F fb) la lbl _ in_frame) as fake_block.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap in_heap fake_block ltac:(discriminate)) as fb_separation.
  change (a1+8208<=fb \/ fb+1024<=a1) in fb_separation.
  unfold Block.AIMG_HI in img. pose proof ctx as (_ & floor & _). lia.
Qed.

Lemma after_read resv F fb R d d' s m m' c' sv cl bs depth :
  Arm.ctx02 resv F fb sv -> cells_size cl=8%nat -> input F fb R d s m sv cl bs ->
  0<=depth<=32768 -> MemInvAc LR HP AI (arm_ctxA F fb) R d' s m' c' ->
  (exists lo mid, dframeA F fb lo mid sv m') -> presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m m' ->
  munch (Cursor.operand_writes F depth) m m' -> wmono segs m m' ->
  input F fb R d' s m' sv cl bs /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
  intros context size ((kit & free & c & slot) & p & p_ok & cp & contents & typed & bound) depth_ok inv' real pres writes mono.
  pose proof context as (ctx & top & fake & _). pose proof slot as (fp & inv & _).
  pose proof inv as (la & lbl & err & opened).
  pose proof (input_geometry resv F fb R d s m c sv la lbl err p context opened p_ok cp) as (pimg & pstack & pvm & pfb).
  pose proof (Block.ablk_lin _ _ fake) as (fbimg & fbpos & fbtop & fbhigh). change (fb+1024<=ATOP) in fbtop.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c la lbl err ctx opened) as (_ & fbvm).
  pose proof ctx as (_ & floor & stack & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vimg & _).
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in stack. pose proof (@ATOP_lo rc) as atop;unfold ATOP_MIN in atop.
  assert (apart : forall a n,a+n<=ac_lo F -> (a+n<=V_A F \/ V_A F+SAU_V_SIZE<=a) ->
    disjoint_from (Cursor.operand_writes F depth) a n).
  { intros a n low win. cbn [Cursor.operand_writes disjoint_from];intuition lia. }
  assert (static : forall a v, a+8<=AddrAUS.img_hi -> rw_cells segs m a [C8 v] -> rw_cells segs m' a [C8 v]).
  { intros a v im cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|]. apply apart;cbn [cells_size csize];lia. }
  pose proof (vm_frame resv F fb R R d d' s s m m' c c' sv cl context size slot fp inv' real pres) as slot'.
  assert (keep : presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pres|]. intros x h;right;exact h. }
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact keep|].
    destruct inv' as (l & lb & er & open'). unfold Opened.MemInvAo in open';tauto. }
  split;[|exact keep]. split;[split;[exact kit'|split;[exact free|exists c';exact slot']]|].
  exists p. split;[exact p_ok|]. split;[apply static;[lia|exact cp]|]. split;[|exact (conj typed bound)].
  eapply bytes_at_transport;[exact contents|exact writes|]. apply apart;unfold to_bytes;rewrite length_map;unfold zlength in bound;lia.
Qed.
Lemma store resv F fb R d s m m' sv cl bs cap :
  Arm.ctx02 resv F fb sv -> cells_size cl=8%nat -> input F fb R d s m sv cl bs ->
  munch [(fb+320,fb+328)] m m' -> wmono segs m m' -> mem_inv segs m' ->
  rw_cells segs m' (fb+320) [C8 (wz cap)] ->
  input F fb R d s m' sv [C8 (wz cap)] bs /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
  intros context size ((kit & free & c & slot) & p & ptr & cell & contents & bounded & count) writes mono mi dl.
  pose proof context as (ctx & top & fake & saves & _). pose proof slot as (fp & inv & _).
  pose proof inv as (la & lbl & err & opened).
  pose proof (input_geometry resv F fb R d s m c sv la lbl err p context opened ptr cell) as (_ & _ & _ & apart).
  pose proof (Block.ablk_lin _ _ fake) as (fimg & _). unfold Block.AIMG_HI in fimg.
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  destruct (LK.arm_slot_locA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
    ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
    F fb R d s m m' c sv 320 40 cl [C8 (wz cap)] [ok] ctx top fake aligned saves
    ltac:(rewrite size;vm_compute;intuition congruence) slot
    ltac:(rewrite size;change (munch [(fb+320,fb+320+8)] m m');replace (fb+320+8) with (fb+328) by lia;exact writes)
    mono mi dl ltac:(rewrite size;reflexivity)) as (slot' & kept).
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact kept|].
    destruct slot' as (_ & (l & lb & er & opened') & _). unfold Opened.MemInvAo in opened';tauto. }
  split;[|exact kept]. split;[split;[exact kit'|split;[exact free|exists c;exact slot']]|].
  exists p. split;[exact ptr|]. split.
  - eapply rw_cells_transport;[exact cell|exact writes|exact mono|]. cbn [disjoint_from cells_size csize];intuition lia.
  - split;[|exact (conj bounded count)]. eapply bytes_at_transport;[exact contents|exact writes|].
    unfold to_bytes;rewrite length_map. unfold zlength in count. cbn [disjoint_from];intuition lia.
Qed.
End Live.
