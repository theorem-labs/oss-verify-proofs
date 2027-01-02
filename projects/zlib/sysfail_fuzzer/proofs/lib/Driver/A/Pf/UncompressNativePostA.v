(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem MState Cells Step FP ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame RTlsA StackA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmLocalKitSA LibRepA ArmFrameEntSA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require UncompressStagingA UncompressCallSiteA ZlibCallerRecoveryA ZlibCallerBytesA ZlibCallerPreserveA ZlibCallerRoomA UncompressLocalReturnA SA_A02_proof SA_A02_walk UncompressPreA UncompressBuffersA UncompressSlotA UncompressDriverLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcStmtSAE ZcStmtSAE UncompressImageA SysfailUncompressA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
Section Driver.
  Context {rc : runConstT}.
  #[local] Abbreviation shadows := (UncompressStagingA.shadows (Z_to_bv 8 0)).
  #[local] Abbreviation slot := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slotA LR HP AI).
  Definition live F fb R d s m sv : Prop :=
    DriverRuntimeKitA.kit m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 /\ exists c cl, cells_size cl=40%nat /\ slot F fb R d s m c sv 352 44 cl shadows.
  Definition input F fb R d s m sv (bs:list Z) : Prop :=
    live F fb R d s m sv /\ exists src, 0<src<2^64 /\ rw_cells segs m AddrAS.d_sc_in [C8 (wz src)] /\
      bytes_at segs m src (to_bytes bs) /\ Forall (fun b => 0<=b<256) bs /\ zlength bs<=8192.
  Definition output F fb R d s m sv (rcv:Z) (bs:list Z) (written:Z) : Prop :=
    live F fb R d s m sv /\ exists dst, 0<dst<2^64 /\ rw_cells segs m AddrAS.d_sc_out [C8 (wz dst)] /\
      bytes_at segs m dst (to_bytes bs) /\ Forall (fun b => 0<=b<256) bs /\ zlength bs<=16384 /\ (rcv=0 -> written=zlength bs).

  Variable reservations : list (Z*Z).
  Variables (F : actxA) (fb : Z) (R : footprint) (m : word->option byte).
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variables (two : bool) (cap src dst : Z) (inb : list Z).
  #[local] Abbreviation len := (zlength inb).
  #[local] Abbreviation ret := (if two then SA_A02_walk.SA2_RET_UNC2 else SA_A02_walk.SA2_J).
  #[local] Abbreviation lenptr := (if two then fb+384 else 0).
  #[local] Abbreviation native := (UncompressDriverLiftA.computation cap inb).
  #[local] Abbreviation entry := (MS (arm_regsSA F fb (wz (fb+352)) (wz ret) (wz (ac_gp F)) (wz RATP_A)
    t0 t1 t2 (wz dst) (wz (fb+352)) (wz src) (wz (if two then fb+384 else len))
    a4 a5 a6 a7 (wz (fb+384)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (wz (if two then AddrAS.f_uncompress2 else AddrAS.f_uncompress)) fc None m (seg_rom segs)).

  Lemma call d0 d s sv :
    SA_A02_proof.ctx02 reservations F fb sv -> input F fb R d s m sv inb ->
    SA_A02_proof.cells02 F fb R m src dst (wz cap) (wz len) (Z_to_bv 8 0) (Z_to_bv 8 0) ->
    SA_A02_proof.room02 d0 8 d -> frm0 fc -> 0<=cap<=16384 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (SA_A02_proof.mZC02 reservations cap inb d) s
      (fun r s' R' ms' => SA_A02_proof.unc_post02 AI output F fb d0 R m sv ret s7 s8 s9 s10 s11 src dst two len (fst r) (snd r) s' R' ms') entry.
  Proof.
    intros context ((kit & free & c & cl & size & open_slot) & source & srange & scell & input_bytes & byte_range & input_bound)
      cells room rounding cap_bound.
    pose proof context as (ctx & top & fake & saves & reservations_ok).
    pose proof open_slot as (fp & (la & lbl & err & opened) & _).
    pose proof cells as (mi & src_range & dst_range & src_ptr & dst_ptr & img_rng & fb_range & aligned & sb_range & sh_hi &
      cap0 & len0 & cap_rng & len_rng & ds0 & ss0 & ds_rng & ss_rng).
    pose proof (f_equal bv_unsigned (UncompressBuffersA.pointer_agrees _ _ _ _ scell src_ptr)) as eqsrc.
    rewrite !unsigned_lit in eqsrc by lia. subst source.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    - exact (UncompressCallSiteA.at_entry reservations F fb R m FR fc t0 t1 t2 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6
        two cap src dst inb d0 d s sv c la lbl err cl shadows context free opened open_slot eq_refl cells room rounding cap_bound input_bytes byte_range input_bound).
    - intros [[[[rcv out] written] used] final] s' R' ms' (ticked & Efinal & post).
      cbn [fst snd] in Efinal |- *. subst final. unfold UncompressCallSiteA.returned in post; cbn beta iota in post.
      destruct post as (grown & r0 & r1 & r2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & r3 & r4 & r5 & r6 & fr' & fc' & m' & junk & machine &
        round' & shape & ticks & heap' & stdout & aef & inv & runtime & errno & image_sh & stack & stack_sh & raw &
        out_bound & bounded & result & dl & sl & rc_bound & ok & written_bound & used_range).
      pose proof ctx as (sp32 & lower & depth & limit & upper & _). pose proof (@ATOP_range rc) as (low & high).
      unfold ATOP_MIN,ATOP_MAX,SA_DS_FRAME,ARM_STACK_A in *.
      rewrite unsigned_lit in stack,raw by lia.
      assert (new_heap : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa (arm_ctxA F fb) la lbl) m') by (rewrite <-app_assoc in heap';exact heap').
      pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
      destruct scratch as (_ & _ & _ & _ & l0 & p1 & p2 & p3 & p4 & a & b & g & h & j1 & j2 & j3 & layout & cin & cout & _).
      assert (out_member : In (p2,b,16400) (ac_lb (arm_ctxA F fb)++la++lbl)).
      { apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap out_member) as (dst_space & _).
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk b (b+16400)) in dst_space. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ dst_space) as (_ & b_lo & _ & b_hi).
      pose proof (f_equal bv_unsigned (UncompressBuffersA.pointer_agrees _ _ _ _ dst_ptr cout)) as eqdst.
      rewrite !unsigned_lit in eqdst by lia. subst dst.
      assert (sl_range : (fb+32<=lenptr /\ lenptr+8<=fb+864) \/ lenptr=0) by (destruct two;[left;lia|right;reflexivity]).
      assert (raw' : forall a0, 0<=a0<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) (LBa (arm_ctxA F fb) la lbl) (ac_s1 F) a0 ->
          ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.ZcStmtSAE.zcXA (b+16) cap (fb+352) lenptr a0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.kept m m' a0).
      { intros x range client outside. apply raw; [exact range|rewrite <-app_assoc;exact client|exact outside]. }
      set (log := ZHooksSFacts.zlog req_zc G0 native d) in *.
      set (D := ZHooksSFacts.zc_errno_fix log ticked) in *.
      pose proof (ZlibCallerRoomA.returned d0 d ticked log 8 32 ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.ZcStmtSAE.ZC_TICKS_A;lia) ltac:(unfold ARM_TICKS_MAX;lia) room shape ticks) as rm.
      pose proof rm as (_ & _ & _ & dinv').
      pose proof (ZlibCallerRecoveryA.restore F fb R R' d ticked log s s' m m' c la lbl err l0 p1 p2 p3 p4 a b g h cap (fb+352) lenptr out junk
        ctx top fake opened layout cap_bound ltac:(lia) sl_range raw' grown new_heap stdout aef inv runtime errno stack shape (di_wf _ dinv') out_bound result) as opened'.
      assert (inv' : MemInvAc LR HP AI (arm_ctxA F fb) R' D s' m' c) by (exists la,lbl,(wz (DslZlibS.zt_errno (d_t D)));exact opened').
      pose proof (ZlibCallerPreserveA.driver F fb R R' s s' m m' la lbl l0 p1 p2 p3 p4 a b g h cap (fb+352) lenptr
        fake ctx top heap new_heap layout cap_bound ltac:(lia) sl_range raw') as pres.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.regions F fb R s m m' la lbl l0 p1 p2 p3 p4 a b g h cap (fb+352) lenptr
        fake ctx top heap layout cap_bound ltac:(lia) sl_range raw') as (kept_stack & kept_fake & kept_shadow & kept_static & _).
      assert (fk : forall x, fb<=x<fb+1024 -> ~ (fb+352<=x<fb+360) -> ~ (fb+384<=x<fb+392) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.kept m m' x).
      { intros x range no_dl no_sl. apply (kept_fake SA_DS_FKC fb 1024 x); [left;reflexivity|exact range|lia|].
        destruct two;[intros [_ r];apply no_sl;lia|intros [no _];apply no;reflexivity]. }
      assert (sh : forall j, 0<=j<108 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.kept m m' (shadow_of fb+j)).
      { intros j jr. replace (shadow_of fb+j) with (shadow_of (fb+8*j)) by (rewrite !shadow_of_div;clear - aligned;Z.div_mod_to_equations;lia).
        apply (kept_shadow SA_DS_FKC fb 1024 (fb+8*j)); [left;reflexivity|lia]. }
      assert (sl' : rw_cells segs m' (fb+384) [C8 (wz (if two then used else len))]).
      { destruct two;[apply sl;lia|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.cells;[exact len0|]. intros x loc. change (fb+384<=x<fb+384+8) in loc.
        apply (kept_fake SA_DS_FKC fb 1024 x);[left;reflexivity|lia|lia|tauto]. }
      destruct (UncompressLocalReturnA.slot F fb R d s m c sv cl shadows R' D s' m' c (wz written) (wz (if two then used else len))
        ctx top fake saves size eq_refl open_slot grown inv' kept_stack fk sh dl sl') as (middle & slot').
      pose proof slot' as (fp' & _).
      assert (kit' : DriverRuntimeKitA.kit m').
      { eapply (DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSA F fb));[exact kit|exact pres|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened';tauto. }
      assert (psrc : rw_cells segs m' AddrAS.d_sc_in [C8 (wz src)]).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.cells;[exact src_ptr|]. intros x loc. change (AddrAS.d_sc_in<=x<AddrAS.d_sc_in+8) in loc.
        apply kept_static; [clear - loc;unfold A_DSLC_LO,A_DSLC_HI;lia|clear - loc;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_XA,PAEF_BLOCK;lia]. }
      assert (pdst : rw_cells segs m' AddrAS.d_sc_out [C8 (wz (b+16))]).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.cells;[exact dst_ptr|]. intros x loc. change (AddrAS.d_sc_out<=x<AddrAS.d_sc_out+8) in loc.
        apply kept_static; [clear - loc;unfold A_DSLC_LO,A_DSLC_HI;lia|clear - loc;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_hookStmt.hook_XA,PAEF_BLOCK;lia]. }
      assert (out_bytes : bytes_at segs m' (b+16) (to_bytes out)).
      { apply (proj1 (rw_cells_app segs m' (b+16) [_] [_])) in result as [r _].
        destruct r as [[_ sample] _]. cbn [cells_bytes cbytes] in sample;now rewrite app_nil_r in sample. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_rngA LR HP AI F fb R' D s' m' c 352 40 44 5 ltac:(vm_compute; intuition congruence) fp' inv') as (data_rng & sh_rng).
      assert (sd' : rw_cells segs m' (shadow_of fb+44) [C1 (Z_to_bv 8 0)]).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.cells;[exact ds0|]. intros x loc. change (shadow_of fb+44<=x<shadow_of fb+44+1) in loc.
        replace x with (shadow_of fb+(x-shadow_of fb)) by lia;apply sh;lia. }
      assert (ss' : rw_cells segs m' (shadow_of fb+48) [C1 (Z_to_bv 8 0)]).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ZlibCallerBytesA.cells;[exact ss0|]. intros x loc. change (shadow_of fb+48<=x<shadow_of fb+48+1) in loc.
        replace x with (shadow_of fb+(x-shadow_of fb)) by lia;apply sh;lia. }
      assert (next_cells : SA_A02_proof.cells02 F fb R' m' src (b+16) (wz written) (wz (if two then used else len)) (Z_to_bv 8 0) (Z_to_bv 8 0)).
      { pose proof fp' as (_ & _ & image & _). unfold SA_A02_proof.cells02.
        repeat first [assumption|split;[assumption|]|split;[solve [eapply rng_sub;[exact data_rng|lia|lia]]|]|
          split;[solve [eapply rng_sub;[exact sh_rng|lia|lia]]|]|solve [eapply rng_sub;[exact sh_rng|lia|lia]]]. }
      unfold SA_A02_proof.unc_post02,SA_A02_proof.live_post02. split;[exact grown|].
      exists (rcv mod 2^64),fc',m',(wz written),(wz (if two then used else len)). split.
      + unfold SA_A02_proof.ret02. exists (wz ret),r0,r1,r2,v1,v2,v3,v4,v5,v6,v7,r3,r4,r5,r6,fr'.
        unfold arm_regsSA. rewrite ret_pc_even in machine by (destruct two;vm_compute;intuition congruence).
        rewrite Z_to_bv_mod64. exact machine.
      + split;[exact round'|]. split;[apply Z.mod_pos_bound;lia|]. split.
        * split;[split;[exact kit'|split;[exact free|exists c,[C8 (wz written);CB 24 middle;C8 (wz (if two then used else len))];split;[reflexivity|exact slot']]]|].
          exists (b+16);repeat first [assumption|split;[assumption|]|split;[lia|]].
        * split;[exact next_cells|]. split;[exact pres|]. split;[exact rm|]. destruct two;cbn beta iota;
          repeat first [assumption|reflexivity|split;[assumption|]|split;[reflexivity|]|split;[lia|]].
          split;[unfold zlength in *;lia|reflexivity].
  Qed.
End Driver.
