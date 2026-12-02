(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Cells Frame Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_zallocA LibRepA ArmFrameKitSA AFpZoneSAU KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA StringOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfNoteAU SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.
Local Notation frame FB lo mid sv := (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv).

Definition data result (d:DS) c m ptr :=
  match result with
  | None => ptr = 0
  | Some raw => 0 < ptr < 2^47 /\ ptr = mv_arena c+16 /\
      (exists id tail, d_arena d = (id,16+zlength raw)::tail) /\
      rw_cells psegsAUS m ptr [CB (length raw) (to_bytes raw)] /\
      Forall (fun b => 0 <= b < 256) raw /\ In 0 raw /\ 1 <= zlength raw <= 256
  end.

Definition apart {rc:runConstT} (result:option (list Z)) F ptr :=
  match result with
  | None => True
  | Some bytes => AddrAUS.img_hi <= ptr /\ ptr+zlength bytes <= ATOP /\
       disjoint_from [(V_A F+16,V_A F+24);(ac_s1 F-48,ac_s1 F)] ptr (zlength bytes)
  end.

Section String.
  Context {rc:runConstT}.
  Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem)
    (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
  Variables (pv s7 raw n s10:word).
  Local Notation rs link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
    (arm_regsSAU F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      pv s7 raw n s10 (wz (V_A F)) t3 t4 t5 t6).

  Definition post (v:option (list Z)*DS) sx Rx ms :=
    let '(val,dx):=v in Zone.fpk (ac_L F) R Rx /\
    exists ptr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx cx,
      ms=MS (rs (wz P.string_return) t0 t1 t2 (wz ptr) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
        fr (wz P.string_return) fc None mx (seg_rom psegsAUS) /\ frm0 fc /\
      state F FB Rx dx sx mx cx lo mid sv /\ dinv dx /\ mfSA 0 d dx /\
      d_h dx=d_h d /\ mv_h cx=mv_h c /\ data val dx cx mx ptr /\ apart val F ptr /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ (invariant m -> invariant mx).

  Theorem run t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Region.ablk FB (FB+1024) -> length sv=13%nat ->
    state F FB R d s m c lo mid sv -> dinv d -> 0<zlength (d_prog d) ->
    Heap.aresv_ok (ac_L F) resv -> frm0 fc ->
    ImplA.implMDA R (CurrentStringSiteA.cstrSA resv 255%N d) s post
      (MS (rs (wz P.string_return) t0 t1 t2 (wz (V_A F)) (wz 255) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
        fr (wz AddrAUS.f_dsl_cstr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ok top bk len (fp & mc & df & dk) inv live reserved frm.
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok bk)) as site.
    destruct (proj1 (I.MemInvAc_iff lr hp AI _ _ _ _ _ _) mc) as (la & lb & er & mo).
    pose proof (SA_A28_proof.cells_size_map_C8_28A sv) as saved. rewrite len in saved.
    unfold arm_regsSAU. eapply ImplAKit.implMDA_mono.
    { eapply (StringOperationA.call resv (arm_ctxA F FB) R 255%N d s m c la lb er (ac_s1 F)
        (frame FB lo mid sv)).
      all: try first [exact site|exact fp|exact mo|exact inv|exact live|exact reserved|exact df|exact frm].
      all: first [split; apply N.leb_le; reflexivity
                 |pose proof (vw_cur _ (di_wf _ inv)); lia
                 |cbn [cells_size csize]; rewrite !Nat2Z.inj_add,saved;
                   change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in top; lia
                 |change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in top;
                   unfold CurrentStringSiteA.CSTR_STACK_SA,ARM_STACK_A; change A_zallocA.ZALLOC_STACK_A with 4160; lia
                 |change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SAU_DS_FRAME in top; lia
                 |pose proof (proj1 ok); unfold SAU_DS_FRAME in top; Z.div_mod_to_equations; lia
                 |vm_compute; reflexivity]. }
    intros [val dx] sx Rx ms (zone & ret).
    unfold CurrentStringSiteA.cstrSA_post in ret. cbv beta iota zeta in ret.
    destruct ret as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 &
      fx & fcx & mx & cx & la' & -> & frmx & mox & dfx & pr & dix & mf & hands & _ & _ & vhandles & keep & result).
    assert (fp':fpA F Rx) by exact (AFpZoneSAU.fpA_fpk_minvc AI lr hp (arm_ctxA F FB) R Rx R d s m c site mc zone fp).
    assert (mc':MemInvAc lr hp AI (arm_ctxA F FB) Rx dx sx mx cx) by (apply I.MemInvAc_iff; exists la',lb,er; exact mox).
    assert (dk':dfkA FB mx) by exact (SAU_A54_cl.dfk_client54 lr hp AI F FB R d s m mx c ok bk mc dk pr).
    assert (pvkeep : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx)
      by (eapply ArmFrameKitSA.presFA_weakenSA; [|exact pr]; intros x w; now right).
    assert (buffer : invariant m -> invariant mx).
    { intros (bs & cell & valid). exists bs. split; [|exact valid].
      eapply RtCellsHeapA.rw_cells_keep; [exact cell|]. intros x range.
      change (AddrAUS.d_sc_astr<=x<AddrAUS.d_sc_astr+40001) in range.
      assert (within : A_DSLC_LO <= x < A_DSLC_HI) by (unfold A_DSLC_LO,A_DSLC_HI; lia).
      destruct (keep x ltac:(lia) (or_intror (or_introl within))) as [bytes writable].
      split; [unfold mrd; now rewrite bytes|exact writable]. }
    assert (rd : exists ptr, b0=wz ptr /\ data val dx cx mx ptr /\ apart val F ptr).
    { destruct val as [bytes|]; [|exists 0; exact (conj (proj1 result) (conj eq_refl Logic.I))].
      destruct result as (pid & a & alloc & arg & ledger & cell & chars & nul & size).
      exists (a+16). split; [exact arg|].
      pose proof mox as (_ & _ & _ & chain & _ & heap & _).
      rewrite ledger,alloc in chain. pose proof (proj1 (proj2 (proj2 chain))) as head.
      assert (hit:In (Region.HB pid a (16+zlength bytes)) (I.LBa (arm_ctxA F FB) la' lb)).
      { rewrite alloc. apply in_or_app;left;apply in_map_iff. exists (pid,a,16+zlength bytes).
        split;[reflexivity|apply in_or_app;right;now left]. }
      destruct (Heap.AI_block AI _ _ _ _ mx pid a (16+zlength bytes) heap hit) as (_ & (ab & _ & atop & _) & _).
      pose proof (Region.ablk_lin _ _ ab) as limits.
      split.
      { split;[clear -size limits;lia|]. split; [now rewrite head|]. split; [eauto|].
        exact (conj cell (conj chars (conj nul size))). }
      pose proof site as (_ & stack_lo & room & _ & _ & _ & _ & _ & _ & _ & (cl & fake & cap) & _).
      pose proof (I.blkA_disjoint AI _ _ _ _ _ _ _ _ _ heap hit (I.In_LBa_fk _ _ _ _ fake) ltac:(discriminate)) as disj.
      cbn [Region.ab_addr Region.ab_size] in disj.
      change (ac_fr (arm_ctxA F FB)) with (ac_fr F) in disj.
      change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in stack_lo,room.
      change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in room.
      split.
      { unfold Region.ablk,Region.AIMG_HI,Region.KLS in ab. clear -ab. lia. }
      split; [clear -atop;lia|]. cbn [disjoint_from]. unfold V_A,SAU_V_OFF,SAU_V_SIZE in *.
      unfold ARM_STACK_A,SAU_DS_FRAME in *. repeat split; try exact Logic.I; lia. }
    destruct rd as (ptr & -> & facts & apartness). split; [exact zone|].
    exists ptr,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,fx,fcx,mx,cx.
    split; [rewrite (MState.ret_pc_even P.string_return) by (vm_compute; intuition congruence); reflexivity|].
    split; [exact frmx|]. split; [exact (conj fp' (conj mc' (conj dfx dk')))|].
    exact (conj dix (conj mf (conj hands (conj vhandles (conj facts (conj apartness (conj pvkeep buffer))))))).
  Qed.
End String.
