(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step Cells Frame MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m LibBlkMapA GzStateBlkA GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzOpenSAU ArmStmtSAU GzRepsCAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipErrorResultAU
  GzipErrorCasesAU GzErrMsgRo2A GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorGrantedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipMessageBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzDpostMonoAU GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorNullKitSAU GzipMessageModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipMemErrorAU GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Binders Leaf Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Call.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation cpre resv := (@GzOpenSAU.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
  GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.

Lemma combine resv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG R R' m m1 st st1 st2 d d2 LB LBL FK
    p g err s lo B b g2 final :
  let d1 := DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)) in
  let blocks := LibBlkMapA.lremA b (DState.d_blocks d) LBL in
  let cleared := GzErrorNullKitSAU.gzerr_nullA g (gz_err g) in
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  GzipMemErrorAU.released sp tp fc L RNG LB LBL FK lo B p g m d b cleared st1 R m1 ->
  GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m1 d1 LB blocks FK p cleared err s lo B (g2,d2) st2 R' final ->
  (forall x e, In (x,e) (DState.d_blocks d2) -> In (x,e) (DState.d_blocks d1) \/ x = Z.to_N (DState.d_alloc_n d1)) ->
  GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG m d LB LBL FK p g err s lo B (g2,d2) st2 R' final.
Proof.
  intros d1 blocks cleared pre (first & bk1 & lk1 & _ & _ & keep1)
    (F' & fc' & fp & u0 & u1 & u2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & m2 & blocks2 &
      at_pc & second & bk2 & lk2 & rep & owned & keep2) rows.
  pose proof pre as [(_ & rel & _) (_ & _ & _ & _ & _ & _ & _ & t0 & _ & _ & (before & _) & _)].
  set (X := GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) in *.
  set (X1 := GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d1) blocks) p cleared) in *.
  assert (narrow : forall a, X1 a -> X a).
  { intros a [touch|[touch|(id & impossible & _)]]; [left; exact touch|right; left; exact touch|discriminate]. }
  unfold GzipErrorResultAU.result,GzOpenSAU.gz_error_postDA. exists F',fc'. split; [exact fp|].
  unfold GzOpenSAU.gz_error_postCA. exists u0,u1,u2,a0,a1,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,m2,blocks2.
  split; [exact at_pc|]. pose proof first as [(_ & _ & _ & _ & heap1 & rel1 & _ & _ & _ & _ & covered & _) (_ & ND1 & _)].
  assert (both : GzOpenSAU.cpostA (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
    GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
    GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth sp tp L RNG LB LBL FK
    (fun a => X a \/ X1 a) lo m st2 d2 m2 blocks2 fc' B R').
  { eapply GzDpostSeqAU.gz_call_post_transA; first [exact first|exact second|apply GzCallInstSAU.gzc_apres_transA|
      apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA]. }
  split.
  - eapply GzDpostMonoAU.gz_call_post_monoA; [apply GzCallInstSAU.gzc_apres_monoA|exact both|].
    intros x [was|after]; [exact was|exact (narrow x after)].
  - split.
    + eapply GzKeepTransAU.gz_bkeep_transA; [exact bk1|exact bk2|exact covered|auto|exact narrow].
    + split.
      * eapply GzKeepTransAU.gz_lkeep_transA with (AHEAPS:=AMalloc_iface.AHEAP AI) (d1:=d1) (LBL1:=blocks);
          first [exact lk1|exact lk2|exact rel|exact rel1|exact heap1|apply GzCallInstSAU.gzc_aheap_id_eqA|idtac].
        intros x e old last. destruct (rows x e (ZliftTblF.blk_lookup_In x _ e last)) as [mid|new].
        -- exact (ZliftTblF.blk_In_lookup x _ e ND1 mid).
        -- pose proof (GzipMessageBlocks.existing_before _ _ _ _ old before) as lt.
           assert (tick : DState.d_alloc_n d1 = DState.d_alloc_n d) by (destruct d; reflexivity).
           rewrite new,tick,Z2N.id in lt by lia. lia.
      * split; [exact rep|]. split; [exact owned|]. intros x e old valid.
        eapply keep2; [exact (keep1 _ _ old valid)|discriminate].
Qed.

Local Lemma diagnose_machine resv RNG m L st d LB LBL FK lo B p g err msg
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err -> err <> Z_MEM_ERROR ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  (forall R m' d' blocks h, mem_inv psegsAUS m' -> GzCallInstSAU.gzc_glob_shzA m' ->
     rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
     rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
     (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d') blocks) p h x -> AddrAUS.img_hi <= x) ->
     GzipErrorCasesAU.gzerr_msg_okA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
       (GzCallInstSAU.gzc_aclientA AI) (fun _ _ => True) R m' LB blocks FK sp tp d' p h text (Some msg)) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g err (Some msg) d) st
    (GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g err msg lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof.
  intros ptr pos code signed nonmem path rep owned outside message pin pre.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _ & globals & _ & _ & (_ & _ & img & sh) & _) _].
  pose proof (message RNG m d LBL g inv globals img sh outside) as initial.
  destruct (gz_msg g) as [|b contents] eqn:old.
  - eapply (GzipErrorGrantedAU.no_previous_message resv);
      first [exact (proj2 (proj2 pin))|exact (proj1 pin)|eassumption].
  - assert (freed : gz_msg_freed g = Some b).
    { assert (hr : GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) by exact rep.
      pose proof hr as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
        _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & valid & _) & _).
      unfold GzLeafStateAU.msg_okA in valid. rewrite old in valid. destruct valid as [prior _].
      unfold gz_msg_freed. rewrite old. rewrite (proj2 (Z.eqb_neq _ _) prior). reflexivity. }
    pose proof (proj1 (proj2 (proj2 initial))) as bound.
    eapply GzipMessageModelAU.replace_after_free with (b:=b); [exact freed|exact nonmem| |].
    + eapply GzipMemErrorAU.release_at_join with (actual:=err); eassumption.
    + intros d1 st1 R ms1 (m1 & j8 & u0 & u1 & u2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & ->
        & save & stack & cell & shadow & state & effects).
      injection state as same. subst d1.
      destruct (GzipErrorDeniedAU.next_call resv L RNG R m m1 st st1 d LB LBL FK ra sp tp fc lo B p g b
        pre pin rep owned effects) as [pre1 pin1].
      pose proof pre1 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv1 & _ & globals1 & _ & _ & (_ & _ & img1 & sh1) & _) _].
      pose proof effects as (_ & _ & _ & rep1 & owned1 & _).
      eapply ImplAKit.implMDA_mono.
      * eapply GzipMessageModelAU.new_id; [reflexivity|].
        eapply (GzipErrorDeniedAU.from_saved_frame resv) with
          (ra:=ra) (sp:=sp) (s0:=s0) (s1:=s1) (s2:=s2) (s3:=s3) (s4:=s4) (s5:=s5) (s6:=s6) (j8:=j8)
          (LB:=LB) (FK:=FK) (lo:=lo) (B:=B) (p:=p) (L:=L);
          first [exact (proj1 pin1)|exact (proj2 (proj2 pin1))|eassumption|exact path|reflexivity|discriminate|
            solve [unfold gz_s32; lia]|idtac].
        eapply message; [exact inv1|exact globals1|exact img1|exact sh1|].
        intros x [field|[field|(id & impossible & _)]]; [apply outside; now left|apply outside; right; now left|discriminate].
      * intros [g2 d2] st2 R' ms2 [post rows].
        eapply combine; [exact pre|exact effects|exact post|exact rows].
Qed.

Definition diagnostic_context (resv : list (Z * Z)) (err : Z) (msg : list Z)
    (t : @Site.ShadowSite.entry ABase.alayout ABase.ablock) : Prop.
Proof.
  let R := constr:(Site.ShadowSite.r t) in
  let full := type of diagnose_machine in
  let ty := Binders.at_arguments full (resv,Site.ShadowSite.range t,Leaf.mem R,Site.ShadowSite.arena t,
    Site.ShadowSite.process t,Site.ShadowSite.world t,Site.ShadowSite.blocks t,Site.ShadowSite.owned t,
    Site.ShadowSite.frames t,Site.ShadowSite.low t,Site.ShadowSite.budget t,
    Site.ShadowSite.ptr t,Site.ShadowSite.stream t,err,msg,R) in
  lazymatch ty with
  | _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?outside -> ?message -> ?pin -> _ -> _ =>
      exact (outside /\ message /\ pin)
  end.
Defined.

Definition diagnostic resv err msg :=
  GzipState.Spec.restrict (fun g => g)
    (GzipReport.Combined.image resv (fun _ code _ _ => code <> Z_MEM_ERROR) err (Some msg))
    (diagnostic_context resv err msg).

Theorem diagnostic_contract resv err msg :
  GzipReport.Spec.contract err (Some msg) (diagnostic resv err msg).
Proof.
  apply Ports.lift.
  intros t [[outside [message pin]] [nonmem [ptr [pos [code [signed [_ [path [rep [owned [_ pre]]]]]]]]]]].
  pose (rs := Site.ShadowSite.r t).
  exact (diagnose_machine resv (Site.ShadowSite.range t) (Leaf.mem rs) (Site.ShadowSite.arena t)
    (Site.ShadowSite.process t) (Site.ShadowSite.world t) (Site.ShadowSite.blocks t)
    (Site.ShadowSite.owned t) (Site.ShadowSite.frames t) (Site.ShadowSite.low t)
    (Site.ShadowSite.budget t) (Site.ShadowSite.ptr t) (Site.ShadowSite.stream t) err msg
    (Leaf.x1 rs) (Leaf.x2 rs) (Leaf.x3 rs) (Leaf.x4 rs) (Leaf.x5 rs) (Leaf.x6 rs) (Leaf.x7 rs)
    (Leaf.x8 rs) (Leaf.x9 rs) (Leaf.x10 rs) (Leaf.x11 rs) (Leaf.x12 rs) (Leaf.x13 rs) (Leaf.x14 rs)
    (Leaf.x15 rs) (Leaf.x16 rs) (Leaf.x17 rs) (Leaf.x18 rs) (Leaf.x19 rs) (Leaf.x20 rs) (Leaf.x21 rs)
    (Leaf.x22 rs) (Leaf.x23 rs) (Leaf.x24 rs) (Leaf.x25 rs) (Leaf.x26 rs) (Leaf.x27 rs) (Leaf.x28 rs)
    (Leaf.x29 rs) (Leaf.x30 rs) (Leaf.x31 rs)
    (Leaf.fr rs) (Leaf.fc rs) ptr pos code signed nonmem path rep owned outside message pin pre).
Qed.

Lemma diagnose : ltac:(let ty := type of diagnose_machine in exact ty).
Proof.
  intros until fc.
  intros ptr pos code signed nonmem path rep owned outside message pin pre.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _ & globals & _ & _ & (_ & _ & img & sh) & _) _].
  pose proof (message RNG m d LBL g inv globals img sh outside) as initial.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Ports.lower _ _ (diagnostic_contract resv err msg)
      (@Site.ShadowSite.here ABase.alayout ABase.ablock L RNG rs st d LB LBL FK p g lo B)
      (conj (conj outside (conj message pin)) (conj nonmem (conj ptr (conj pos (conj code
        (conj signed (conj initial (conj path (conj rep (conj owned (conj (proj1 pin) pre))))))))))))).
Qed.

Lemma corrupt resv RNG m L st d LB LBL FK lo B p g
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) :
  bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = -2 -> bv_unsigned text = AddrAUS.d_gzwrite____str__6 ->
  GzPathS.gz_path_ok g ->
  GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
  (forall x, GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x -> AddrAUS.img_hi <= x) ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  cpre resv depth GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
  ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g (-2) (Some GzWrite_m.MSG_CORRUPT) d) st
    (GzipErrorResultAU.result ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
      L RNG m d LB LBL FK p g (-2) GzWrite_m.MSG_CORRUPT lo B)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof.
  intros ptr pos code at_text path rep owned outside pin pre.
  eapply diagnose; first [eassumption|solve [unfold gz_s32; lia]|discriminate|idtac].
  intros R m' d' blocks h inv (table & _) img sh away.
  assert (row : In (AddrAUS.d_gzwrite____str__6,GzWrite_m.MSG_CORRUPT) RoLitSAU.gz_ro_lits).
  { unfold RoLitSAU.gz_ro_lits. repeat first [left; reflexivity|right]. }
  destruct (GzErrLitPfAU.gz_err_lit_branchA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA
    GzCallInstSAU.gzc_sys_fpA GlobShzA.glob_shz_tabA (fun _ _ => True) GzErrLitPfAU.gz_str_out_ro_trueA
    RoLitSAU.gz_ro_lits_shA R m' (GzCallInstSAU.gzc_aclientA AI) (GzCallAU.gz_blocksA LB blocks FK)
    sp tp AddrAUS.d_gzwrite____str__6 GzWrite_m.MSG_CORRUPT (LibBlkMapA.bmapA (DState.d_blocks d') blocks) p h
    row inv table img sh away) as (string & positive & length & slack & pad & kept & shadow & avoids & bound).
  destruct (GzErrMsgRo2A.gem_ro_lits_msgA m' _ _ table row) as [location window].
  assert (top : AddrAUS.d_gzwrite____str__6 <= ATOP).
  { pose proof (@ATOP_lo rc). assert (AddrAUS.d_gzwrite____str__6 <= SHB) by (apply Z.leb_le; reflexivity).
    unfold SHB in *; lia. }
  unfold GzipErrorCasesAU.gzerr_msg_okA. rewrite at_text.
  refine (conj string (conj positive (conj top (conj length _)))).
  exists slack. exact (conj pad (conj kept (conj shadow (conj location (conj window (conj avoids bound)))))).
Qed.

End Call.
