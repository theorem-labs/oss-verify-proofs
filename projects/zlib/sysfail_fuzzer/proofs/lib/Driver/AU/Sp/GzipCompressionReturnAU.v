(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step Frame MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU ArmStmtSAU GzOpenSAU GzWriteSAU GzRepsCAU GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf3AU GzipCompEntryAU GzipErrorResultAU GzipCompressErrorStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipStrerrorCallAU GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectLiftAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation frame := 272.
Inductive call_site := WriteError (direct : bool) | Corrupt.
Definition return_pc site :=
  match site with WriteError direct => GzipStrerrorCallAU.return_pc direct | Corrupt => GzCompPf3AU.GZC_1756 end.
Definition error_code site : Z := match site with WriteError _ => -1 | Corrupt => -2 end.
Definition saved_s5 site (incoming : word) :=
  match site with WriteError _ => wz (-1) | Corrupt => incoming end.

Section Return.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation cpre resv := (@GzOpenSAU.cpreA rc (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA
  GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
  GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
#[local] Abbreviation effects f := (f (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
#[local] Abbreviation post := (effects (@GzOpenSAU.cpostA rc)).
#[local] Abbreviation finished := (effects (@GzWriteSAU.gz_c_post_cAU rc) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
#[local] Abbreviation state := GzipCompressErrorStateAU.state.

Lemma resume_diagnostic resv site incoming D T L R0 R R' LB LBL FK lo B m0 m st st' d0 d d' g0 g g' p txt rest alloc
    (ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 s0 s1 s2 s3 s4 s6 s7 s8 s9 s10 s11 : word)
    F fc junk ms :
  let SP := bv_unsigned sp in let sk := wz (SP-frame) in let ret := wz (return_pc site) in
  let X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d0) LBL) p g0 in
  let Y := GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g in
  cpre resv D T L R m st d LB LBL FK ra sp tp fc lo B ->
  post D sp tp L R0 LB LBL FK X lo m0 st d m LBL fc B R ->
  (forall a, Y a -> X a) ->
  (forall a, X a -> exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
  DState.d_blocks d = DState.d_blocks d0 ->
  state m0 d0 LBL g0 m d LBL g p -> gz_size g = gz_size g0 ->
  g' = gz_error_m g (error_code site) (Some txt) alloc ->
  frame + GzStackDepthsSA.GZERROR_STACK_SA <= D ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng R (SP-frame) frame ->
  rw_cells psegsAUS m (SP-frame) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
  GzipErrorResultAU.result ret sk gp tp s0 s1 s2 s3 s4 (saved_s5 site incoming) s6 s7 s8 s9 s10 s11 F fc L R m d LB LBL FK p g (error_code site) txt lo B (g',d') st' R' ms ->
  evtF psegsAUS R' (finished D ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m0 R0 g0 d0 ((-1,g',rest),d') st' R') ms.
Proof.
  intros SP sk ret X Y pre first sub own blocks before size model room img frame_range saved
    (F' & fc' & fp & u0 & u1 & u2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 &
     m' & blocks' & -> & inner & bk & lk & rep & owned & lookup).
  pose proof pre as [(heap & paired & _ & _ & spB & sys0 & _ & _ & low & _)
    (thread & _ & _ & _ & high & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & bottom).
  fold SP in bottom,spB. unfold GzCallAU.GZA_PAGE in low.
  assert (inner_pos : 0 < GzStackDepthsSA.GZERROR_STACK_SA) by (vm_compute; reflexivity).
  assert (skv : bv_unsigned sk = SP-frame) by (unfold sk; apply unsigned_lit; pose proof (@ATOP_lo rc); unfold ATOP_MIN in *; lia).
  assert (moved : post D sp tp L R LB LBL FK Y lo m st' d' m' blocks' fc' B R' /\
      rw_cells psegsAUS m' (SP-frame) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)).
  { eapply (GzipErrorDeniedAU.caller_return resv D T frame GzStackDepthsSA.GZERROR_STACK_SA);
      [exact inner_pos|reflexivity|lia|reflexivity|exact room|exact pre|exact inner|intros a hit; apply own,sub; exact hit|exact saved|reflexivity]. }
  destruct moved as [outer restored].
  assert (total : post D sp tp L R0 LB LBL FK X lo m0 st' d' m' blocks' fc' B R').
  { eapply GzDpostMonoAU.gz_call_post_monoA with (X:=fun a => X a \/ Y a).
    - apply GzCallInstSAU.gzc_apres_monoA.
    - eapply GzDpostSeqAU.gz_call_post_transA; first [exact first|exact outer|apply GzCallInstSAU.gzc_apres_transA|
        apply GzCallInstSAU.gzc_apres_monoA|apply GzCallInstSAU.gzc_apres_listA].
    - intros a [old|new]; [exact old|exact (sub a new)]. }
  pose proof (proj1 (proj1 outer)) as range_keep.
  assert (img' : rng R' AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
  { eapply AFpZone.rng_fpk; [exact range_keep|exact img|]. apply AFpZone.zapart_img. unfold ABase.AIMG_HI. lia. }
  assert (frame' : rng R' (SP-frame) frame).
  { eapply AFpZone.rng_fpk; [exact range_keep|exact frame_range|]. apply AFpZone.zapart_atop. lia. }
  pose proof (proj1 (proj2 (proj1 inner))) as inv'. pose proof (proj1 (proj2 (proj2 (proj1 inner)))) as stack'. rewrite skv in stack'.
  assert (after : state m d LBL g m' d' blocks' g' p).
  { eapply (GzipCompressErrorStateAU.after_error GzStackDepthsSA.GZERROR_STACK_SA sk tp L R LB LBL FK lo m _ d m' st' d' blocks' fc' B R' p g g' (error_code site) txt alloc); first [exact heap|exact paired|exact thread|solve [destruct site; discriminate]|exact model|
      exact (proj1 before)|exact inner|exact lk|exact rep|exact owned|exact lookup]. }
  pose proof (GzipCompressErrorStateAU.compose _ _ _ _ _ _ _ _ _ _ _ _ _ before after size) as final_state.
  assert (retaddr : ret_pc ret = wz (return_pc site)).
  { apply ret_pc_even; destruct site as [[|]|]; first [split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity]. }
  rewrite retaddr.
  destruct site as [[|]|]; cbn [return_pc saved_s5 GzipStrerrorCallAU.return_pc];
    [eapply GzCompPf3AU.gzc_p1568AU|eapply GzCompPf3AU.gzc_p1732AU|eapply GzCompPf3AU.gzc_p1756AU]; try exact img'.
  all: eapply (GzCompPfAU.gzc_epiAU R' _ SP lo m' F' fc' junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
    [exact img'|exact frame'|exact inv'|exact stack'|lia|lia|exact restored|].
  all: intros _; apply evtF_done. all: unfold SP; rewrite GzipCompEntryAU.gzcm_wz_unsignedAU.
  all: unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU; cbv beta iota;
    exists u0,u1,u2,a1,a2,a3,a4,a5,a6,a7,u3,u4,u5,u6,F',fc',m',blocks';
    split; [reflexivity|]; split; [exact total|]; split; [|split; [unfold GzCallAU.gz_lkeepA in *; rewrite <-blocks; exact lk|exact final_state]].
  all: intros id val at_entry; rewrite <-blocks in at_entry; destruct (bk id val at_entry) as [live|gone];
    [left; exact live|right; intros k listed addr a inside; exact (sub a (gone k listed addr a inside))].
Qed.
Definition resume resv direct := resume_diagnostic resv (WriteError direct) (wz (-1)).

 
Lemma finish_diagnostic resv site incoming D T L R0 R LB LBL FK lo B m0 m st d0 d g0 g p txt rest
    (ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 s0 s1 s2 s3 s4 s6 s7 s8 s9 s10 s11 : word)
    F fc junk ms :
  let SP := bv_unsigned sp in let sk := wz (SP-frame) in let ret := wz (return_pc site) in
  let X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d0) LBL) p g0 in
  let Y := GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g in
  cpre resv D T L R m st d LB LBL FK ra sp tp fc lo B ->
  post D sp tp L R0 LB LBL FK X lo m0 st d m LBL fc B R ->
  (forall a, Y a -> X a) ->
  (forall a, X a -> exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
  DState.d_blocks d = DState.d_blocks d0 ->
  state m0 d0 LBL g0 m d LBL g p -> gz_size g = gz_size g0 ->
  frame + GzStackDepthsSA.GZERROR_STACK_SA <= D ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng R (SP-frame) frame ->
  rw_cells psegsAUS m (SP-frame) (GzCompPfAU.gzc_frame junk ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
  ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g (error_code site) (Some txt) d) st
    (GzipErrorResultAU.result ret sk gp tp s0 s1 s2 s3 s4 (saved_s5 site incoming) s6 s7 s8 s9 s10 s11 F fc L R m d LB LBL FK p g (error_code site) txt lo B) ms ->
  ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g (error_code site) (Some txt) d) st
    (fun r st' R' => finished D ra sp gp tp x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m0 R0 g0 d0
      ((-1,fst r,rest),snd r) st' R') ms.
Proof.
  intros SP sk ret X Y pre first sub own blocks before size room img stack saved native.
  pose proof (GzipDirectLiftAU.known_error (ModelA.amallocD resv) ModelA.afreeD _ _ _ _ _ _ _ _ native) as known.
  unfold ImplA.implMDA in known |- *. eapply SysStepF.implF_epost_evtF; [exact known|].
  intros [[g' d'] st'] R' final [result [alloc model]].
  eapply (resume_diagnostic resv site incoming D T); first [exact pre|exact first|exact sub|exact own|exact blocks|exact before|exact size|
    exact model|exact room|exact img|exact stack|exact saved|exact result].
Qed.
Definition finish resv direct := finish_diagnostic resv (WriteError direct) (wz (-1)).
End Return.
