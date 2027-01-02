(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ZtRepLawsA ZtRepA LibRepFullA GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireHeadA StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation blk := (AsanCtrl.aptr * Z * Z)%type.

#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation fixed := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed.
Section Origin.
Context {rc : runConstT}.
Variables (F : actxA) (R : ExecF.footprint) (s : PStateA) (m m' : mem) (p : AsanCtrl.aptr) (A n : Z) (LA LBL : list blk).
#[local] Abbreviation q := (A + 16).
#[local] Abbreviation head := ((p,A,16+n) :: LA).
Definition writes := [(q,q+n); (ac_lo F,ac_sp F)].
Lemma keep HA d ps : 0<n -> actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F head LBL) m ->
  arena_blocks_ofA d LA -> fixed HA m d ps LA LBL -> munch writes m m' -> wmono psegsAUS m m' -> fixed HA m' d ps LA LBL.
Proof.
  intros positive site heap arena old mu mono. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed_frame HA m m' d ps LA LBL old);[|exact arena].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as nd.
  assert (new : In (to_ablock (p,A,16+n)) (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry F R s m p A LA LBL n positive heap) as (range & _ & _ & _ & lim & bound & _).
  pose proof site as (_ & lo & _ & height & limit & _ & _ & _ & _ & _ & _ & _ & _ & vrange & vlim & _).
  pose proof (@ATOP_hi rc) as top. pose proof (@ATOP_lo rc) as bottom.
  assert (covered : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (LA ++ LBL)).
  { intros b [lb|la];apply in_or_app;[now right|left;now apply In_lib_arenaA]. }
  assert (blocks : forall b, In b (LA ++ LBL) -> let x := ab3_addr b in let k := ab3_size b in
    (A+(16+n)<=x \/ x+k<=A) /\ (V_A F+SAU_V_SIZE<=x \/ x+k<=V_A F) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=x /\ x+k<=ATOP).
  { intros b here. assert (member : In b (ac_lb F ++ head ++ LBL)) by (apply in_or_app;right;now right).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap new (In_LBa_l F head LBL b member) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireHeadA.different F (p,A,16+n) LA LBL b nd here)) as apart.
    pose proof (V_apart_blk AI F 0 R s head LBL m heap site b member) as v.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap (In_LBa_l F head LBL b member)) as (l & _ & h).
    destruct b as [[pb ab] sz]. cbn [ab3_addr ab3_size to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size fst snd] in *;tauto. }
  assert (protected : forall b x, In b (LA ++ LBL) -> ab3_addr b<=x<ab3_addr b+ab3_size b -> outside writes x).
  { intros b x b0 h. destruct (blocks b b0) as (p0 & v0 & _ & bt). cbn [writes outside]. unfold SAU_V_SIZE in v0;repeat split;lia. }
  intros x xok h. split;[apply mu;rewrite Mem.wa_unsigned by lia|exact (mono (Mem.wa x))].
  destruct h as [(b & h & inb)|[(b & h & inb)|[table|(x' & b0 & ->)]]].
  - exact (protected b x (covered _ (or_introl h)) inb).
  - exact (protected b x (covered _ (or_intror h)) inb).
  - cbn [writes outside]. unfold A_DSLC_LO,A_DSLC_HI in table. repeat split;lia.
  - assert (t : 0 <= x' < ATOP).
    { destruct b0 as [(b & h & inb)|(b & h & inb)];[pose proof (blocks b (covered _ (or_introl h))) as (_ & _ & l & u)|pose proof (blocks b (covered _ (or_intror h))) as (_ & _ & l & u)];unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in l;lia. }
    cbn [writes outside]. rewrite shadow_of_div. unfold amem_rng,SHB,HIGHMEM_LO,SAU_V_SIZE in *;Z.div_mod_to_equations;repeat split;lia.
Qed.
End Origin.
