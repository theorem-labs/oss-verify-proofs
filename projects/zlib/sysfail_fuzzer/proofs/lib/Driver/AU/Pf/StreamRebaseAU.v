(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SerializerStateAU SerializerGeometryAU.
#[local] Abbreviation LIB := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation Slot F := (ac_sp F+SAU_S_OFF).
#[local] Abbreviation LB F LA LBL := (A_minvA.LBa F LA LBL).
#[local] Abbreviation WW F := (SerializerGeometryAU.writes (ac_L F) (ac_sp F) (Slot F) (ac_lo F)).
#[local] Abbreviation WO F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)++[(Slot F,Slot F+20)]).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamContextAU.
#[local] Abbreviation WD F := ((AddrAUS.d_ser_win,AddrAUS.d_ser_win+32768)::WO F).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsStatSAU AciLocaleSAU AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamLocalsAU DescriptorLocalsAU ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Module Ge:=SerializerGeometryAU.
Module St:=SerializerStateAU.
Module Loc:=StreamLocalsAU.
Local Notation win:=AddrAUS.d_ser_win.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
Section Rebase.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)(d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list(AsanCtrl.aptr*Z*Z))(errv:word)(f:Z)(m0 me md:mem)(hdr:word)(sav:list cell).
Let LB0:=LB F LA LBL. Let BL:=fb f::LB0. Let SPF:=ac_sp F. Let sp:=SPF + -160.
Let S:=Slot F. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let frame from:=St.frame AI (ac_L F) (psa_m st) LB0 R SPF f S lo W from hdr sav.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis MO:A_minvA.MemInvAo LIB HP AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB0 (WO F) m0 md. Hypothesis WM0:wmono psegsAUS m0 md.
Hypothesis Z0:stk_shz0 psegsAUS me SPF ARM_STACK_A. Hypothesis ME:munch (WW F) me md.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect (ac_L F) LB0 SPF f S lo.
Local Ltac geo := pose proof GE as geo;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in geo;
  try unfold sp,SPF,lo,W,S,ARM_STACK_A in *;repeat split;try exact I;lia.
Local Ltac separate := cbn [disjoint_from fst snd app];geo.
Variables (k N:Z).
Hypothesis K0:8<=k<=62. Hypothesis SIZE:0<N<=8352.
Let DW:=[(win,win+32768);(f+8*k,f+8*k+4);(sp-N,sp)].
Lemma dictionary_client : Forall (fun i:Z*Z=> AMalloc_iface.aclient_range (AMalloc_iface.aci AI) BL (ATOP+4096) (fst i) (snd i-fst i)) DW.
Proof.
 unfold DW. constructor.
 - left;right;left. destruct AciCellsStatSAU.cell_ser_winSAU as (iv & IN & LO & HI).
   exists iv;split;[rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact (AciLocaleSAU.drv_img_rangesL_incl _ IN)|].
   cbn [fst snd];lia.
 - constructor;[|constructor;[|constructor]];
    cbn [fst snd];eapply (ser_gz_kind_SAU.gz_ranges_client AI LB0 SPF f S);[exact AL|geo|exact AL|geo].
Qed.
Lemma kept m acc : frame md acc m ->
 forall x,0<=x<2^64 -> A_serKeptA.ser_keptA LB0 (WD F) x -> outside DW x.
Proof.
 intros [P KP _ _ _ _] x XR KX. destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEAP & BK & _).
 assert (KW : A_serKeptA.ser_keptA LB0 (WW F) x).
 { eapply A_serKeptA.ser_kept_sub;[|exact KX]. intros y Y;apply (StreamContextAU.sub F K SPE CTX);exact(proj2 Y). }
 pose proof (PROT x XR KW) as O. unfold Ge.scratch in O;cbn [outside] in O.
 unfold DW;cbn [outside].
 destruct KX as [[D OUT]|[(b & HB & BX)|(a & (cls & base & n & HB & BX) & EQ)]].
 - unfold A_vnvA.vnv_entW in OUT;cbn [app outside] in OUT;geo.
 - destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP (or_intror HB)) as (L1 & L2 & U).
   change (AddrAUS.img_hi <= ABase.ab_addr b) in L1. geo.
 - destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP (or_intror HB)) as (L1 & L2 & U).
   change (AddrAUS.img_hi<=base) in L1;change (base+n<=ATOP) in U. pose proof (@ATOP_hi rc);pose proof (@ATOP_lo rc).
   rewrite EQ,ShzArithA.shadow_of_div in *. unfold SHB in *;unfold ARM_STACK_A,sp,SPF in *;Z.div_mod_to_equations;geo.
Qed.
Lemma rebase m m' acc : frame md acc m -> munch DW m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
 frame m' acc m' /\ A_serKeptA.ser_keepA LB0 (WD F) m0 m' /\ wmono psegsAUS m0 m' /\ stk_shz0 psegsAUS m' SPF ARM_STACK_A.
Proof.
 intros FR MU WM MI. pose proof (StreamContextAU.keep AI F K SPE R st LA LBL f m0 md hdr sav CTX KP0 _ _ FR) as KPRE.
 pose proof FR as [P KP WT HD TL SV].
 pose proof P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _ & _ & CS & _).
 assert (SC:A_serU32A.scellsA m' S acc) by (eapply DescriptorLocalsAU.scells_preserved;[exact CS|exact MU|exact WM|unfold DW;separate]).
 split.
 - constructor.
   + eapply ser_gz_kind_SAU.gz_rebuild with (m:=m)(s:=acc)(D:=DW);
      [exact P|exact MU|exact WM|exact MI|exact SC|exact dictionary_client| | | | | | ];
      unfold DW,A_SHGOT,A_SHVAR,A_UAR,RtCellsA.A_UARGOT;separate.
   + apply A_serKeptA.ser_keep_refl.
   + apply wmono_refl.
   + eapply rw_cells_transport;[exact HD|exact MU|exact WM|change(disjoint_from DW f 8);unfold DW;separate].
   + eapply rw_cells_transport;[exact TL|exact MU|exact WM|change(disjoint_from DW (f+504) 8);unfold DW;separate].
   + eapply rw_cells_transport;[exact SV|exact MU|exact WM|rewrite NS;unfold DW;separate].
 - split.
   + eapply A_serKeptA.ser_keep_stepA;[|exact MU|exact (kept _ _ FR)].
     intros x X K0';apply KPRE;[exact X|eapply A_serKeptA.ser_kept_sub;[|exact K0'];intros y Y;exact(proj2 Y)].
   + split;[eapply wmono_trans;[exact WM0|eapply wmono_trans;eassumption]|].
     assert (SF:stk_shz0 psegsAUS m SPF ARM_STACK_A).
     { eapply SerializerGzipReturnAU.gz_return_shadowSAU with (K:=K)(SPE:=SPE)(me:=me);[exact CTX|exact Z0| |exact SZ].
       intros x X;rewrite (A_serKeptA.ser_keep_munchA _ _ _ _ KP x X);exact (ME x X). }
     eapply ASpPresSAU.shz0_munchA;[exact SF|exact MU|].
     unfold DW;cbn [disjoint_from]. rewrite ShzArithA.nshz_val by (pose proof (@ATOP_lo rc);geo);rewrite ShzArithA.shadow_of_div.
     pose proof GE as G;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in G. pose proof (@ATOP_lo rc);pose proof (@ATOP_hi rc).
     unfold HIGHMEM_LO,SHB,sp,SPF,W,ARM_STACK_A in *;repeat split;try exact I;Z.div_mod_to_equations;lia.
Qed.
End Rebase.
