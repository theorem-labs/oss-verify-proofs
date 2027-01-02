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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamFieldAU StreamFoldAU StreamScalarAU StreamHashAU StreamWindowStateAU StreamDeflateCodeAU StreamInflateCodeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Section Window.
Context {rc:runConstT}.
Variables (F:actxA)(K:spconstSAU)(SPE:Z)(R:footprint)(d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(st:PStateA)(c:VmCells.vmc)
 (LA LBL:list(AsanCtrl.aptr*Z*Z))(errv:word)(f:Z)(m0 start:mem)(hdr:word)(sav:list cell).
Let LB0:=LB F LA LBL. Let BL:=fb f::LB0. Let SPF:=ac_sp F. Let sp:=SPF + -160.
Let S:=Slot F. Let lo:=ac_lo F. Let W:=ARM_STACK_A-160.
Let frame:=St.frame AI (ac_L F) (psa_m st) LB0 R SPF f S lo W start hdr sav.
Hypothesis CTX:spctx_okSAU F K SPE. Hypothesis FP:fpA F R.
Hypothesis MO:A_minvA.MemInvAo LIB HP AI F R d st m0 c LA LBL errv.
Hypothesis KP0:A_serKeptA.ser_keepA LB0 (WD F) m0 start. Hypothesis WM0:wmono psegsAUS m0 start.
Variables (FR:bvmap 5 word)(fc:bv 32)(gp:word)(pv:Z)(s8 s10 sv:word).
Hypothesis HSM:FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Hypothesis FREL:FrameA.fake_release_a (AMalloc_iface.AHEAP AI). Hypothesis FLAG:FrameFlagA.fake_flag_a AI.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect (ac_L F) LB0 SPF f S lo.
Hypothesis RP:rng R f 512. Hypothesis RQ:rng R (shadow_of f) 64.
Variables (df:bool)(p b v:Z)(bs:list Z).
Let len:=Prelim.zlength bs. Let lw:=if v=?0 then len else 0.
Let s7:=wz(f+Loc.len_slot df). Let q:=shadow_of f.
Let cpu:=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv.
Let ready ofs acc:=StreamFoldAU.at_pc FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) s7 s8 (wz f) s10 (wz S) pv
  (fun u m => frame u m /\ Loc.live df f m p b lw) (AddrAUS.f_dsl_serialize+ofs) sv acc.
Definition success_ofs := if df then 0x770 else 0x754.
Definition return_ofs := if df then 0x52c else 0x324.
Local Notation pc ofs := (addr! (AddrAUS.f_dsl_serialize+ofs)).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word).
Hypothesis RESULT:-2^31<=v<2^31. Hypothesis SZ:0<=len<=32768. Hypothesis RANGE:Forall (fun b=>0<=b<256) bs.
Hypothesis BY:bytes_at psegsAUS start win (Stdio.to_bytes bs).
Local Ltac geo:=pose proof GE as G;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in G;try unfold sp,SPF,lo,S,W,q in *;repeat split;try exact I;lia.
Local Ltac raw proof:=eapply evtF_cut;[eapply proof;first [eassumption|geo]|];intros ? ->.
Local Ltac ranges:=repeat (apply Forall_cons;[unfold Ge.ranges;cbn [fst snd];geo|]);apply Forall_nil.
Local Ltac apart:=cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];geo.
Lemma emit acc : frame acc start -> Loc.live df f start p b lw ->
 evtF psegsAUS R (ready success_ofs (acc++DslZlib.ser_window(v,bs)))
 (cpu (wz (AddrAUS.f_dsl_serialize+return_ofs)) ra t0 t1 t2 (wz v) a1 a2 a3 a4 a5 a6 a7 sv t3 t4 t5 t6 start).
Proof.
 intros F0 LC. assert (LTEST:Prelim.zlength bs <=? 32768=true) by (apply Z.leb_le;exact (proj2 SZ)).
 unfold DslZlib.ser_window,ZIface.Z_OK. change (ZIface.zlength bs) with len.
 assert (TEST:len<=?32768=true) by exact LTEST. rewrite TEST,Bool.andb_true_r.
 destruct (Z.eqb_spec v 0) as [E|NE].
 - subst v. change lw with len in LC. pose proof (proj1 (proj1 LC)) as LEN.
   unfold return_ofs,success_ofs;destruct df;unfold s7,Loc.len_slot in *;cbn beta iota zeta in *.
   + raw StreamDeflateCodeAU.length_word.
     eapply evtF_cut;[eapply (StreamScalarAU.put AI F R (psa_m st) LB0 f start hdr sav HSM FREL FLAG NS AL GE FR fc) with (df:=true);[exact F0|exact LC|reflexivity]|].
     intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m1 & -> & F1 & L1).
     pose proof (proj1(proj1 L1)) as LEN1. raw StreamDeflateCodeAU.dictionary_bytes.
     pose proof(St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1) as P1.
     destruct (StreamWindowStateAU.buffer F K SPE R d st c LA LBL errv f m0 start hdr sav CTX FP MO KP0 WM0 _ m1 bs F1 BY SZ) as [B1 SL].
     eapply evtF_cut;[eapply (StreamHashAU.dictionary AI (ac_L F) (psa_m st) BL R S sp lo W); [exact P1|exact SZ|exact RANGE|exact B1|exact SL]|].
     intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m2 & -> & SC & MU & WM & MI).
     rewrite ret_pc_even by (vm_compute;easy). raw StreamDeflateCodeAU.success_return.
     apply evtF_done;do 17 eexists;split;[reflexivity|];split.
     * rewrite app_assoc. eapply St.raw;[exact NS|exact AL|exact GE|exact PROT|exact F1|exact MU|exact WM|exact MI|exact SC|ranges].
     * eapply Loc.through_munch;[exact L1|exact MU|exact WM|]. intros k IN;cbn [In] in IN;repeat destruct IN as [<-|IN];try contradiction;split;apart.
   + raw StreamInflateCodeAU.length_word.
     eapply evtF_cut;[eapply (StreamScalarAU.put AI F R (psa_m st) LB0 f start hdr sav HSM FREL FLAG NS AL GE FR fc) with (df:=false);[exact F0|exact LC|reflexivity]|].
     intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m1 & -> & F1 & L1).
     pose proof (proj1(proj1 L1)) as LEN1. raw StreamInflateCodeAU.dictionary_bytes.
     pose proof(St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F1) as P1.
     destruct (StreamWindowStateAU.buffer F K SPE R d st c LA LBL errv f m0 start hdr sav CTX FP MO KP0 WM0 _ m1 bs F1 BY SZ) as [B1 SL].
     eapply evtF_cut;[eapply (StreamHashAU.dictionary AI (ac_L F) (psa_m st) BL R S sp lo W); [exact P1|exact SZ|exact RANGE|exact B1|exact SL]|].
     intros ? (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m2 & -> & SC & MU & WM & MI).
     rewrite ret_pc_even by (vm_compute;easy). raw StreamInflateCodeAU.success_return.
     apply evtF_done;do 17 eexists;split;[reflexivity|];split.
     * rewrite app_assoc. eapply St.raw;[exact NS|exact AL|exact GE|exact PROT|exact F1|exact MU|exact WM|exact MI|exact SC|ranges].
     * eapply Loc.through_munch;[exact L1|exact MU|exact WM|]. intros k IN;cbn [In] in IN;repeat destruct IN as [<-|IN];try contradiction;split;apart.
 - assert (NZ: v mod 2^64 <> 0) by (intro E;Z.div_mod_to_equations;lia).
   unfold return_ofs,success_ofs;destruct df;unfold s7,Loc.len_slot in *;cbn beta iota zeta in *.
   + raw StreamDeflateCodeAU.dictionary_error. raw StreamDeflateCodeAU.error_word.
     change (DslState.ser_u32 4294967295) with (DslState.ser_u32 (-1)).
     eapply (StreamScalarAU.put AI F R (psa_m st) LB0 f start hdr sav HSM FREL FLAG NS AL GE FR fc) with (df:=true);[exact F0|exact LC|reflexivity].
   + raw StreamInflateCodeAU.dictionary_error. raw StreamInflateCodeAU.error_word.
     change (DslState.ser_u32 4294967295) with (DslState.ser_u32 (-1)).
     eapply (StreamScalarAU.put AI F R (psa_m st) LB0 f start hdr sav HSM FREL FLAG NS AL GE FR fc) with (df:=false);[exact F0|exact LC|reflexivity].
Qed.

Definition tail acc (ms:machine_state) :=
 exists r1 u5 u6 u7 b0 b1 b2 b3 b4 b5 b6 b7 r5 r6 r7 r8 r10 u11 u28 u29 u30 u31 m,
 ms=MS (mkR r1 (wz sp) gp (wz RATP_A) u5 u6 u7 (wz SPF) (wz sp) b0 b1 b2 b3 b4 b5 b6 b7 (wz q) (wz f) (wz 0) r5 r6 r7 r8 (wz f) r10 u11 u28 u29 u30 u31)
    FR (wz A_serfrSAU.A_SER_TAIL) fc None m (seg_rom psegsAUS) /\ frame acc m.
Lemma release acc m : frame acc m -> Loc.live df f m p b lw ->
 evtF psegsAUS R (tail acc)
 (cpu (wz(AddrAUS.f_dsl_serialize+success_ofs)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 sv t3 t4 t5 t6 m).
Proof.
 intros FM LC. pose proof(St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CS & _).
 unfold success_ofs;destruct df;unfold s7,Loc.len_slot in *;cbn beta iota zeta in *.
 - destruct LC as [[_ S20] [[_ S16] [_ S18]]]. eapply evtF_cut;[eapply StreamDeflateCodeAU.release;first [eassumption|geo]|].
   intros ? (m' & -> & MU & WM & MI' & _). apply evtF_done;do 23 eexists;split;[reflexivity|].
   eapply St.raw;first [exact FM|exact MU|exact WM|exact MI'|exact NS|exact AL|exact GE|exact PROT|eapply DescriptorLocalsAU.scells_preserved;[exact CS|exact MU|exact WM|apart]|ranges].
 - destruct LC as [[_ S22] _]. eapply evtF_cut;[eapply StreamInflateCodeAU.release;first [eassumption|geo]|].
   intros ? (m' & -> & MU & WM & MI' & _). apply evtF_done;do 23 eexists;split;[reflexivity|].
   eapply St.raw;first [exact FM|exact MU|exact WM|exact MI'|exact NS|exact AL|exact GE|exact PROT|eapply DescriptorLocalsAU.scells_preserved;[exact CS|exact MU|exact WM|apart]|ranges].
Qed.
End Window.
