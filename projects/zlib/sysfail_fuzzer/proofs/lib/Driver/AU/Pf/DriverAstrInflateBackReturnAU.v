(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackOpenLocalAU DriverAstrInflateBackStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Mem Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireCloseA AcquireMemoryA ArmFrameKitSA ASpPresSAU A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU DriverAstrInflateBackOpenLocalAU DriverAstrInflateBackStoreAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Back := DriverAstrInflateBackFrameAU.
Module LocalState := DriverAstrInflateBackLocalStateAU.
Module O := DriverAstrInflateBackOpenLocalAU.
Module Store := DriverAstrInflateBackStoreAU.
Module MI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireMemoryA.
Module Close := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireCloseA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation hook := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA.
Section Return.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (len:length sv=13%nat).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation inside a := (fb+544<=a<fb+736).
Definition client R d s m c la lbl er xl mx :=
 MI.MemInvAo LR HP AI G R d s m c la lbl er /\
 (forall a,0<=a<2^64 -> H.aclient_addr (H.aci AI) (MI.LBa G la lbl) sp a -> ~xl a -> ~hook a -> ~inside a ->
   mx (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS mx (wa a)<>None)).

Lemma redirect R d s m c la lbl er xl mx cl :
 client R d s m c la lbl er xl mx -> cells_size cl=192%nat -> rw_cells psegsAUS mx (fb+544) cl -> mem_inv psegsAUS mx ->
 let mm:=Store.local_memory fb m mx in
 MI.MemInvAo LR HP AI G R d s mm c la lbl er /\ rw_cells psegsAUS mm (fb+544) cl /\
 munch [(fb+544,fb+736)] m mm /\ wmono psegsAUS m mm /\ mem_inv psegsAUS mm /\
 C.callpresA AI (MI.LBa G la lbl) sp xl mm mx.
Proof.
 intros [inv keep] size cells mi mm.
 assert (oldmi:mem_inv psegsAUS m).
 { clear -inv. unfold MI.MemInvAo in inv. repeat match type of inv with _ /\ _ => destruct inv as [? inv] end;assumption. }
 assert (local_mu:munch [(fb+544,fb+736)] m mm).
 { intros x away;apply Store.local_outside;cbn [outside] in away;intuition lia. }
 assert (newmi:mem_inv psegsAUS mm).
 { intros x b found. unfold mm,Store.local_memory in found. destruct ((fb+544<=?bv_unsigned x)&&(bv_unsigned x<?fb+736))%bool;
     [apply (mi x b)|apply (oldmi x b)];exact found. }
 assert (mono:wmono psegsAUS m mm).
 { intros x old. destruct (Z_lt_ge_dec (bv_unsigned x) (fb+544)) as [lo|lo];destruct (Z_lt_ge_dec (bv_unsigned x) (fb+736)) as [hi|hi].
   all: try solve [unfold wview,mm;rewrite (Store.local_outside fb m mx x ltac:(lia));exact old].
   assert (valid:0<=bv_unsigned x<2^64) by (pose proof (bv_unsigned_in_range 64 x);unfold bv_modulus in *;lia).
   assert (same:wa (fb+544+(bv_unsigned x-(fb+544)))=x) by (apply bv_eq;rewrite wa_unsigned by lia;lia).
   pose proof (proj2 cells) as (_ & _ & written). rewrite size in written.
   pose proof (written (bv_unsigned x-(fb+544)) ltac:(lia)) as good. rewrite same in good.
   unfold wview,mm. rewrite (Store.local_inside fb m mx x ltac:(lia));exact good. }
 assert (mm_cells:rw_cells psegsAUS mm (fb+544) cl).
 { eapply (DrvAgree.rw_cells_magree psegsAUS (fun a=>inside a));[|exact cells|rewrite size;lia].
   intros a bound where_. assert (eqn:mm (wa a)=mx (wa a)) by (apply Store.local_inside;rewrite wa_unsigned by exact bound;exact where_).
   split;[exact eqn|]. unfold wview;rewrite eqn;auto. }
 split;[exact (O.store F fb ctx block R d s m mm c la lbl er inv local_mu mono newmi)|].
 split;[exact mm_cells|]. split;[exact local_mu|]. split;[exact mono|]. split;[exact newmi|].
 intros a valid addr avoid. destruct (Z_lt_ge_dec a (fb+544)) as [lo|lo];destruct (Z_lt_ge_dec a (fb+736)) as [hi|hi].
 all: try solve [unfold mm,wview;rewrite (Store.local_inside fb m mx (wa a) ltac:(rewrite wa_unsigned by exact valid;lia));split;auto].
 all: destruct (keep a valid addr ltac:(tauto) ltac:(tauto) ltac:(lia)) as [eqn view];
    unfold mm,wview;rewrite (Store.local_outside fb m mx (wa a) ltac:(rewrite wa_unsigned by exact valid;lia));exact (conj eqn view).
Qed.

Lemma close rep R R' d d' s s' m mx c la lbl nl er xl cl cl' tag :
 Back.frame F fb R d s m c sv cl tag -> cells_size cl=192%nat -> cells_size cl'=192%nat ->
 rw_cells psegsAUS mx (fb+544) cl' -> client R d s m c la lbl er xl mx ->
 (forall a,xl a->exists b,In b (MI.lib_arenaA la) /\ ab3_addr b+16<=a<ab3_addr b+ab3_size b) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' ->
 H.AHEAP AI (ac_L F) R' (psa_m s') (MI.LBa G la (nl++lbl)) mx -> psa_so s'=psa_so s ->
 aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mx d' -> mem_inv psegsAUS mx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mx -> stk psegsAUS mx (ac_lo F) sp ->
 vm_rel HP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
 d_arena d'=d_arena d -> d_t d'=d_t d -> d_prog d'=d_prog d -> d_cfg d'=d_cfg d ->
 d_h d'=d_h d -> d_steps d'=d_steps d -> rep mx d' (pws c) la (nl++lbl) ->
 MI.MemInvAo rep HP AI G R' d' s' mx c la (nl++lbl) er /\
 presFA AI G (winArmSAU F fb) m mx /\
 (let mm:=Store.local_memory fb m mx in
   Back.frame F fb R d s mm c sv cl' tag /\ presFA AI G (fun _=>False) mm mx).
Proof.
 intros slot size size' cells keep domain fp heap so effects mi rt stack rel wf arena table prog cfg handles steps rep'.
 destruct (redirect R d s m c la lbl er xl mx cl' keep size' cells mi) as (opened & held & mu & mono & imi & external).
 set (mm:=Store.local_memory fb m mx) in *.
 pose proof (proj1 (AF.arm_site_ofSA F fb ctx block)) as site. pose proof ctx as (_ & _ & depth & _).
 unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 destruct (LocalState.update_cells F fb ctx block R d s m mm c sv cl cl' tag top len size size' slot mu mono imi held) as [slot' local_keep].
 pose proof opened as (_ & _ & _ & _ & _ & heap0 & _).
 assert (libdom:C.libdomA la lbl xl) by (intros a w;destruct (domain _ w) as (b & member & bounds);right;exists b;split;[exact member|lia]).
 pose proof (C.presSA_call_heap AI G R s la lbl xl sp mm mx R' s' la (nl++lbl) heap0 site heap ltac:(change (sp<=ac_sp F);lia) libdom external) as preserved.
 split.
 - refine (Close.close LR rep G R R' d d' s s' mm mx c la lbl nl er sp (fun a=>xl a \/ hook a)
      site opened _ _ fp external _ heap so effects mi rt stack rel wf arena table prog cfg handles steps rep').
   + change (ac_lo F<=sp);lia.
   + change (sp<=ac_sp F);lia.
   + intros a [w|h];[left;exact (domain a w)|right;exact h].
 - split;[|exact (conj slot' preserved)]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact local_keep|].
   eapply AF.presFA_weakenSA;[|exact preserved]. intros a impossible;contradiction.
Qed.
End Return.
