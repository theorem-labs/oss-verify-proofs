(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzPrintf_m GzipPrintfFormats GzipPrintfRegisters GzipPrintfStrings.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfCallAU GzipPrintfReturnAU GzipPrintfNoteAU GzipPrintfStringAU GzipPrintfDispatchAU GzipPrintfPrepareAU SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.
Local Notation frame FB lo mid sv := (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv).

Module Dispatch := GzipPrintfDispatchAU.
Module Reg := GzipPrintfRegisters.
Module State := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_state.
Local Notation faddr := GzipPrintfFormats.AU.address.
Module Call := GzipPrintfCallAU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Prefix := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module Return := GzipPrintfReturnAU.
Definition tail_model {rc:runConstT} resv g slot hn k n raw width :=
  bindD (Call.model resv g (Z.to_N k) n raw width)
    (fun rg => let '(r,g'):=rg in bindD (modifyD (Call.stored slot hn g'))
      (fun _ => bindD (znote psa_so set_so_psa (SU_A48_note.ps48_line k width r (GzStateS.gz_err g')))
         (fun _=>retD (if r <=? 0 then 1 else 0)))).
Section Select.
  Context {rc:runConstT}.
  Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d0 d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (sv:list word) (slot:N) (hn pv:Z) (g:GzStateS.gzst) (class n width ptr:Z) (raw:list Z).
  Variables (r5 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
  Local Notation k := (class mod 9).
  Local Notation reg := (arm_regsSAU F FB r5 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz pv) (wz width) (wz class) (wz n) (wz ptr) (wz (V_A F)) t3 t4 t5 t6).
  Definition post (rv:Z*DS) sx Rx ms :=
    let '(v,dx):=rv in Zone.fpk (ac_L F) R Rx /\
    exists b0 s6 s7 s8 s9 s10 s11 fc1 mx cx lox midx,
      State.ret53 F FB (wz v) SAU_DEPI b0 s6 s7 s8 s9 s10 s11 fc1 mx ms /\ frm0 fc1 /\
      state F FB Rx dx sx mx cx lox midx sv /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ mfSA 17 d dx /\ 0<=v<=2 /\ invariant mx.

  Theorem run :
    Call.native resv -> State.ctx53 resv F FB sv -> state F FB R d s m c lo mid sv -> dinv d ->
    arm_roomA d0 -> mfSA 0 d0 d -> gz_roomSAU d -> d_alloc_n d+42<2^31 -> DriverRuntimeKitA.kit m ->
    frm0 fc -> (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=hn|} ->
    nthN slot (pws c) 0=pv -> hp (Some (ZO_gz g)) pv -> 0<pv<2^64 ->
    0<=class<256 -> 0<=n<2^32 -> 0<=width<=GzPrintfArmS.ASTR_MAX ->
    GzipPrintfStringAU.data (Some raw) d c m ptr -> invariant m ->
    rw_cells psegsAUS m AddrAUS.d_sc_astr [C1 (Z_to_bv 8 65)] ->
    Impl.implMDA R (tail_model resv g slot hn k n raw width d) s post
       (MS reg fr (wz P.class_start) fc None m (seg_rom psegsAUS)).
  Proof.
    intros native ctx st inv room mf gz alloc kit frm sl obj slotptr hpv pos cls num wr data whole first.
    pose proof st as (fp & mc & _). pose proof ctx as (ok & sp & bk & len & reserved).
    change (Region.ablk FB (FB+1024)) in bk. pose proof (Region.ablk_lin _ _ bk) as (_ & fbpos & _ & fbhi).
    assert (fbr:0<=FB<2^47) by lia.
    pose proof mc as (la & lb & er & mo). assert (mi:mem_inv psegsAUS m) by (unfold I.MemInvAo in mo;tauto).
    pose proof fp as (_ & _ & img & _). pose proof (Z.mod_pos_bound class 9 ltac:(lia)) as kb.
    apply Prefix.implMDA_prefix. eapply GzipPrintfPrepareAU.select;[exact cls|]. intros h0 h1.
    eapply Dispatch.enter;[exact kb|exact num|exact fbr|exact mi|exact img|]. intros b2 b3 b4 regs.
    apply evtF_done. unfold tail_model,bindD at 1. eapply Laws.implMDA_bind.
    { eapply (native F FB R d s m c lo mid sv slot hn pv g k n width ptr raw);
        eassumption || exact (GzipPrintfStrings.precision_AU m whole first). }
    intros [[r gx] dx] sx Rx ms (fk & rr & rx & q0 & q1 & q2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & q3 & q4 & q5 & q6 &
       fx & fcx & mx & cx & lox & midx & -> & frmx & stx & dix & hit & vp & prx & mfx & buffer).
    apply Prefix.implMDA_prefix. eapply Dispatch.join;[exact kb|]. apply evtF_done.
    set (dx':=Call.stored slot hn gx dx) in *.
    match goal with |- Impl.implMDA _ _ _ _ ?ms =>
       change (Impl.implMDA Rx (bindD (znote psa_so set_so_psa (SU_A48_note.ps48_line k width r (GzStateS.gz_err gx)))
          (fun _=>retD (if r <=? 0 then 1 else 0)) dx') sx post ms) end.
    assert (rc_test:(r <=? 0)=(r <? 1)) by (destruct (Z.leb_spec r 0), (Z.ltb_spec r 1);first [reflexivity|lia]). rewrite rc_test.
    eapply Laws.implMDA_mono.
    { eapply (Return.finish F FB Rx dx' mx sv d0 (d_pc d0) sx cx lox midx slot hn pv r gx k width);
        eassumption || lia || idtac.
      replace (sd_pc d0 (d_pc d0)) with d0 by (destruct d0;reflexivity).
      eapply mf_monoA;[exact (mf_transA 0 16 _ _ _ mf mfx ltac:(lia) ltac:(lia))|lia]. }
    intros [out dd] ss Rs ms (fxy & v0 & v6 & v7 & v8 & v9 & v10 & v11 & fc' & my & cy & loy & midy &
       ret & frm' & st' & pr' & mf' & status & keep_buffer).
    split; [eapply Zone.fpk_trans;eassumption|].
    exists v0,v6,v7,v8,v9,v10,v11,fc',my,cy,loy,midy. split;[exact ret|]. split;[exact frm'|]. split;[exact st'|].
    split;[eapply ASpPresSAU.presFA_trans;eassumption|].
    exact (conj (mf_transA 16 1 _ _ _ mfx mf' ltac:(lia) ltac:(lia)) (conj status (keep_buffer buffer))).
  Qed.
End Select.
