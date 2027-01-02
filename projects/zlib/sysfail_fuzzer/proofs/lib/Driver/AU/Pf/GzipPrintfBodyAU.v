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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfFillAU GzipPrintfFilledAU GzipPrintfSelectedAU SAU_A44_io GzipPrintfCallAU GzipPrintfReturnAU GzipPrintfNoteAU GzipPrintfStringAU GzipPrintfDispatchAU GzipPrintfPrepareAU SAU_A53_state.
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
Module Selected := GzipPrintfSelectedAU.
Definition branch {rc:runConstT} resv (w:option (N*handle zobj)) (v:option (list Z)) k n width :=
  match GzPrintfArmS.gz_of w, v with
  | Some (slot,hn,g),Some bs=>Selected.tail_model resv g slot hn k n bs width
  | _,_=>retD 2
  end.
Section Body.
  Context {rc:runConstT}.
  Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d0 d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (sv:list word) (handle:option (N*DslState.handle zobj)) (pw:Z)
    (value:option (list Z)) (ptr class number width:Z).
  Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
  Local Notation k := (class mod 9).
  Local Notation actual := (Z.min width 40000).
  Local Notation regs r5 link v0 v1 v2 v3 v4 v5 v6 v7 r7 :=
    (arm_regsSAU F FB r5 link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 v0 v1 v2 v3 v4 v5 v6 v7
      (wz pw) r7 (wz class) (wz number) (wz ptr) (wz (V_A F)) t3 t4 t5 t6).
  Local Notation result := (Selected.post F FB R d m sv).

  Theorem run :
    Call.native resv -> State.ctx53 resv F FB sv -> state F FB R d s m c lo mid sv -> dinv d ->
    arm_roomA d0 -> mfSA 0 d0 d -> gz_roomSAU d -> d_alloc_n d+42<2^31 -> DriverRuntimeKitA.kit m ->
    frm0 fc -> SAU_A44_io.handle44 handle d c pw -> 0<=class<256 -> 0<=number<2^32 -> 0<=width<65536 ->
    GzipPrintfStringAU.data value d c m ptr -> GzipPrintfStringAU.apart value F ptr -> invariant m ->
    Impl.implMDA R (branch resv handle value k number actual d) s result
      (MS (regs (wz 2) ra (wz width) a1 a2 a3 a4 a5 a6 a7 s7) fr (wz P.width_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros native ctx st inv room mf gz alloc kit frm hit cls num wid data apart whole.
    pose proof ctx as (ok & sp & bk & len & resvd). pose proof st as (fp & mc & df & dk).
    pose proof fp as (_ & _ & img & _). pose proof mc as (la & lb & er & mo).
    assert (mi:mem_inv psegsAUS m) by (unfold I.MemInvAo in mo;tauto).
    pose proof whole as (bytes & cells & valid).
    destruct (GzipPrintfFillAU.first psegsAUS m AddrAUS.d_sc_astr 40001 bytes ltac:(apply Nat.ltb_lt;reflexivity) cells) as (head & bytev & header).
    assert (hpbound:0<=pw<2^64) by (destruct handle as [[slot h]|]; [destruct hit as (g & _ & _ & _ & b & _)|change (pw=0) in hit];lia).
    assert (spbound:0<=ptr<2^64) by (destruct value;[destruct data as (b & _)|change (ptr=0) in data];lia).
    apply Prefix.implMDA_prefix. eapply GzipPrintfPrepareAU.choose;[exact hpbound|exact spbound|lia|exact bytev|exact mi|exact header|..].
    - exact img.
    - intros missing.
      assert (skip:GzPrintfArmS.gz_of handle=None \/ value=None).
      { destruct handle as [[slot he]|];[|now left]. destruct value as [bs|];[|now right].
        destruct hit as (g & _ & _ & _ & hv & _). destruct data as (v & _). lia. }
      unfold branch. destruct skip as [skip|skip].
      1: rewrite skip.
      2: subst value;destruct (GzPrintfArmS.gz_of handle) as [[[slot hn] g]|].
      all: apply evtF_done; apply Laws.implMDA_ret; apply evtF_done;split;[apply Zone.fpk_refl|];
        exists (wz width),(wz pw),s7,(wz class),(wz number),(wz ptr),(wz (V_A F)),fc,m,c,lo,mid;
        split; [repeat eexists;reflexivity|];split;[exact frm|];split;[exact st|];
        split;[apply ASpPresSAU.presFA_refl|];split;[apply mf_reflA;[lia|exact (proj1 (proj2 (vw_cur _ (di_wf _ inv))))]|split;[lia|exact whole]].
    - intros live nonzero ->. apply evtF_done. destruct handle as [[slot e]|];[|change (pw=0) in hit;contradiction].
      destruct value as [bs|];[|change (ptr=0) in data;contradiction]. destruct hit as (g & ep & eq & ek & pos & sl & hobj & vp).
      unfold branch,GzPrintfArmS.gz_of. rewrite ep.
      assert (obj:nthN slot (d_h d) h_empty={|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=h_n e|}).
      { rewrite <- eq. clear -ek ep. destruct e;cbn in *;subst;reflexivity. }
      eapply (Selected.run resv F FB R d0 d s m c lo mid sv slot (h_n e) pw g class number actual ptr bs);
        eassumption || exact pos || (unfold GzPrintfArmS.ASTR_MAX;lia).
    - intros live nonzero cold. destruct handle as [[slot e]|];[|change (pw=0) in hit;contradiction].
      destruct value as [bs|];[|change (ptr=0) in data;contradiction]. destruct hit as (g & ep & eq & ek & pos & sl & hobj & vp).
      unfold branch,GzPrintfArmS.gz_of. rewrite ep.
      assert (obj:nthN slot (d_h d) h_empty={|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=h_n e|}).
      { rewrite <- eq. clear -ek ep. destruct e;cbn in *;subst;reflexivity. }
      eapply evtF_cut.
      { eapply (GzipPrintfFillAU.native F FB R pw actual class number ptr);eassumption. }
      intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & -> & mu & wm & mix & stack & fill).
      destruct (GzipPrintfFilledAU.restore F FB R d s m mx c lo mid sv bs ptr ok sp bk st data apart mu wm mix stack fill)
        as (stx & datax & wholex & firstx & pr).
      assert (kitx:DriverRuntimeKitA.kit mx).
      { apply (DriverDispatchA.exit_kit_keep _ _ m mx kit pr).
        pose proof stx as (_ & (lx & bx & ex & mox) & _). unfold I.MemInvAo in mox;tauto. }
      apply evtF_done. eapply Laws.implMDA_mono.
      { eapply (Selected.run resv F FB R d0 d s mx c lo mid sv slot (h_n e) pw g class number actual ptr bs);
          eassumption || exact pos || (unfold GzPrintfArmS.ASTR_MAX;lia). }
      intros [v dv] sx Rx ms (fx & b0 & v6 & v7 & v8 & v9 & v10 & v11 & fcx & my & cy & loy & midy & regs & frm' & sty & pr' & mf' & status & buffer).
      split;[exact fx|]. exists b0,v6,v7,v8,v9,v10,v11,fcx,my,cy,loy,midy.
      split;[exact regs|]. split;[exact frm'|]. split;[exact sty|]. split;[eapply ASpPresSAU.presFA_trans;eassumption|]. exact (conj mf' (conj status buffer)).
  Qed.
End Body.
