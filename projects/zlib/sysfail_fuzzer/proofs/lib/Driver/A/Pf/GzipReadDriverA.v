(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipWriterCompressionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipInitializeA GzipInitNativeA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Nodes Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS DslZlibS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA LibRepA LibLawsGlueA LawsGlueA ArmLocalKitSA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverOperationsA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA SA_A39_close3 SA_A39_close3io SA_A39_proof SA_A39_walk EofCallA GzipReadOperationA ErrorMessageA GzErrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadDataReportA GzipDataOutputA GzipFreadNoteFrameA GzipNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A39_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ASpPresSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferKeepA SA_A39_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
Import ListNotations.
Local Open Scope Z_scope.
Module Slot := ArmLocalKitSA.
Module Frame := SA_A39_close3.
Module D := ZArmsModelSA.
Module HandleLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LawsGlueA.
Module FrameLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsGlueA.
Module HandleRep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module Foot := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module Machine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Section ReadDriver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation rep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := HandleRep.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full.
Local Notation arm := (Frame.ARM39c resv (D.ZSTEPSA resv AddrAS.d_sc_io) (D.ZKDA resv) (D.ZKIA resv) (D.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS rep hp AI DriverRuntimeKitA.kit).
Local Ltac region := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
Local Ltac local_slot := unfold Slot.slot_okA,SA_DS_LOC,SA_DS_FKN;cbn;lia.

Definition read_call : Prop.
Proof.
  let T:=type of arm in
  lazymatch T with
  | _ -> ?read -> ?error -> ?eof -> ?note -> ?report -> ?keep -> _ =>
      exact read
  end.
Defined.

Local Lemma open_slot :
  ltac:(let T:=type of arm in lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
Proof.
  intros F FB R d s m c sv _ (fp & memory & stack & fake).
  destruct (Slot.arm_slot_open4A rep hp AI F FB R d s m c sv 272 34 ltac:(local_slot)
      fp memory stack fake) as (sh & w & bytes).
  exists sh,w. split;[eapply FrameAlignment.A.arm_frame_aligned;exact memory|exact bytes].
Qed.

Lemma keeps_io W m mx :
  munch W m mx ->
  (forall a, AddrAS.d_sc_io<=a<AddrAS.d_sc_io+32768 -> outside W a) -> SA_A39_proof.iok39 m mx.
Proof.
  intros writes away r bytes before pos. destruct (before pos) as (size & octets & width & data).
  split;[exact size|]. split;[exact octets|]. split;[exact width|].
  eapply ShadowKitA.bytes_at_munch;[exact data|exact writes|]. intros i inside.
  unfold to_bytes in inside. rewrite length_map in inside.
  change (Z.of_nat (length bytes)=r) in size. change (r<=32768) in width.
  apply away;change (AddrAS.d_sc_io<=AddrAS.d_sc_io+Z.of_nat i<AddrAS.d_sc_io+32768);lia.
Qed.

Local Lemma error :
  ltac:(let T:=type of arm in lazymatch T with _ -> _ -> ?P -> _ => exact P end).
Proof.
  intros F FB R d s m c sv slot n g pv rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & blk & len & reserved) (aligned & cell) (positive & index & selected & word) valid frm.
  pose proof (f_equal (@DslState.h_p _) selected) as payload.
  destruct (Slot.arm_slot_cellsA rep hp AI _ _ _ _ _ _ _ _ _ _ _ _ cell) as (fp & mem & _).
  destruct (GzErrorCallA.handle_cells F FB R d s m c slot g pv blk mem valid ltac:(lia) index payload word)
    as (_ & _ & _ & _ & _ & mode & _).
  unfold arm_regsSA.
  eapply (ErrorMessageA.gzerror_value_call F FB R d s m c sv slot g pv 272);
    try solve [eassumption|lia|reflexivity|local_slot].
  intros mx value y1 y2 y3 y4 y5 y6 _ fits saved preserved changed.
  replace (ret_pc (Z_to_bv 64 SA_A39_walk.SA39_RET_ERR)) with (Z_to_bv 64 SA_A39_walk.SA39_RET_ERR)
    by (apply bv_eq;vm_compute;reflexivity).
  apply ExecF.evtF_done. exists value,fc,mx. split.
  - unfold SA_A39_proof.ret39,arm_regsSA. repeat eexists.
  - unfold GzqS.gz_errnum. rewrite mode. split;[exact frm|]. split;[exact fits|].
    split;[exact (conj aligned saved)|]. split;[exact preserved|].
    eapply keeps_io;[exact changed|]. intros x inside. destruct ok as (_ & low & room & _).
    pose proof (@ATOP_lo rc). pose proof (proj1 (Slot.arm_slot_numA FB blk)).
    pose proof SA_A39_close3io.scio_below_img39 as image_end;change (AddrAS.d_sc_io+32768<=AddrAS.img_hi) in image_end.
    unfold ARM_STACK_A,SA_DS_FRAME in *. cbn [outside fst snd];intuition lia.
Qed.

Local Lemma eof :
  ltac:(let T:=type of arm in lazymatch T with _ -> _ -> _ -> ?P -> _ => exact P end).
Proof.
  intros F FB R d s m c sv slot n g pv rcw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & blk & len & reserved) (fp & mem & stack & fake) (positive & index & selected & word) valid frm.
  unfold arm_regsSA.
  eapply (EofCallA.eof_call_frame F FB R d s m c sv slot g pv);try solve [eassumption|lia|rewrite selected;reflexivity].
  intros y1 y2 y3 mx state preserved fits untouched.
  replace (ret_pc (Z_to_bv 64 SA_A39_walk.SA39_RET_EOF)) with (Z_to_bv 64 SA_A39_walk.SA39_RET_EOF)
    by (apply bv_eq;vm_compute;reflexivity).
  apply ExecF.evtF_done. exists fc,mx. split.
  - unfold SA_A39_proof.ret39,arm_regsSA. repeat eexists.
  - split;[exact frm|]. split;[exact fits|]. split;[exact state|]. split;[exact preserved|].
    eapply keeps_io;[exact untouched|]. intros x inside.
    destruct ok as (_ & low & room & _). pose proof (@ATOP_lo rc).
    unfold ARM_STACK_A,SA_DS_FRAME in *. cbn [outside fst snd];intuition lia.
Qed.

Local Lemma print_room d0 d k :
  SA_A39_proof.room39 d0 k d -> 0<=k<=11 -> d_pc d<=d_fe d /\ d_out_bytes d+239<2^63.
Proof.
  intros (((cursor & _ & room) & _) & _ & effect & _) bound.
  pose proof (ArmKitPA.mf_pcA _ _ _ effect);pose proof (ArmKitPA.mf_feA _ _ _ effect).
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ effect). unfold ARM_OUT_MAX,ARM_NOTES_MAX in room;lia.
Qed.

Local Lemma after_print F FB R0 R d0 d s m0 m sv ret k kind s6 s7 s8 s9 s10 s11 dx sx Rx ms (P: _ -> Prop) :
  0<=k -> Foot.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m ->
  SA_A39_proof.room39 d0 k d ->
  GzipNoteA.post F FB R d s m sv ret kind s6 s7 s8 s9 s10 s11 dx sx Rx ms -> P (ms_mem ms) ->
  SA_A39_proof.cl_post39 rep hp AI ret (k+1) F FB R0 d0 m0 P sv kind s6 s7 s8 s9 s10 s11 dx sx Rx ms.
Proof.
  intros kpos grew saved (room & gzip & ticks & _) (grew' & a0 & fc & mx & c & back & frm & fp & mem & frame & fake & keep & one & inv) prop.
  split;[eapply Foot.fpk_trans;eassumption|]. exists a0,fc,mx. split;[exact back|]. split;[exact frm|].
  split;[exists c;exact (conj fp (conj mem (conj frame fake)))|].
  split;[eapply ASpPresSA.presFA_trans;eassumption|].
  split;[exact (conj room (conj gzip (conj (ArmKitPA.mf_transA k 1 d0 d dx ticks one kpos ltac:(lia)) inv)))|].
  destruct back as (link & i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & fr' & ->);exact prop.
Qed.

Local Lemma note_format : GzipFreadNoteFrameA.format_ok SA_A39_walk.SA39_NFMT SU_A39_note.ZF_gz_read39.
Proof. vm_compute;reflexivity. Qed.

Local Lemma note :
  ltac:(let T:=type of arm in lazymatch T with _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
Proof.
  intros F FB R0 R d0 d s m0 m sv len r g t0 t1 t2 a6 a7 s6 s7 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & blk & saved & reserved) grew (c & fp & memory & stack & fake) before room bound result er eof frm.
  pose proof (print_room d0 d 9 room ltac:(lia)) as (cursor & space).
  assert (inv:dinv d) by exact (proj2 (proj2 (proj2 room))).
  change (0<=len<=32768) in bound.
  eapply Machine.implMDA_mono.
  { eapply (GzipFreadNoteFrameA.note F FB R d s m c sv SA_A39_walk.SA39_RET_NOTE SA_A39_walk.SA39_NFMT
      SU_A39_note.ZF_gz_read39 (SU_A39_note.rd39_line len r (GzqS.gz_errnum g) (GzqS.gzeof_m g))
      (SU_A39_note.rd39_args len r (GzqS.gz_errnum g) (GzqS.gzeof_m g)));
      try solve [eassumption|apply bv_eq;vm_compute;reflexivity|exact note_format|apply SU_A39_note.rd39_args_static;lia
                |apply SU_A39_note.rd39_renders;lia|apply SU_A39_note.rd39_fp_calls|apply SU_A39_note.rd39_line_len|apply SU_A39_note.rd39_line_bytes].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.args_staticA SU_A39_note.rd39_args].
    repeat apply conj;first [apply SU_A39_note.arg_u39|apply SU_A39_note.arg_i39|exact I];lia. }
  intros [u dx] sx Rx ms (growing & a0 & fx & mx & cx & back & form & range & mem & frame & fk & keep & tick & inv' & writes & mono).
  eapply (after_print F FB R0 R d0 d s m0 m sv _ 9);[lia|exact grew|exact before|exact room| |].
  - split;[exact growing|]. exists a0,fx,mx,cx. exact (conj back (conj form (conj range (conj mem
      (conj frame (conj fk (conj keep (conj tick inv')))))))).
  - destruct back as (link & i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & fr' & ->).
    intros n bs old pos. destruct (old pos) as (size & octets & width & data).
    split;[exact size|]. split;[exact octets|]. split;[exact width|].
    eapply GzipDataOutputA.buffer_unchanged;[exact (proj1 (ArmFrameKitSA.arm_site_ofSA _ _ ok blk))| |exact data|exact writes].
    change (0<=zlength bs<=32768);change (n<=32768) in width;lia.
Qed.

Local Lemma report :
  ltac:(let T:=type of arm in lazymatch T with _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
Proof.
  intros F FB R0 R d0 d s m0 m sv r bytes t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & blk & saved & reserved) grew (c & fp & memory & stack & fake) kept room positive fits original frm.
  destruct (original positive) as (size & octets & width & data).
  pose proof (print_room d0 d 10 room ltac:(lia)) as (_ & space).
  assert (inv:dinv d) by exact (proj2 (proj2 (proj2 room))).
  change (r<=32768) in width. subst r.
  eapply Machine.implMDA_mono.
  { eapply (GzipFreadDataReportA.data F FB R d s m c sv SA_A39_walk.SA39_RET_REP bytes);
      first [eassumption|apply bv_eq;vm_compute;reflexivity|lia]. }
  intros [u dx] sx Rx ms (post & buffer).
  eapply (after_print F FB R0 R d0 d s m0 m sv _ 10);[lia|exact grew|exact kept|exact room|exact post|].
  intros _. exact (conj eq_refl (conj octets (conj width buffer))).
Qed.

Local Lemma keep :
  ltac:(let T:=type of arm in lazymatch T with _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P end).
Proof.
  intros F FB R0 R d0 d s m0 m sv r bytes t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & blk & len & reserved) grew (c & fp & memory & (lo & mid & frame) & fake) kept
    (room & gzip & effect & inv) positive fits original kit locale frm.
  destruct (original positive) as (size & octets & width & data).
  change (r<=32768) in width. subst r.
  assert (budget:d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31).
  { destruct room as ((_ & headroom & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect).
    unfold ARM_TICKS_MAX,GzCloseM.GZCLOSE_TICKS_S in *;lia. }
  assert (program : 0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ effect);exact (proj2 room)).
  eapply Machine.implMDA_mono.
  { unfold arm_regsSA. eapply (BufferKeepA.run false resv F FB R s d m c 1 bytes lo mid sv
      (Z_to_bv 64 SA_A39_walk.SA39_RET_KEEP) t0 t1 t2 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_s1 F))
      (Z_to_bv 64 0) a4 a5 a6 a7 (Z_to_bv 64 FB) (Z_to_bv 64 (ShadowA.shadow_of FB)) (Z_to_bv 64 (V_A F))
      (Z_to_bv 64 (zlength bytes)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
      (CloseAsan.close resv (GzipWriterCompressionA.remaining resv)
        (GzipInitializeA.initialize resv (GzipInitNativeA.initialize resv))));
      first [eassumption|left;reflexivity|change (zlength bytes<=32769);lia|vm_compute;reflexivity]. }
  intros [u dx] sx Rx ms (grow & ra & i0 & i1 & i2 & value & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6
    & fx & fcx & mx & cx & -> & form & memory' & stack' & fake' & pres & ticks & valid).
  replace (ret_pc (Z_to_bv 64 SA_A39_walk.SA39_RET_KEEP)) with (Z_to_bv 64 SA_A39_walk.SA39_RET_KEEP)
    by (apply bv_eq;vm_compute;reflexivity).
  split;[eapply Foot.fpk_trans;eassumption|]. exists value,fcx,mx. split.
  - unfold SA_A39_proof.ret39,arm_regsSA. repeat eexists.
  - split;[exact form|]. split.
    + exists cx. split;[|exact (conj memory' (conj (ex_intro _ lo (ex_intro _ mid stack')) fake'))].
      eapply (AFpZoneSA.fpA_fpk_minvc AI rep hp (arm_ctxA F FB) R Rx R d s m c);
        first [exact (proj1 (ArmFrameKitSA.arm_site_ofSA _ _ ok blk))|eassumption].
    + split;[eapply ASpPresSA.presFA_trans;eassumption|]. split;[|exact I].
      exact (conj room (conj gzip (conj (ArmKitPA.mf_transA 11 15 d0 d dx effect ticks ltac:(lia) ltac:(lia)) valid))).
Qed.

Theorem operation_at d :
  SA_A39_proof.read39_at resv rep hp AI DriverRuntimeKitA.kit d -> GzipReadOperationA.on_input resv d.
Proof.
  intro read.
  refine (@SA_A39_proof.arm_from_read_at rc resv (D.ZSTEPSA resv AddrAS.d_sc_io) (D.ZKDA resv) (D.ZKIA resv) (D.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS rep hp AI DriverRuntimeKitA.kit (Frame.E39c rep hp AI)
    (HandleLaws.LR_KINDS_lawA_of _ _ laws) error eof note report keep open_slot
    (Frame.FCELL39_closeSA resv rep hp AI)
    (Frame.FSH39_closeSA resv rep hp AI (FrameLaws.LR_FRAME_lawA_of _ _ laws)
      (FrameLaws.LR_VM_lawA_of _ _ laws) GlobalShadowA.gs_frame_AI_SA ltac:(region) ltac:(region))
    (Frame.FER39_closeSA resv rep hp AI (FrameLaws.LR_FRAME_lawA_of _ _ laws)
      (FrameLaws.LR_VM_lawA_of _ _ laws) GlobalShadowA.gs_frame_AI_SA ltac:(region) ltac:(region))
    (Frame.FCLOSE39_closeSA resv rep hp AI) (SA_A39_close3io.IOSLOT39_closeSA resv rep hp AI)
    DriverDispatchA.exit_kit_keep _ (GzipReadOperationA.row resv) (FrameLaws.LR_FRAME_lawA_of _ _ laws)
    (FrameLaws.LR_VM_lawA_of _ _ laws) GlobalShadowA.gs_frame_AI_SA ltac:(region) ltac:(region)
    (HandleRep.ll_hp_nzA _ _ laws) d read).
  intros m kit. exact (proj2 (proj2 (LocPin0InstSA.exit_kitSA0_kit m (DriverRuntimeKitA.original m kit)))).
Qed.
Theorem operation : read_call -> DriverOperationsA.operation resv 39%N.
Proof.
  intros read F FB R d. exact (operation_at d (fun f fb r => read f fb r d) F FB R).
Qed.
End ReadDriver.
