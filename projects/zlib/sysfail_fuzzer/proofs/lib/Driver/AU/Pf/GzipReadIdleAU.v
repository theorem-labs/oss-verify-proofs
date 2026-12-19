(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadOperationAU GzipReadDriverAU GzipReadCallAU GzipReadPublicZeroAU
    GzipGetcCallerAU GzErrorCallAU GzRdOpsNrLeafPfAU GzRdOpsKNrLeafPfAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Public := GzipReadPublicZeroAU.
Module Call := GzipReadCallAU.
Module Op := GzipReadOperationAU.
Module Native := GzRdOpsNrLeafPfAU.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPreservationAU.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word).
Variables (idx:N) (e:DslState.handle zobj) (g:gzst) (p:Z) (keep:bool).
Theorem native_frame width :
  0<=width<=320 ->
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  exists mapping, GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m mapping p g /\ (gz_mode g=GZ_READ -> GzReadM.gz_rhinv g) /\
  mem_inv image m /\ stk image m (ac_lo F) (ac_s1 F) /\ Native.nrl_geoA width (ac_s1 F) (ac_lo F) /\
  Native.nrl_fpA R width (ac_s1 F) /\ p+248<=ac_s1 F-width /\ shbase_ok image m /\ gz_blkA m p /\ gz_fpA R p /\
  bv_unsigned (wz (ac_s1 F))=ac_s1 F /\ bv_unsigned (wz p)=p.
Proof.
  intros fits ok sp block fp mem inv src.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & represented).
  destruct (GzErrorCallAU.handle_cells F FB R d s m c idx g p block mem inv (proj1 pos) slot point ptr)
    as (_ & shadow & geom & gzfp & below & _ & _ & stack).
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mem0 & _).
  pose proof ok as (align & low & deep & high & ceil & _ & _ & atop & _).
  pose proof fp as (stack_range & _ & image_range & _). pose proof (@ATOP_lo rc) as floor.
  assert (room:ac_lo F+4096<=ac_s1 F-width) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (lit:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ATOP_MIN in floor;unfold SAU_DS_FRAME in sp;lia).
  assert (pl:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  assert (st:stk image m (ac_lo F) (ac_s1 F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetSA.stk_subGL;[exact stack|unfold SAU_DS_FRAME in sp;lia]).
  assert (geometry:Native.nrl_geoA width (ac_s1 F) (ac_lo F)).
  { unfold Native.nrl_geoA. unfold SAU_DS_FRAME in sp. unfold HIGHMEM_LO,ATOP_MIN in *.
    assert (image_hi:AddrAUS.img_hi<17594333495296) by (vm_compute;congruence). Z.div_mod_to_equations;lia. }
  assert (footprint:Native.nrl_fpA R width (ac_s1 F)).
  { split;[exact image_range|]. eapply ExecF.rng_sub';[exact stack_range|unfold SAU_DS_FRAME in sp;lia]. }
  eexists;split;[exact (proj1 (proj1 represented))|]. split;[intros mode;exact (proj1 (proj1 (proj2 (proj1 represented)) mode))|]. split;[exact mem0|]. split;[exact st|].
  split;[exact geometry|]. split;[exact footprint|]. split;[lia|]. split;[exact shadow|]. split;[exact geom|]. split;[exact gzfp|exact (conj lit pl)].
Qed.
Theorem restore_at request (mm:word->option byte) a1 a2 a3 a4 a5 a6 a7 result t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  ShadowGzipHandle.source d c idx e g p -> frm0 fc -> (result=0 \/ result=(-1)) ->
  munch [(ac_s1 F-320,ac_s1 F)] m mm -> mem_inv image mm -> stk image mm (ac_lo F) (ac_s1 F) -> wmono image m mm ->
  Call.returned_at F FB sv idx (DslState.h_n e) p keep request R d m ((result,[],g),d) s R
    (MS (arm_regsSAU F FB (wz 2) (pc 9952) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz result)
      a1 a2 a3 a4 a5 a6 a7 (wz (Z.b2z keep)) (wz request) (wz p) (wz (FB+272)) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (pc 9952) fc None mm (seg_rom image)).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake inv src frm small changes mem' stack' writable.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  pose proof ok as (_ & _ & deep & _).
  assert (room:ac_lo F+4096<=ac_s1 F-320) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.arm_minv_stackSA lr hp AI
    ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_cell) ltac:(operation_cell)
    F FB R d s m mm c lo mid sv 320 ok sp block len fp mem frame fake ltac:(lia) room changes writable mem' stack')
    as (memory & frame' & fake' & kept).
  assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
    by (destruct e;cbn in *;subst;reflexivity).
  assert (ident:ShadowGzipHandle.store idx (DslState.h_n e) g d=d).
  { unfold ShadowGzipHandle.store. rewrite entry,<-selected,A_A04_cur.set_nthN_nthN_id4c by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  unfold Call.returned_at,Call.returned_for. rewrite ident.
  exists 0,c,mm,fc,fr,(pc 9952),a1,a2,a3,a4,a5,a6,a7,t0,t1,t2,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[exact small|]. split;[apply FP.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[now exists lo,mid|]. split;[exact fake'|]. split;[exact kept|].
  split;[apply ArmKitPA.mf_reflA;pose proof (vw_cur _ (di_wf _ inv));lia|]. split;[lia|]. split;[exact inv|]. split;[exact point|]. split;[exact ptr|].
  eapply GzipPrintfPreservationAU.outside_writes;[exact changes|exact writable|].
  assert (AddrAUS.d_sc_astr+40001<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  pose proof (@ATOP_lo rc). pose proof ok as (_ & low & depth & _).
  unfold ARM_STACK_A,SAU_DS_FRAME in *. cbn [disjoint_from fst snd]. split;[left;lia|exact I].
Qed.
Definition restore_state := restore_at 0.
End Call.

Definition idle g := gz_mode g<>GZ_READ \/ gz_again g=0.
Definition stopped g := GzReadM.gz_serious g=true /\ gz_have g=0.
Definition result g := if gz_mode g=?GZ_READ then Public.answer (gz_err g) else -1.
Lemma model {rc:runConstT} resv g (d:DS) st : idle g ->
  SA_A39_steps.rd39_mRD resv 0 g d st=Monad.mret ((result g,[],g),d) st.
Proof.
  intros guard. unfold SA_A39_steps.rd39_mRD. rewrite ZliftSKitP.zliftS_gs0.
  unfold GzReadM.gzread_m,result,Public.answer. destruct (gz_mode g=?GZ_READ) eqn:mode.
  - apply Z.eqb_eq in mode. destruct guard as [wrong|again];[contradiction|].
    rewrite again,!Z.eqb_refl. cbn [negb]. unfold GzReadM.gz_serious.
    change ZIface.Z_OK with 0. change ZIface.Z_BUF_ERROR with (-5).
    destruct ((gz_err g=?0) || (gz_err g=?-5))%bool eqn:err,(gz_have g=?0) eqn:have;
      cbn [negb andb];cbv beta iota zeta delta [ZIface.sbind ZIface.sret GzReadM.gz_read_m Prog.mbind fst snd];
      cbn [Z.eqb Z.leb Nat.eqb length negb];rewrite ?again,?Z.eqb_refl,?err;
      first [change (Monad.mret ((0,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((0,([]:list Z),g),d) st)
            |change (Monad.mret ((-1,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,([]:list Z),g),d) st)];
      now rewrite ZliftSKitP.zexit_gs0.
  - change (Monad.mret ((-1,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,([]:list Z),g),d) st).
    now rewrite ZliftSKitP.zexit_gs0.
Qed.

Lemma model_at {rc:runConstT} resv request g (d:DS) st :
  idle g -> (request=0 \/ stopped g) ->
  SA_A39_steps.rd39_mRD resv request g d st=Monad.mret ((result g,[],g),d) st.
Proof.
  intros guard [->|[bad empty]];[now apply model|].
  unfold SA_A39_steps.rd39_mRD. rewrite ZliftSKitP.zliftS_gs0.
  unfold GzReadM.gzread_m,result. destruct (gz_mode g=?GZ_READ) eqn:mode.
  - apply Z.eqb_eq in mode. destruct guard as [wrong|again];[contradiction|].
    rewrite bad,again,empty. unfold GzReadM.gz_serious in bad.
    apply Bool.negb_true_iff in bad. unfold Public.answer. rewrite bad.
    change (Monad.mret ((-1,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,([]:list Z),g),d) st).
    now rewrite ZliftSKitP.zexit_gs0.
  - change (Monad.mret ((-1,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,([]:list Z),g),d) st).
    now rewrite ZliftSKitP.zexit_gs0.
Qed.

Section Site.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem wrong_mode request : Op.read_at resv request (fun g=>gz_mode g<>GZ_READ).
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src wrong.
  pose proof (proj1 src) as positive.
  apply (BufferContractAU.implMDA_run37 R _ (fun dx:DS=>((-1,([]:list Z),g),dx))).
  { intros st. unfold SA_A39_steps.rd39_mRD. rewrite ZliftSKitP.zliftS_gs0. unfold GzReadM.gzread_m.
    rewrite (proj2 (Z.eqb_neq _ _) wrong).
    change (Monad.mret ((-1,([]:list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,([]:list Z),g),d) st).
    now rewrite ZliftSKitP.zexit_gs0. }
  unfold arm_regsSAU. destruct (native_frame F FB R d s m c idx e g p 80 ltac:(lia) ok sp block fp mem inv src)
    as (mapping & rep & rh & mi & stk & geo & cover & separ & shbase & blk & gfp & lit & pl).
  eapply ExecF.evtF_mono.
  { eapply (GzRdOpsKNrLeafPfAU.gzread_nr_modeA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA)
      with (g:=g)(p:=p)(lo:=ac_lo F);first [eassumption|rewrite lit;assumption|rewrite lit;left;lia|lia]. }
  intros ms (b3 & b4 & b5 & final & -> & changes & valid & stack & wm). rewrite lit in changes,stack.
  replace (ret_pc (pc 9952)) with (pc 9952) by (apply bv_eq;vm_compute;reflexivity).
  eapply restore_at;try solve [eassumption|auto]. intros x away;apply changes;cbn [outside fst snd] in away;intuition lia.
Qed.
Theorem idle_at request : Op.read_at resv request (fun g=>idle g /\ (request=0 \/ stopped g)).
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src (guard & no_data).
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|wrong].
  2: eapply wrong_mode; eassumption.
  pose proof src as (pos & slot & number & kind & payload & entry & ptr).
  apply (BufferContractAU.implMDA_run37 R _ (fun dx:DS=>((result g,([]:list Z),g),dx))).
  { intros. now apply model_at. }
  unfold arm_regsSAU. assert (again:gz_again g=0) by (destruct guard;congruence).
  destruct (native_frame F FB R d s m c idx e g p 320 ltac:(lia) ok sp block fp mem inv src)
    as (mapping & rep & rh & mi & stk & geo & cover & separ & shbase & blk & gfp & lit & pl).
  unfold result. rewrite (proj2 (Z.eqb_eq _ _) mode).
  assert (route:GzipReadWrapperStatusAU.destination (gz_err g) 0 (gz_have g)=196 -> request=0).
  { destruct no_data as [zero|[bad empty]];[auto|]. unfold GzReadM.gz_serious in bad.
    apply Bool.negb_true_iff in bad. apply Bool.orb_false_iff in bad as [okerr buferr].
    unfold GzipReadWrapperStatusAU.destination. rewrite empty,buferr,okerr;discriminate. }
  eapply ExecF.evtF_mono.
  { eapply Public.native with (L:=mapping)(lo:=ac_lo F)(g:=g);
      first [eassumption|exact (rh mode)|rewrite lit;assumption|rewrite lit;lia]. }
  intros ms (y1 & y3 & final & -> & changes & wm & valid & stack).
  rewrite lit in changes,stack.
  replace (ret_pc (pc 9952)) with (pc 9952) by (apply bv_eq;vm_compute;reflexivity).
  eapply restore_at;try eassumption. unfold Public.answer;destruct ((_ =? _) || (_ =? _))%bool;auto.
Qed.
Theorem zero : Op.zero_read resv idle.
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src guard.
  eapply (idle_at 0);first [eassumption|split;auto].
Qed.
Definition call : Op.call resv idle := Op.file_zero resv idle zero.
Theorem operation d : Op.zero_requests d -> Op.selected d idle -> Op.on_input resv d.
Proof. exact (Op.operation resv idle call d). Qed.
Definition dispatch := GzipReadDriverAU.dispatch resv idle call.
End Site.
