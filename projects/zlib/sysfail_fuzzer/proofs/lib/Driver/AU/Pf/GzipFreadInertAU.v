(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadFinishAU GzipFreadReturnAU GzipFreadOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadCallAU GzipGetcCallerAU GzErrorCallAU GzRdOpsNrLeafPfAU.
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
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Finish := GzipFreadFinishAU.
Module Continuation := GzipFreadReturnAU.
Module Output := GzipFreadOutputAU.
Module Call := GzipFreadCallAU.
Module Native := GzRdOpsNrLeafPfAU.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word).
Variables (idx:N) (e:DslState.handle zobj) (g:gzst) (p:Z) (overflow:bool) (size items:Z).
Local Notation shown n := (if overflow then 0 else n).
Theorem native_frame :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  exists mapping, GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m mapping p g /\
  mem_inv image m /\ stk image m (ac_lo F) (ac_s1 F) /\ Native.nrl_geoA 64 (ac_s1 F) (ac_lo F) /\
  Native.nrl_fpA R 64 (ac_s1 F) /\ p+248<=ac_s1 F-64 /\ shbase_ok image m /\ gz_blkA m p /\ gz_fpA R p /\
  bv_unsigned (wz (ac_s1 F))=ac_s1 F /\ bv_unsigned (wz p)=p.
Proof.
  intros ok sp block fp mem inv src.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & represented).
  destruct (GzErrorCallAU.handle_cells F FB R d s m c idx g p block mem inv (proj1 pos) slot point ptr)
    as (_ & shadow & geom & gzfp & below & _ & _ & stack).
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mem0 & _).
  pose proof ok as (align & low & deep & high & ceil & _ & _ & atop & _).
  pose proof fp as (stack_range & _ & image_range & _). pose proof (@ATOP_lo rc) as floor.
  assert (room:ac_lo F+4096<=ac_s1 F-64) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (lit:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ATOP_MIN in floor;unfold SAU_DS_FRAME in sp;lia).
  assert (pl:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  assert (st:stk image m (ac_lo F) (ac_s1 F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetSA.stk_subGL;[exact stack|unfold SAU_DS_FRAME in sp;lia]).
  assert (geometry:Native.nrl_geoA 64 (ac_s1 F) (ac_lo F)).
  { unfold Native.nrl_geoA. unfold SAU_DS_FRAME in sp. unfold HIGHMEM_LO,ATOP_MIN in *.
    assert (image_hi:AddrAUS.img_hi<17594333495296) by (vm_compute;congruence). Z.div_mod_to_equations;lia. }
  assert (footprint:Native.nrl_fpA R 64 (ac_s1 F)).
  { split;[exact image_range|]. eapply ExecF.rng_sub';[exact stack_range|unfold SAU_DS_FRAME in sp;lia]. }
  eexists;split;[exact (proj1 (proj1 represented))|]. split;[exact mem0|]. split;[exact st|].
  split;[exact geometry|]. split;[exact footprint|]. split;[lia|]. split;[exact shadow|]. split;[exact geom|]. split;[exact gzfp|exact (conj lit pl)].
Qed.
Theorem status_cells mapping :
  GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m mapping p g ->
  rw_cells image m (p+24) [C4 (wz (gz_mode g))] /\ rw_cells image m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells image m (p+76) [C4 (wz (gz_again g))] /\ rw_cells image m p [C4 (wz (gz_have g))] /\ -2^31<=gz_err g<2^31.
Proof.
  intro represented.
  destruct (GzWriteIdlePfAU.gzwi_cellsA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m _ p g represented)
    as (mode_cell & err_cell & blk & ranges & modes).
  pose proof represented as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & _).
  unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells.
  rdk_split_groups cells [1;13;1;8;1;8]%nat.
  pose proof (rdk_ranges_err g ranges) as err_range.
  split;[eassumption|]. split;[eassumption|]. split;[eassumption|]. split;eassumption.
Qed.
Theorem restore_state (mm:word->option byte) a1 a2 a3 a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  ShadowGzipHandle.source d c idx e g p -> frm0 fc -> Call.spills F overflow size items m ->
  munch [(ac_s1 F-64,ac_s1 F)] m mm -> mem_inv image mm -> stk image mm (ac_lo F) (ac_s1 F) -> wmono image m mm ->
  Call.returned F FB sv idx (DslState.h_n e) p overflow size items R d m ((0,[],g),d) s R
    (MS (arm_regsSAU F FB (wz (FB+256)) (pc 0x3a6c) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 0)
      a1 a2 a3 a4 a5 a6 a7 (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (pc 0x3a6c) fc None mm (seg_rom image)).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake inv src frm saved changes mem' stack' writable.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  pose proof ok as (_ & _ & deep & _).
  assert (room:ac_lo F+4096<=ac_s1 F-64) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.arm_minv_stackSA lr hp AI
    ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_cell) ltac:(operation_cell)
    F FB R d s m mm c lo mid sv 64 ok sp block len fp mem frame fake ltac:(lia) room changes writable mem' stack')
    as (memory & frame' & fake' & kept).
  assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
    by (destruct e;cbn in *;subst;reflexivity).
  assert (ident:ShadowGzipHandle.store idx (DslState.h_n e) g d=d).
  { unfold ShadowGzipHandle.store. rewrite entry,<-selected,A_A04_cur.set_nthN_nthN_id4c by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  unfold Call.returned. rewrite ident.
  exists 0,c,mm,fc,fr,(pc 0x3a6c),a1,a2,a3,a4,a5,a6,a7,rresult,rerr,t0,t1,t2,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply FP.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[now exists lo,mid|]. split;[exact fake'|]. split;[exact kept|].
  split;[apply ArmKitPA.mf_reflA;pose proof (vw_cur _ (di_wf _ inv));lia|]. split;[lia|]. split;[exact inv|]. split;[exact point|]. split;[exact ptr|].
  split;[|intros _ impossible;lia]. destruct saved as (count & width & vm). unfold Call.spills.
  assert (keep:forall off w,0<=off -> rw_cells image m (ac_s1 F+off) [C8 w] -> rw_cells image mm (ac_s1 F+off) [C8 w]).
  { intros off w lower cell. eapply rw_cells_transport;[exact cell|exact changes|exact writable|]. cbn [disjoint_from];split;[right;lia|exact I]. }
  split;[intros normal;eapply keep;[lia|exact (count normal)]|]. split;[intros normal;eapply keep;[lia|exact (width normal)]|eapply keep;[lia|exact vm]].
Qed.
End Call.
