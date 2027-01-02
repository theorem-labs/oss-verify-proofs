(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr FP Cells Frame RunConst Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_lines Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a RtCellsHeapA ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ArmFrameKitSA ArmNoteRetSA A_minvA A_vnvDA A_nsiteS AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenScopeAU GzipOpenNoteArgsAU GzipOpenReportAU GzipOpenReportWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_note SU_A36_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module ZN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module V := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvDA.
Module Snp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.
Module RT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Walk := GzipOpenReportWalkAU.
Module Args := GzipOpenNoteArgsAU.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation zeros := [Z_to_bv 8 0;Z_to_bv 8 0].
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr zt zobj).
Section Diagnostic.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (fb:Z) (R:footprint) (P:mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop)
  (d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word) (j:Z) (cl:list cell).
Context (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:B.ablk fb (fb+1024))
  (saves:length sv=13%nat) (indices:j=96 \/ j=100) (size:cells_size cl=16%nat) (slot:LK.arm_slotA P HP AI F fb R d s m c sv (8*j) j cl zeros).
Context (ret:word) (rcw s6 s7 s8 s9 s10 s11:word).
Definition printed line (v:unit*DS) sx Rx ms :=
  let dx:=snd v in exists (mx:mem) cx (fr:bvmap 5 word) (fc:bv 32) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
    ms=MS (arm_regsSAU F fb rcw ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           fr (ret_pc ret) fc None mx (seg_rom psegsAUS) /\
    frm0 fc /\ dx=A_nsiteS.vnote_dA true line d /\ LK.arm_slotA P HP AI F fb Rx dx sx mx cx sv (8*j) j cl zeros /\
    ZN.fpk (ac_L F) R Rx /\ presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m mx /\
    (forall x,ac_s1 F<=x<2^47 -> RT.rd_keep psegsAUS m mx x) /\ mfSA 1 d dx /\ dinv dx.
Lemma call a fmt line args t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  GzipOpenReportAU.framing P -> GzipOpenReportAU.vm_change P ->
  dinv d -> d_out_bytes d+239<2^63 -> frm0 fc ->
  (Snp.astr_ok R m a (removelast fmt) /\ last fmt 1=0 /\ PL.pass1_ok fmt=true) ->
  (forall la lbl,V.aargs_okV R m (Inv.LBa (arm_ctxA F fb) la lbl) [a2;a3;a4;a5;a6;a7] args) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line -> PL.fp_calls (length fmt) fmt args=[] -> 1<=zlength line<=239 -> Forall (fun x=>0<=x<256) line ->
  I.implMDA R (znote psa_so set_so_psa line d) s (printed line)
    (MS (arm_regsSAU F fb rcw ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz a)
      a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros frame vm di room frm fmt_ok arg_ok renders calls len bytes.
  pose proof slot as (fp & mc & _). destruct (ArmFrameKitSA.arm_site_ofSA F fb ok fake) as (site & sm0 & sm3 & _).
  pose proof ok as (alg & floor & depth & bound & top & _). pose proof (@ATOP_lo rc).
  eapply IK.implMDA_mono.
  - unfold arm_regsSAU. eapply (GzipOpenReportAU.call P frame vm (arm_ctxA F fb) R d s m c fmt line args a (ac_s1 F) []).
    all: first [eassumption | solve [rewrite app_nil_r;exact arg_ok] | idtac].
    + cbn [arm_ctxA push_fkA ac_sp]. unfold ARM_STACK_A,A_nsiteS.NOTE_STACK_A,SAU_DS_FRAME in *;lia.
    + change (zlength (@nil word)) with 0. cbn [arm_ctxA push_fkA ac_sp]. unfold SAU_DS_FRAME in *;lia.
    + unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia.
    + cbn [u64s]. apply bytes_at_nil;unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia.
  - intros [[] dx] sx Rx ms (grow & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      fr' & fc' & mx & -> & frm' & updated & mc' & preserved & _ & mono & high).
    cbn [snd] in updated,mc' |- *. pose proof (AFpZoneSAU.fpA_fpk_minvc AI P HP (arm_ctxA F fb) R Rx R d s m c site mc grow fp) as fp'.
    assert (keep:forall x,ac_s1 F<=x<2^47 -> RT.rd_keep psegsAUS m mx x).
    { intros x hx. apply ArmNoteRetSA.rd_keep_eqNR;[apply high;lia|apply mono]. }
    pose proof (GzipOpenScopeAU.keep P P F fb R Rx d dx s sx m mx c _ sv j cl ok stack fake saves indices size slot fp' mc' preserved keep) as local'.
    assert (pc:d_pc d<=d_fe d) by (pose proof (vw_cur _ (di_wf _ di));lia).
    lazymatch type of local' with LK.arm_slotA _ _ _ _ _ _ _ _ _ ?cx _ _ _ _ _ => exists mx,cx,fr',fc',u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6 end.
    split;[reflexivity|]. split;[exact frm'|]. split;[exact updated|]. split;[exact local'|].
    split;[exact grow|]. split;[exact preserved|]. split;[exact keep|]. rewrite updated;split.
    + exact (ArmNoteRetSA.mf_vnoteA line d (proj2 len) ltac:(lia) pc).
    + exact (ArmNoteRetSA.dinv_vnoteA line d ltac:(lia) room di).
Qed.
Lemma arguments mode :
  fb mod 64=0 -> zlength mode+1<=8 -> Forall (fun x=>0<x<256) mode ->
  bytes_at psegsAUS m (fb+8*j) (map (Z_to_bv 8) mode++[Z_to_bv 8 0]) ->
  (forall lb,In (B.mkABlock (B.ABFake SAU_DS_FKC) fb 1024) lb -> V.astr_okV R m lb (fb+8*j) mode) /\
  Snp.astr_ok R m Walk.path_message (removelast SU_A35_note.ZF_gz_open35) /\
  Snp.astr_ok R m Walk.fd_message (removelast SU_A36_note.ZF_gz_dopen36).
Proof.
  intros alg limit chars bytes. pose proof slot as (fp & mc & _).
  destruct (LK.arm_slot_cellsA P HP AI _ _ _ _ _ _ _ _ _ _ _ _ slot) as (_ & _ & mi & gs & _).
  split;[|exact (Args.formats F R m fp mi (proj1 gs))].
  destruct mc as (la & lbl & err & _ & _ & _ & _ & _ & heap & _).
  destruct (GzipOpenScopeAU.regions P F fb R d s m c sv j cl indices size slot) as ((body & locals) & zero & wr).
  eapply (Args.mode F fb R _ m _ j mode body);first [eassumption|apply in_or_app;right;now left].
Qed.
Lemma pathname mode plen success fds t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc :
  GzipOpenReportAU.framing P -> GzipOpenReportAU.vm_change P -> dinv d -> d_out_bytes d+239<2^63 -> frm0 fc ->
  fb mod 64=0 -> zlength mode+1<=8 -> Forall (fun x=>0<x<256) mode ->
  bytes_at psegsAUS m (fb+8*j) (map (Z_to_bv 8) mode++[Z_to_bv 8 0]) -> 0<=plen<2^64 -> -2^31<=success<2^31 -> -2^31<=fds<2^31 ->
  I.implMDA R (znote psa_so set_so_psa (SU_A35_note.go35_line mode plen success fds) d) s (printed (SU_A35_note.go35_line mode plen success fds))
    (MS (arm_regsSAU F fb rcw ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz Walk.path_message)
      (wz (fb+8*j)) (wz plen) (wz success) (wz fds) a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros frame vm di room frm align len chars bytes low middle high.
  destruct (arguments mode align len chars bytes) as (string & path_fmt & fd_fmt).
  pose proof (B.ablk_lin _ _ fake) as (_ & positive & _ & top).
  eapply (call Walk.path_message SU_A35_note.ZF_gz_open35 _ (SU_A35_note.go35_args mode plen success fds));first [eassumption|idtac].
  - split;[exact path_fmt|];split;vm_compute;reflexivity.
  - apply Args.pathname;first [eassumption|lia].
  - apply SU_A35_note.go35_renders_args;first [eassumption|lia].
  - apply SU_A35_note.go35_fp_calls_args.
  - apply SU_A35_note.go35_line_len;lia.
  - apply SU_A35_note.go35_line_bytes;rewrite Forall_forall in chars |- *;intros x member;specialize (chars x member);lia.
Qed.
Lemma descriptor src fd mode success t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc :
  GzipOpenReportAU.framing P -> GzipOpenReportAU.vm_change P -> dinv d -> d_out_bytes d+239<2^63 -> frm0 fc ->
  fb mod 64=0 -> zlength mode+1<=8 -> Forall (fun x=>0<x<256) mode ->
  bytes_at psegsAUS m (fb+8*j) (map (Z_to_bv 8) mode++[Z_to_bv 8 0]) -> (src<4)%N -> -2^31<=fd<2^31 -> -2^31<=success<2^31 ->
  I.implMDA R (znote psa_so set_so_psa (SU_A36_note.gd36_line src fd mode success) d) s (printed (SU_A36_note.gd36_line src fd mode success))
    (MS (arm_regsSAU F fb rcw ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz Walk.fd_message)
      (wz (Z.of_N src)) (wz fd) (wz (fb+8*j)) (wz success) a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros frame vm di room frm align len chars bytes low middle high.
  destruct (arguments mode align len chars bytes) as (string & path_fmt & fd_fmt).
  pose proof (B.ablk_lin _ _ fake) as (_ & positive & _ & top).
  eapply (call Walk.fd_message SU_A36_note.ZF_gz_dopen36 _ (SU_A36_note.gd36_args src fd mode success));first [eassumption|idtac].
  - split;[exact fd_fmt|];split;vm_compute;reflexivity.
  - apply Args.descriptor;first [eassumption|lia].
  - apply SU_A36_note.gd36_renders_args;first [eassumption|lia].
  - apply SU_A36_note.gd36_fp_calls_args.
  - apply SU_A36_note.gd36_line_len;lia.
  - apply SU_A36_note.gd36_line_bytes;rewrite Forall_forall in chars |- *;intros x member;specialize (chars x member);lia.
Qed.
End Diagnostic.
