(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Note.
  Context {rc : runConstT}.
  Definition format_ok a fmt := (LiteralDataAU.literal_check a (removelast fmt) && (last fmt 1 =? 0) && OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteA.PL.pass1_ok fmt)%bool = true.
  Definition note_post (after : DS -> Prop) F FB RNG (d:DS) (s:PStateA) m (sv:list word) (ret:Z)
      (rcw s6 s7 s8 s9 s10 s11:word) (d':DS) (s':PStateA) RNG' ms' :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG' /\
    exists (a0:word) (fc':bv 32) (m':mem) (c':vmc),
      BufferContractAU.ret37 F FB rcw ret a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ fpA F RNG' /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG' d' s' m' c'
      /\ (exists ll mid,dframeA F FB ll mid sv m') /\ dfkA FB m'
      /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ mfSA 1 d d' /\ after d' /\ munch (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) m m' /\ wmono psegsAUS m m' /\ (forall a, ac_s1 F<=a<2^64 -> m' (Mem.wa a)=m (Mem.wa a)).
  Definition post F FB RNG (d:DS) (s:PStateA) m (sv:list word) (ret:Z)
      (rcw s6 s7 s8 s9 s10 s11:word) (d':DS) (s':PStateA) RNG' ms' :=
    note_post dinv F FB RNG d s m sv ret rcw s6 s7 s8 s9 s10 s11 d' s' RNG' ms'.
  Lemma note_any F FB RNG (d:DS) (s:PStateA) m c (sv:list word) (ret a:Z) (fmt line:list Z) (args:list parg)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m -> d_pc d<=d_fe d ->
    d_out_bytes d+239<2^63 -> frm0 fc -> format_ok a fmt ->
    A_nsiteS.args_staticA [a2;a3;a4;a5;a6;a7] args ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line -> fp_calls (length fmt) fmt args=[] ->
    1<=zlength line<=239 -> Forall (fun ch=>0<=ch<256) line ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (znote psa_so set_so_psa line d) s
      (fun x s' RNG' ms'=>note_post (fun e=>dinv d -> dinv e) F FB RNG d s m sv ret rcw s6 s7 s8 s9 s10 s11 (snd x) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz a)
        a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RPC AOK ESP BK LSV FPA MC (lo & mid & DF) DK PCD OB FRM FMT ARGS REN FPC LL BY.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      eapply (DriverAstrCallsAU.literal (arm_ctxA F FB) RNG d s m c fmt line args a (ac_s1 F) []).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp].
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *. lia.
      - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia.
      - clear - A32 ESP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
      - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - apply Bool.andb_true_iff in FMT as (HN & PASS). apply Bool.andb_true_iff in HN as (ROW & NUL).
        apply Z.eqb_eq in NUL. split; [|exact (conj NUL PASS)].
        eapply LiteralDataAU.literal_checked; [exact ROW| | |].
        + destruct MC as (la & lb & er & MM). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MM. tauto.
        + destruct MC as (la & lb & er & MM). apply (fun H : glob_shzSAU m => proj1 H). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MM. tauto.
        + exact (proj1 (proj2 (proj2 (proj2 FPA)))).
      - exact ARGS.
      - exact REN.
      - exact FPC.
      - exact LL.
      - exact BY.
      - exact OB.
      - exact FRM. }
    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    assert (written : munch (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) m (ms_mem ms')
                      /\ wmono psegsAUS m (ms_mem ms') /\ (forall a, ac_s1 F<=a<2^64 -> (ms_mem ms') (Mem.wa a)=m (Mem.wa a))).
    { destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
        fr & fc' & mx & -> & _ & _ & _ & _ & writes & mono & real_stack). exact (conj writes (conj mono real_stack)). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.arm_note_retSA librep hp AI) as NR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetStmtSA.arm_note_ret_stmtSA in NR.
    destruct (NR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK ESP BK FPA FPK LSV DF DK PO)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
          & EMS & FRM' & ED & MC' & DF' & DK' & PR' & FPA').
    cbn [fst snd] in ED, MC' |- *.
    rewrite RPC in EMS. unfold note_post. split;[exact FPK|]. exists b0,fc',m'. eexists. split.
    { unfold BufferContractAU.ret37. exists (wz ret),u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,FR'. exact EMS. }
    split;[exact FRM'|]. split;[exact FPA'|]. split;[exact MC'|]. split;[exists lo,mid;exact DF'|]. split;[exact DK'|]. split;[exact PR'|].
    rewrite ED. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA _ d (proj2 LL) ltac:(lia) PCD).
    - split;[intro DI;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA;[lia|exact OB|exact DI]|now rewrite EMS in written].
  Qed.
  Lemma note F FB RNG (d:DS) (s:PStateA) m c (sv:list word) (ret a:Z) (fmt line:list Z) (args:list parg)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
    d_out_bytes d+239<2^63 -> frm0 fc -> format_ok a fmt ->
    A_nsiteS.args_staticA [a2;a3;a4;a5;a6;a7] args ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line -> fp_calls (length fmt) fmt args=[] ->
    1<=zlength line<=239 -> Forall (fun ch=>0<=ch<256) line ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (znote psa_so set_so_psa line d) s
      (fun x s' RNG' ms'=>post F FB RNG d s m sv ret rcw s6 s7 s8 s9 s10 s11 (snd x) s' RNG' ms')
      (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz a)
        a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RPC OK ESP BK LEN FP MC DF DK DI PC OB FRM FMT ARG REND FPC LL BY.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply note_any; eassumption. }
    cbv beta. intros [u d'] s' R' ms' (K & v & ff & mm & cc & RET & FRM' & FP' & MC' & DF' & DK' & PR & MF & INV & written).
    split;[exact K|]. exists v,ff,mm,cc. split;[exact RET|]. split;[exact FRM'|]. split;[exact FP'|].
    split;[exact MC'|]. split;[exact DF'|]. split;[exact DK'|]. split;[exact PR|]. exact (conj MF (conj (INV DI) written)).
  Qed.
End Note.
