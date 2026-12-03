(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA DriverDispatchA DriverRuntimeKitA
   AFpZoneSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.
Section Note.
Context {rc:runConstT}.
Variable rep : mem->DS->list Z->list(AsanCtrl.aptr*Z*Z)->list(AsanCtrl.aptr*Z*Z)->Prop.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (line:list Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
Definition next_cell := U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Definition state d' s' R' m' :=
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\
 MemInvAc rep HP AI G R' d' s' m' next_cell /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\
 presFA AI G (winArmSA F FB) m m' /\ dinv d' /\ mfSA 1 d d' /\ DriverRuntimeKitA.kit m' /\
 munch (Note.noteWA G sp) m m' /\ DeflateNewFrameA.above F m m' /\ d_arena d'=d_arena d.
Definition post r s' R' ms' := exists y5 y6 y7 b0 b1 b2 b3 b4 b5 b6 b7 y28 y29 y30 y31 fr fc' m',
 ms'=MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) fr (ret_pc ra) fc' None m' (seg_rom psegsAS) /\
 frm0 fc' /\ state (snd (r:unit*DS)) s' R' m'.
Lemma collect r s' R' ms' : actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> fpA F R -> MemInvAc rep HP AI G R d s m c -> dinv d -> d_out_bytes d+239<2^63 ->
 dframeA F FB lo mid sv m -> dfkA FB m -> DriverRuntimeKitA.kit m -> zlength line<=239 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R' /\
 Note.note_postA rep HP AI G d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' R' ms' ->
 post r s' R' ms'.
Proof.
 intros ctx top fake len fp inv di room frame fk kit limit
   (grown & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & m' &
    -> & f0 & updated & closed & pres & mu & mono & above).
 pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
 pose proof ctx as (_ & _ & _ & high & ceil & _).
 assert (saved:DeflateNewFrameA.above F m m').
 { intros B cs lb ub cells. eapply A_hinsPfA.rw_cells_agreeA;[exact cells|];intros;apply above;lia. }
 destruct (DeflateNewFrameA.keep F FB R d s m m' c rep lo mid sv ctx top fake len inv frame fk saved pres) as (frame' & fk' & keep).
 assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
 pose proof (vw_cur _ (di_wf _ di)) as bound. assert (nonneg:0<=zlength line) by (unfold zlength;lia).
 assert (di':dinv (snd r)) by (rewrite updated;apply ArmNoteRetSA.dinv_vnoteA;[lia|exact room|exact di]).
 assert (mf:mfSA 1 d (snd r)) by (rewrite updated;apply ArmNoteRetSA.mf_vnoteA;lia).
 assert (kit':DriverRuntimeKitA.kit m').
 { eapply DriverDispatchA.exit_kit_keep;[exact kit|exact pres|]. clear -closed.
   destruct closed as (la & lb & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & global & _);exact global. }
 do 18 eexists. split;[reflexivity|]. split;[exact f0|]. unfold state.
 repeat first [assumption|split;[assumption|]]. rewrite updated. unfold Note.vnote_dA.
 destruct (d_terse d);[reflexivity|]. destruct (_ <? _);reflexivity.
Qed.
End Note.
