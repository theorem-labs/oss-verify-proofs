(*                      (claims                                ,              ; assigned by              ): the DU (UBSan) twin
   of       's D17b/DP/Tr2/Pf/ArmI/SitesP.v (r2t sp1, d85c0397): the DEFLATE-side and shared sites at the CONCRETE UBSan instance
   (ArmI/InstU 444f3aca), for the leaves ARM05_U / ARM06_U / ARM07_U / ARM26_U (and any DU leaf that needs them). Each is the
   published DU site proof applied at librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp / hpP, every premise closed
   by exact, one tactic per goal in the site's Section order (orders from the private listing src/ArmI/Lst_U.v). Two premises are
   entry-point CONTRACTS that are not proved yet; they are Section hypotheses here, typed exactly as the DU sites state them and
   named as the plain twin's (ZContractsU r3,            ZD2_U is its lemma of that name; deflateInit2_stmtU is the field
   zd_init2 of its ZD_U : ZdStmtDU.zd_libDU srep_def trep):
     ZD2_U      : ZdStmt2DU.zd_lib2DU ZdRepU.srep_def ZtRepU.trep   (deflateTune / deflateGetDictionary / deflateSetDictionary)
     ZD_INIT2_U : ZdStmtDU.deflateInit2_stmtU ZdRepU.srep_def        (deflateInit2_siteF, under want_def_tail / want_def_site)
   Once ZContractsU proves them, every lemma here closes by ZContractsU.ZD2_U and (ZdStmtDU.zd_init2 _ _ ZContractsU.ZD_U).
   Closed here with no hypothesis: the keep site (route K, du/keep_siteO_stmt_r2H_proof.keep_siteO_stmt_r2_of_H over the
   generic du keep proof at librepPH .. HA), the checksum call site (du/CkCallDP_r2_proof with ZContractsU.CK_U, proved by
   CkLibDU.ck_libDU_all), LR_PSD (du/LibRepBud_r2_proof with srep_def_r4z_U below, LibRepNoWin13.srep_def_rdi_U and
   ZdRdiProjU.byx_U), the stage site.
   srep_def_r4z_U: the UBSan form of 11-15 / r2 plain D17b/DP/Zd/ZdBudLiftP.srep_def_r4z_P (the discharge of LibRepBud's
   SREP_DEF_R4Z_P;      a small projection with no built r2 UBSan twin), read off ZdRepU.srep_def_hz and ZContractsU.SREP_DEF_ZS. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdRdiProjU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZRepU ZdKillP ZiKillP ZdStmtDU ZdStmt2DU ZContractsU LibRepNoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require deflateInit2_siteF_r2 deflateInit2_siteF_r2_proof
  want_def_tail_stmtO_r2 want_def_tail_stmtO_r2_proof want_def_site_stmtO_r2 want_def_site_stmtO_r2_proof
  deflateTune_siteO_r2 deflateTune_siteO_r2_proof deflateGetDictionary_siteO_r2 deflateGetDictionary_siteO_r2_proof
  deflateSetDictionary_siteO_r2 deflateSetDictionary_siteO_r2_proof stage_siteP_stmt_r2 stage_siteP_stmt_r2_proof
  PendRep_r2 PendRep_r2_proof note_siteG_r2_proof new_stream_siteA_r2_proof keep_siteO_stmt_r2 keep_siteO_stmt_r2_proof
  keep_siteO_stmt_r2H_proof KILL_DEF_r2 KILL_INF_r2 KILL_DEF_r2H_proof KILL_INF_r2H_proof CkCallDP_r2 CkCallDP_r2_proof
  LibRepBud_r2 LibRepBud_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SDU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.
#[local] Abbreviation TRU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.
#[local] Abbreviation LIBU := (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp).
#[local] Abbreviation I_sdf := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_frame.
#[local] Abbreviation I_sif := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_frame.
#[local] Abbreviation I_sdm := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_map.
#[local] Abbreviation I_sim := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_map.
#[local] Abbreviation I_tf := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_frame.
#[local] Abbreviation I_tfp := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_fp.
#[local] Abbreviation I_ta := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_arena.
#[local] Abbreviation FREE := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof.
#[local] Abbreviation MALLOC := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec.
#[local] Abbreviation TW := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof.

(** the ten instance laws (InstU) and FREE, for the premises of LibRepP's lifts and of the kill laws at librepPH .. HA *)
Local Ltac lawsU := first
  [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_fp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_cells
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_begin
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_t
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].

(** the def stream's law at the concrete UBSan representation (the discharge of LibRepBud's SREP_DEF_R4Z_P): the four rdi_r4
    groups (dsk_ranges4 / dsk_legal / dsk_sym of ZdRepU.srep_def_hz) and the ranges of total_in, total_out and data_type
    (the stream's zsrep, ZContractsU.SREP_DEF_ZS) *)
Lemma srep_def_r4z_U : forall m L HA pv z ds, SDU m L HA pv z ds ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
  /\ -2^31 <= zs_data_type z < 2^31.
Proof.
  intros m L HA pv z ds SD.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_DEF_ZS m L HA pv z ds SD) as [S ZS].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZRepU.zsrep, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def_hz in SD.
  destruct SD as (ds' & _ & _ & R4 & LEG & SYM & _).
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiStmtU.rdi_r4;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.dsk_ranges4, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.dsk_legal,
                 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.dsk_sym in *; tauto|].
  split; [exact TI|]. split; [exact TO|]. exact DT.
Qed.

Section SitesU.
  Context {rc : runConstT}.
  Hypothesis ZD2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.zd_lib2DU SDU TRU.
  Hypothesis ZD_INIT2_U : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.deflateInit2_stmtU SDU.

  Lemma sU_dinit2 : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteF_r2.deflateInit2_siteF_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteF_r2_proof.deflateInit2_siteF_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact I_ta | exact ZD_INIT2_U
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].
  Qed.

  Lemma sU_hput : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2.hput_siteL_stmt_r2 LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof.
    all: [> exact L1 | exact L12 | exact L13 ].
  Qed.

  Lemma sU_wdtail : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_tail_stmtO_r2.want_def_tail_stmtO_r2_stmt LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_tail_stmtO_r2_proof.want_def_tail_stmtO_r2_proof.
    all: [> exact L1 | exact L3 | exact TW | exact sU_dinit2
         | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof | exact sU_hput ].
  Qed.

  Lemma sU_wdsite : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_site_stmtO_r2_proof.want_def_site_stmtO_r2_proof.
    all: [> exact L1 | exact L3 | exact L5 | exact L11 | exact L9 | exact L14 | exact MALLOC | exact TW | exact sU_wdtail
         | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2_proof.new_stream_siteA_r2_proof ].
  Qed.

  Lemma sU_tune : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateTune_siteO_r2.deflateTune_siteO_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateTune_siteO_r2_proof.deflateTune_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact ZD2_U ].
  Qed.

  Lemma sU_dgd : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateGetDictionary_siteO_r2.deflateGetDictionary_siteO_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateGetDictionary_siteO_r2_proof.deflateGetDictionary_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_tf | exact I_tfp | exact ZD2_U ].
  Qed.

  Lemma sU_dsd : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateSetDictionary_siteO_r2.deflateSetDictionary_siteO_r2_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateSetDictionary_siteO_r2_proof.deflateSetDictionary_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_DEF_ZS | exact ZD2_U ].
  Qed.

  Lemma sU_stage : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_siteP_stmt_r2.stage_siteP_stmt LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_siteP_stmt_r2_proof.stage_siteP_stmt_r2_proof.
    all: [> exact L1 | exact L3 | exact L10 | exact L11 | exact L12 ].
  Qed.

  (** route K: the generic du keep proof at every fixed header map, lifted to librepP *)
  Lemma sU_keep : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_siteO_stmt_r2.keep_siteO_stmt_r2_stmt LIBU hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_siteO_stmt_r2H_proof.keep_siteO_stmt_r2_of_H. intros HA.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.KILL_DEF_r2H_proof.KILL_DEF_r2H_proof rc) as KD.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.KILL_INF_r2H_proof.KILL_INF_r2H_proof rc) as KI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.KILL_DEF_r2.KILL_DEF_r2_stmt in KD.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.KILL_INF_r2.KILL_INF_r2_stmt in KI.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_siteO_stmt_r2_proof.keep_siteO_stmt_r2_proof.
    all: [> eapply lrH_frame; lawsU | eapply lrH_vm; lawsU | eapply lrH_clear; lawsU | eapply lrH_file; lawsU
         | eapply lrH_kinds; lawsU | eapply lrH_zstrm; lawsU | exact L13 | exact L12 | eapply KD; lawsU | eapply KI; lawsU
         | eapply lrH_arena; lawsU | eapply lrH_bytes; lawsU | exact MALLOC ].
  Qed.

  (** the stream-facts law LR_PSD (du/LibRepBud_r2_proof) at the instance *)
  Lemma sU_psd : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepBud_r2.LR_PSD_stmt LIBU hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepBud_r2_proof.LR_PSD_r2_proof.
    all: [> exact srep_def_r4z_U | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.LibRepNoWin13.srep_def_rdi_U
         | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiProjU.byx_U ].
  Qed.

  (** the checksum call site (du/CkCallDP_r2_proof) with the PROVED checksum record ZContractsU.CK_U *)
  Lemma sU_ck : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.CkCallDP_r2.ck_callDP_r2.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.CkCallDP_r2_proof.CkCallDP_r2_proof.
    all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.CK_U ].
  Qed.
End SitesU.
