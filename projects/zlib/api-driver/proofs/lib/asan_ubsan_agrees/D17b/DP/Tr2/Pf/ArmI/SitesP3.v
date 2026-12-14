(*                       (claim                                    ;        team                     ,               r9): the
   INFLATE-side DP sites at the CONCRETE plain instance (          ), for the leaves ARM18_P / ARM20_P / ARM24_P; the plain twin
   of          's ArmI/SitesU3 (4bf48b88). A third file, so       's ArmI/SitesP (d85c0397) and SitesP2 (c4e290e5) are
   unchanged (both imported). Each lemma is the published DP site proof (     ) eapplied at librepP ZdRepP.srep_def
   ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp / hpP, its premises closed from a small pool of the instance laws (InstP, ZdLawsP,
   ZiLawsP, Tr2/Sp/ZtLawsPfP, the kill x forms with FREE, MALLOC), the form of SitesP2:
     sP3_iinit2 (inflateInit2_siteF_r2_proof), sP3_witail (want_inf_tail_stmtO_r2_proof over sP3_iinit2 and SitesP.sP_hput),
     sP3_wisite (want_inf_site_stmtO_r2_proof), sP3_infhdr (infhdr_siteO_r2_proof), sP3_cicnt / sP3_ci4cells / sP3_ci4frame
     (LibRepCurInf_r2_proof; cicnt's one law SREP_INF_CNT_P is read off ZiLawsP.srep_inf_zs_ok's zsrep), sP3_inflate (inflate_siteP_r2_proof over sP3_cicnt), sP3_keepci (keep_cur_infO_stmt_r2_proof),
     sP3_infmsg (LibRepMsg_r2_proof), sP3_rih (LibRepRih_r2_proof with its rih_cells_of_trep), sP3_lblrel / sP3_winget /
     sP3_winset (LibRepWin_r2_proof).
   Section hypotheses = the OPEN inflate entry-point contracts, typed exactly as the DP sites state them, named after
   ZContractsP's lemma (      's convention,                                           ):
     ZI_INIT2_P : ZiStmtDP.inflateInit2_stmtP ZiRepP.srep_inf                             (ZContractsP.ZI_INIT2_P; inflateInit2_siteF)
     ZI_GH_P    : ZiStmt2DP.inflateGetHeader_stmtP ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp  (infhdr_siteO; the _P twin of
                  SitesU3's ZI_GH_U: ZContractsP r4 has only ZI_GH_P2, ZiGhP's weaker P2 form)
     ZI_INFL_P  : ZiStmt2DP.inflate_stmtP ZiRepP.srep_inf ZtHrepP.hrep ZtHrepP.hfp          (ZContractsP.ZI_INFL_P; inflate_siteP)
   Every other lemma has no hypothesis. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_free_spec RF_malloc_spec ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZtHrepP ZtLawsPfP ZdKillP ZiKillP ZiStmtDP ZiStmt2DP
  A_keepcurO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_inf_site_stmtO_r2 want_inf_site_stmtO_r2_proof
  want_inf_tail_stmtO_r2 want_inf_tail_stmtO_r2_proof inflateInit2_siteF_r2 inflateInit2_siteF_r2_proof infhdr_siteO_r2
  infhdr_siteO_r2_proof inflate_siteP_r2 inflate_siteP_r2_proof keep_cur_infO_stmt_r2 keep_cur_infO_stmt_r2_proof
  LibRepCurInf_r2 LibRepCurInf_r2_proof LibRepMsg_r2 LibRepMsg_r2_proof LibRepRih_r2 LibRepRih_r2_proof LibRepWin_r2
  LibRepWin_r2_proof note_siteG_r2_proof zalloc_siteA_r2_proof zinl_close2O_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP SitesP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SitesP3 () := KReplay.lz_vm "##FlC<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP3Tr25SitesKinflateInit2_siteF_r2_proof!sB?C;!tQb2Zd6ZdRepP8srep_de!szgi6Zi!sz,inf!vIh2Sp6ZtRepP4trep!szr3tfpC=!sygPf4ArmI5InstPDinstP_!v{'_frame!t6~!w7&!t6|B!uF2map!t4~!uD'!t4y@!t4%trep!vN|=!t2/!u;~!u;$arena!{~k7ZdKillP=kill!xZ$P_okC:!t+b<RF_free_spec@r!s1+!#5#%!u3li!u3-in!u3&!#7XlLwant!t#$site_stmtO!#7='!sC@!v`d>RF_malloc!vW$<r!s3-!#7cdPf:F_vfprintf=towrite!u0&>!z|n7!ve$P3!s-':sP3_witail!wmnEz!v:&iteA!wI+!s<9!vZd3Tr27LibRepP7librepP!x\a7DslSpec!s|'3hpP!v<pinl_close2!z_,!s<9!#@|nkeep_cur_infO!|,$!#@|+!sB>!#@|f7ZdLawsP?!#:`'cur_ok!#A+f7Zi!t&-in!t&n!u-+E!u-0frame!u4rE!u40!t0'".
Open Scope Z_scope.

#[local] Abbreviation SIP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf.
#[local] Abbreviation LIBP := (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp).
#[local] Abbreviation I_sdf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame.
#[local] Abbreviation I_sif := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame.
#[local] Abbreviation I_sdm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map.
#[local] Abbreviation I_sim := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map.
#[local] Abbreviation I_tf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame.
#[local] Abbreviation I_tfp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp.
#[local] Abbreviation I_ta := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_arena.
#[local] Abbreviation FREE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof.
#[local] Abbreviation MALLOC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec.
#[local] Abbreviation TW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof.
#[local] Abbreviation HRP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hrep.
#[local] Abbreviation HFP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hfp.

(** the small pool: one exact per law the site proofs here take (each matches one goal shape) *)
Local Ltac pool := first
  [ exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact I_ta
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_cur_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_cur_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_cur_frame_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_cur_frame_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_zs_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_msg_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_HA_at_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_HA_at_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_HA_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtLawsPfP.trep_win_get_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtLawsPfP.trep_win_set_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtLawsPfP.trep_win_tfp_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepRih_r2_proof.rih_cells_of_trep
  | exact MALLOC | exact TW
  | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
  | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof
  | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.SitesP.sP_hput
  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].

(** the instance laws of librepP (InstP.instP_lib_laws), for the LibRepP-field premises (LR_FRAME, LR_VM, ...) *)
Local Ltac lpool := let LL := fresh "LL" in
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL;
  destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15];
  first [ exact L1 | exact L2 | exact L3 | exact L4 | exact L5 | exact L8 | exact L9 | exact L10 | exact L11 | exact L12
        | exact L13 | exact L14 | exact L15 ].

Section SitesP3.
  Context {rc : runConstT}.
  Hypothesis ZI_INIT2_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP.inflateInit2_stmtP SIP.
  Hypothesis ZI_GH_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateGetHeader_stmtP SIP HRP HFP.
  Hypothesis ZI_INFL_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflate_stmtP SIP HRP HFP.

  Lemma sP3_iinit2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflateInit2_siteF_r2.inflateInit2_siteF_r2_stmt LIBP hpP.
  Proof.
    ltac2:(KReplay.run1z (kr_t_SitesP3 ()) [] "##%Dp%1g0000p,2rcg0023S10g003GS11g004[S12g005oS13g007BS14g008jS15g00:RS16g00<8S17g00=^S18g00?BS19g00@cp,:ZI_INIT2_Pg00BG!t:$Q11Q12Q13Q15Q17Q18Q!sW$CeS1:!sH$O1O9g00ED!sV&0!sV'4Q16!sV%Q!sQ-O?o").
Qed.

  Lemma sP3_witail : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_tail_stmtO_r2.want_inf_tail_stmtO_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_tail_stmtO_r2_proof.want_inf_tail_stmtO_r2_proof.
    all: first [ exact sP3_iinit2 | pool | lpool ].
  Qed.

  Lemma sP3_wisite : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_site_stmtO_r2.want_inf_site_stmtO_r2_stmt LIBP hpP.
  Proof.
    ltac2:(KReplay.run1z (kr_t_SitesP3 ()) [] "##$^p%1g00Fbp,2rcg0023S10g003GS11g004[S12g005oS13g007Bg008jg00=^g00?Bg00Hg!sd$O1g00JDg00Kag00MI!sz'O@Q10Q11Q12Q13O4g00PUO3g00Q!s`-@cO?o").
Qed.

  Lemma sP3_infhdr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.infhdr_siteO_r2.infhdr_siteO_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.infhdr_siteO_r2_proof.infhdr_siteO_r2_proof.
    all: first [ exact ZI_GH_P | pool ].
  Qed.

  Lemma sP3_cicnt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurInf_r2_proof.LibRepCur_inf_cnt_r2_ok.
    (* SREP_INF_CNT_P (11-15 P_infpushO l.1008) at ZiRepP.srep_inf: the four count cells and ranges of the z_stream, read off
       ZiLawsP.srep_inf_zs_ok's zsrep (the form of ZiLawsP.srep_inf_tin_ok); no lemma of       states it *)
    intros m L HA pv z st X.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_zs_ok m L HA pv z st X) as (S & ZS).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepP.zsrep, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepP.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & C5 & C6 & C7 & C8 & _ & _ & R1 & R2 & R3 & R4 & _).
    exact (conj C5 (conj C6 (conj C7 (conj C8 (conj R1 (conj R2 (conj R3 R4))))))).
  Qed.

  Lemma sP3_ci4cells : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_cells_r2_ok.
    all: pool.
  Qed.

  Lemma sP3_ci4frame : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_frame_r2_ok.
    all: pool.
  Qed.

  Lemma sP3_inflate : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflate_siteP_r2.inflate_siteP_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflate_siteP_r2_proof.inflate_siteP_r2_proof.
    all: first [ exact ZI_INFL_P | exact sP3_cicnt | pool ].
  Qed.

  Lemma sP3_keepci : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_cur_infO_stmt_r2.keep_cur_infO_stmt_r2_stmt LIBP hpP.
  Proof.
    ltac2:(KReplay.run1z (kr_t_SitesP3 ()) [] "##%Wp%1g00S^p,2rcg0023S10g003GS11g004[S12g005oS13g007BS14g008jS15g00:RS16g00<8S17g00=^S18g00?BS19g00@cg00Uag00W=g00XYg00Z;g00Hg!tA$O1g00BG!s2$Q11Q12Q13Q15Q17Q18Q!sj$CeS1:!sT&O9g00ED!sV&0!sV'4Q16!sV%Q!sQ-OCo").
Qed.

  Lemma sP3_infmsg : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepMsg_r2.LR_INF_MSG_stmt LIBP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok.
    all: pool.
  Qed.

  Lemma sP3_rih : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepRih_r2.LR_RIH_stmt LIBP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepRih_r2_proof.LR_RIH_ok.
    all: pool.
  Qed.

  Lemma sP3_lblrel : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2.LR_LBL_REL_stmt LIBP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2_proof.LR_LBL_REL_ok.
    all: pool.
  Qed.

  Lemma sP3_winget : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2.LR_WIN_GET_stmt LIBP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2_proof.LR_WIN_GET_ok.
    all: pool.
  Qed.

  Lemma sP3_winset : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2.LR_WIN_SET_stmt LIBP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepWin_r2_proof.LR_WIN_SET_ok.
    all: pool.
  Qed.
End SitesP3.
