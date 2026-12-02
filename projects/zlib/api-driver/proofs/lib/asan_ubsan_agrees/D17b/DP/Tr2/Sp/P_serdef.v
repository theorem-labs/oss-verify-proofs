(*                      (                          ;                     ; api r2          PLAIN, lps         ):
   D17b/DP/Tr2/Sp/P_serdef.v = the PLAIN serializer kind K_DEF, the arm_machP field am_ser_def (Tr2/ArmStmtP l.410), at the r2
   public-only dsl_serialize. Port of           's sr7 glue D17b/DP/Sp/P_serdef.v (        , never compiled) to the Tr2
   vocabulary, in the form agreed with               /           (      ) = the plain twin of              's DU header
   SerKindsU v2 (1377896f) ser_def_U_body:
     at Tr2/LibRepP's librepP / hpP over its Variables srep_def srep_inf trep tfp; premises: LibRepP's six frame laws
     (srep_laws), the narrow read laws SREP_DEF_ZS (the z_stream's own fields: r2 reads nothing behind strm->state) and
     srep_def_rdi (        's Tr2/Sp/LibRepNoWin13 l.35: carries zd2_getdict's no-patch-13 premise through
     ZdNoGuardU.rdi_win13_false), then the zlib contracts zd_libDP (zd_pending, zd_bound) and zd_lib2DP (zd2_getdict);
     the stream: ser_def_streamf over ZSerPub.ser_def_pub (        ) with the header the state's gzhead names.
   The walk: the head D17b/DP/Tr2/Sp/P_serkd1.pkd_s1 (dsl_serialize entry .. + 0x31c,         ) and the tail
   D17b/DP/Tr2/Sp/P_serkdT.pkd_tail (deflatePending, deflateBound, deflateGetDictionary, the window or -1, the epilogue);
   the close:              's Tr2/Sp/A_closeSerP (c794e72a) minvc_close_serP / presP_ser_close. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
Import -(notations) DslState.   (* h_empty, handles, ser_u64 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP SerWinP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_serraw.   (* pscells: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT P_serkd1 P_serkdT A_closeSerP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the K_DEF model stream over the public-only serializer (SerKindsU v2 l.117's text on P) *)
Definition ZSDp (t : DslZlib.zt) (n : Z) (z : zstrm) (ds : deflate_state) : list Z :=
  ZSerPub.ser_def_pub n z ds (hd_lookup (zt_heads t) (ds_gzhead ds)).

Section SerDefP.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  (** LibRepP's frame laws (SerKindsU v2's srep_laws, word for word on P) *)
  Definition srep_lawsP : Prop :=
    (forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
        (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds)
    /\ (forall m m' L HA pv z st, srep_inf m L HA pv z st ->
        (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st)
    /\ (forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
        (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds)
    /\ (forall m L L' HA pv z st, srep_inf m L HA pv z st ->
        (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st)
    /\ (forall m m' t LA HA, trep m t LA HA ->
        (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA)
    /\ (forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a).

  (** the statement: SerKindsU v2's ser_def_U_body on P *)
  Definition ser_def_P_body : Prop :=
    srep_lawsP ->
    (forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepP.zsrep m pv S z) ->   (* SREP_DEF_ZS *)
    (forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z) ->      (* srep_def_rdi *)
    zd_libDP srep_def trep -> zd_lib2DP srep_def trep ->
    ser_stmtP (librepP srep_def srep_inf trep tfp) hpP K_DEF (ser_def_streamf ZSDp).

  Section Proof.
    Hypothesis LAWS : srep_lawsP.
    Hypothesis SREP_DEF_ZS : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepP.zsrep m pv S z.
    Hypothesis SREP_DEF_RDI : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
    Hypothesis ZD : zd_libDP srep_def trep.
    Hypothesis ZD2 : zd_lib2DP srep_def trep.
    #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

    Let srep_def_frame := proj1 LAWS.
    Let srep_inf_frame := proj1 (proj2 LAWS).
    Let trep_frame := proj1 (proj2 (proj2 (proj2 (proj2 LAWS)))).
    Let trep_fp := proj2 (proj2 (proj2 (proj2 (proj2 LAWS)))).

    (** the relation's statics frame law over dsl.c's 88-byte block (LibRepP.lr_frame_s_ok at these Variables) *)
    Lemma lr_frame_s_sdP : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> LIB m' d ps LA LBL.
    Proof.
      intros m m' d ps LA LBL LR FR AB.
      eapply lr_frame_s_ok; [exact srep_def_frame| exact srep_inf_frame| exact trep_frame| exact trep_fp| exact LR| exact FR| exact AB].
    Qed.

    Theorem ser_def_P : @ser_stmtP rc LIB hpP K_DEF (ser_def_streamf ZSDp).
    Proof.
      intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
             AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
      assert (OD : exists z ds, o = ZO_def z ds /\ stream = ZSDp (d_t d) n z ds).
      { destruct o as [bs|bs|z ds|z st]; cbn in SF; try discriminate SF.
        injection SF as <-. exists z, ds. auto. }
      destruct OD as (z & ds & -> & ->).
      pose proof MC as (LA & LBL & errv & V & REL & WF & PCS & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
      pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      unfold P_TR_FRAME, ARM_STACK_P in *.
      assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
      (* the slot: its handle, its representation, its arena block *)
      set (e := nthN i (d_h d) h_empty) in *.
      assert (INE : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
      assert (NR : 0 <= n < 2^64)
        by (pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & X); rewrite NTH in X; exact X).
      destruct LR as (HA & LRX).
      pose proof (lux_trep LRX) as TR.
      pose proof (lux_ztinv srep_def srep_inf trep tfp m d (pws c) LA LBL HA LRX) as ZTI.
      destruct ZTI as (_ & _ & GZNUL & _).
      pose proof (lux_slot_rep LRX (N.to_nat i) ltac:(lia)) as SRi.
      rewrite <- !nthN_nth in SRi. fold e in SRi. rewrite NTH in SRi.
      set (pv := nthN i (pws c) 0) in *.
      set (L := bmap (d_blocks d) LBL) in *.
      destruct SRi as (_ & HPV & (blk & Hblk & EPV & SZ) & SREP). cbn [hpP] in HPV.
      set (LB := ac_lb F ++ LA ++ LBL) in *.
      assert (INBLK : In blk LB)
        by (unfold LB; apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (pay_arena_sub _ _ Hblk)).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INBLK) as (B1 & B2 & B3 & B4 & B5).
      change (Z.of_N SIZEOF_z_stream) with 112 in SZ.
      (* a library block of the stream lies in the heap *)
      assert (LBLH : forall a, in_block LBL a -> 0 < a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a)).
      { intros a (b & Hb & Hr). assert (HbL : In b LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
      (* the narrow read law: the z_stream's own fields; the no-patch-13 fact *)
      destruct (SREP_DEF_ZS m L HA pv z ds SREP) as (S & ZS).
      assert (W13 : dslp_win13 ds = false) by exact (ZdNoGuardU.rdi_win13_false ds z (SREP_DEF_RDI m L HA pv z ds SREP)).
      (* the model stream as the head's and the tail's output *)
      assert (EQS : ZSDp (d_t d) n z ds = ([] ++ ZSerPub.ser_zhead 68 n z) ++
          (ZSerPub.ser_pending (deflatePending14_m ds)
           ++ DslState.ser_u64 (deflateBound_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds 0)
           ++ DslZlib.ser_window (deflateGetDictionary_m ds))).
      { unfold ZSDp, ZSerPub.ser_def_pub. cbn [app]. rewrite <- ?app_assoc. reflexivity. }
      (* the stream's footprint and blocks lie below the stack floor *)
      assert (FPLO : forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < ac_lo F).
      { intros a [Ha|Ha].
        - unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. lia.
        - pose proof (LBLH a (fp_blks_in_block _ _ _ _ Ha)). lia. }
      assert (BLKLO : forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= ac_lo F).
      { intros b bk Hb. pose proof (bmap_In _ _ _ _ Hb) as HbL.
        assert (HbL' : In bk LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact HbL).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL') as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
      (* the header table deflateBound consults: its footprint below the stack floor, its strings NUL-terminated *)
      assert (TRL : forall a, tfp (d_t d) LA HA a -> 0 <= a < ac_lo F).
      { intros a TF. destruct (trep_fp _ _ _ _ _ TR TF) as [IH|(b & Hb & Hr)].
        + unfold ihdr_range, PDSL_STATICS in IH. lia.
        + assert (HbL : In b LB) by (unfold LB; apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
      assert (GZN : ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)).
      { intros NZ. destruct (GZNUL e z ds INE ltac:(rewrite NTH; reflexivity)) as [G0|(HIn & NUL)]; [contradiction| exact NUL]. }
      unfold wz in *.
      epose proof (pkd_s1 _ (ac_sp F) (ac_lo F) (ac_sp F + P_S_OFF) pv n S z [] m FR fc) as HEAD.
      unfold P_S_OFF in HEAD.
      eapply evt_mono.
      { eapply HEAD.
        - exact MEMI.
        - exact ST.
        - exact CE.
        - lia.
        - exact A16.
        - lia.
        - exact RAE.
        - clear - A16. Z.div_mod_to_equations. lia.
        - lia.
        - lia.
        - unfold PS_cells0, P_S_OFF in S0. exact S0.
        - lia.
        - rewrite EPV. clear - B2. Z.div_mod_to_equations. lia.
        - lia.
        - exact ZS.
        - exact NR.
        - intros m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 j4 MI' ST' FR' SC' MU' WM'.
          (* the stream, the header table, the heap picture, errno and auxv across the head (its writes: the stack frame and S) *)
          assert (SREP' : srep_def m' L HA pv z ds)
            by (eapply srep_def_frame; [exact SREP|]; intros a Ha; pose proof (FPLO a Ha) as Hal; apply MU'; rewrite wa_unsigned by lia; cbn; lia).
          assert (TR' : trep m' (d_t d) LA HA)
            by (eapply trep_frame; [exact TR|]; intros a Ha; pose proof (TRL a Ha) as Hal; apply MU'; rewrite wa_unsigned by lia; cbn; lia).
          assert (HP' : RHEAP s LB m')
            by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU'| exact WM'|];
                apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv).
          assert (ERR' : rw_cells psegs m' RERRNO [C4 errv])
            by (eapply rw_cells_transport; [exact ERR| exact MU'| exact WM'| cbn; unfold RERRNO in *; lia]).
          assert (AUX' : rauxv_ok m' (ac_ab F))
            by (eapply rauxv_ok_frame; [exact AUX| exact MU'| exact WM'|];
                apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv).
          assert (PRA : rpres LB (ac_sp F) (pkd_X (ac_sp F) (ac_lo F) (ac_sp F + P_S_OFF)) m m')
            by (eapply prpres_of_munch_k; [exact MU'| exact WM'|]; intros a Ha NX; unfold pkd_X, P_S_OFF in NX; cbn [outside];
                repeat split; try exact I; intros HH; apply NX; lia).
          destruct (SerWinP.ser_win_freeP m') as (junk & SW).
          eapply (pkd_tail srep_def srep_def_frame trep tfp trep_frame (zd2_getdict _ _ ZD2) (zd_pending _ _ ZD) (zd_bound _ _ ZD) d)
            with (SPF := ac_sp F) (lo := ac_lo F) (ab := ac_ab F) (A := ac_sp F + P_S_OFF)
            (pv := pv) (st := s) (LB := LB) (L := L) (HA := HA) (t := d_t d) (LA := LA) (z := z) (ds := ds) (m0 := m) (m := m') (errv := errv)
            (junk := junk);
            unfold P_S_OFF.
          + exact MI'.
          + exact ST'.
          + exact CE.
          + lia.
          + exact A16.
          + lia.
          + exact AB47.
          + exact FRM.
          + exact RAE.
          + clear - A16. Z.div_mod_to_equations. lia.
          + lia.
          + lia.
          + exact FR'.
          + exact SC'.
          + exact SREP'.
          + exact HP'.
          + exact ERR'.
          + exact AUX'.
          + exact TR'.
          + exact TRL.
          + exact GZN.
          + lia.
          + exact BLKLO.
          + exact FPLO.
          + exact SW.
          + unfold SERWINP. lia.
          + intros a Ha. pose proof (LBLH a (fp_blks_in_block _ _ _ _ Ha)). unfold SERWINP. lia.
          + exact PRA.
          + clear - W13. unfold dslp_win13 in W13. apply Z.ltb_ge in W13. exact W13. }
      intros ms' PO.
      destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & fc' & m'' & errv' & -> & FRM'
                      & PRA' & MI'' & ST'' & HP'' & ERR'' & AUX'' & SREP'' & SC'').
      assert (PR : rpres LB (ac_sp F) (serXP (ac_lo F) (ac_sp F)) m m'').
      { eapply rpres_weaken; [exact PRA'| lia| intros b Hb; exact Hb|].
        intros a X. unfold pkd_X, serXP, SERWINP, P_S_OFF in *. lia. }
      unfold ser_postP. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc', m''.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { exists c. eapply (minvc_close_serP LIB hpP lr_frame_s_sdP F d s m m'' c LA LBL errv errv');
          [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exists HA; exact LRX| exact AEF| exact SO| exact PAY| exact CFG
          | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AOK| exact PR| exact MI''| exact ST''| exact HP''| exact ERR''| exact AUX''
          | exact PCS]. }
      split; [rewrite EQS; unfold PS_cellsN, wz, P_S_OFF; cbv zeta; unfold P_serraw.pscells in SC''; exact SC''|].
      exact (presP_ser_close F s LA LBL m m'' HP AOK PR).
    Qed.
  End Proof.

  Theorem ser_def_P_body_proof : ser_def_P_body.
  Proof. intros LAWS ZS RDI ZD ZD2. exact (ser_def_P LAWS ZS RDI ZD ZD2). Qed.
End SerDefP.

Section Closed.
  Context {rc : runConstT}.
  (** the closed form (SerKindsU v2's ser_def_U_stmt on P) *)
  Definition ser_def_P_stmt : Prop := forall srep_def srep_inf trep tfp, @ser_def_P_body rc srep_def srep_inf trep tfp.
  Theorem ser_def_P_stmt_proof : ser_def_P_stmt.
  Proof. intros srep_def srep_inf trep tfp. exact (@ser_def_P_body_proof rc srep_def srep_inf trep tfp). Qed.
End Closed.
