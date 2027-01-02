(*                     (          , row A_A25,               owner         , reclaim        on           's          
   word; api r2         , ASan pin          =                            , lps         ): D17b/DUA/Tr2/Pf/A_A25_proof.v =
   THE ROW A_A25 (arm 25, dsl.c OP_END, inlined in target_run on the r2 ASan pin):       Seg/A_A25.v EDITION 2 (RA-1,
   8a4578f729b92abd20544a905d5d5074) A_A25_stmt := ArmBudAS.arm_stmtAxTSB .. at the instance (LibRepA.librepA
   ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 25, word for word. Symbol plus offset only.
   ROUTE: the 11-15 top         D17b/DUA/Sp/A_endA.v (812 lines, replay 0 by grep -c; its header follows below),
   relabelled by           's               (no rewrite needed) and repathed by              (51 From / 36 qualified),
   then edited for r2 by hand, as          's A_A16_proof did for arm 16:
   - the walk: my Pf/A_A25_walk (a25_s1 .. a25_hc, the same Section variables F fc S1 vA as 11-15's A25_segA) in place
     of A25_segA; a25_loop takes neither the frame word 536 nor a stack range;
   - the r2 arm_stmtA's register list (no s6 / s10; ARS);
   - not found: r2 parks nothing in the frame (11-15 stored the op index in the word 496 first: st496_closeA is gone);
     the note "end kind=%s dropped=0" (NOTE) returns to + 0x2ba0, which IS the SKIP entry (A_A16_walk.A16_SKIP;
     11-15: + 0x2c5c, j the rc 2 entry), so the walk's post there is A_tr_skipA.arm_skipQA (arm_skipQ_introA +
     A38_kitA.endR38), closed by A_tr_skipA.arm_skipQ_closeA (11-15: arm_rc2QA / arm_rc2Q_introA / arm_rc2Q_closeA);
   - found: as 11-15 (dsl_hclear by A_hclearA.dsl_hclear_segA, its window by [hclr_window25], the destructors KILL_DEF /
     KILL_INF, the note "dropped=1"), back at + 0x2adc = A14_accA.A_ACC0: arm_selfQ_introA + endR38, closed by
     [self_close25] =          's placed                arm_self0_close0 (A14_accA.accA_rc0 + A_tr_closeA.arm_cnt0_evtA)
     on the r2 register file;
   - [V_below_frame25]: 11-15 A_tr_closeA.V_below_frameA, which r2 states inline, with its 11-15 proof;
   - THE LIFT, as A_A16_proof: end_A -> end_Ax -> end_AxT -> ArmStmtAS.arm_stmtAxTS_of -> ArmBudAS.arm_stmtAxTSB_of0
     with BK25 / BKK25 -> Seg.A_A25.A_A25_stmt.
   SECTION HYPOTHESES (r2; the instance discharges them): Z25; GS_ACI / ACI_FILE / ACI_BUF; NOTE
   (A_nsiteS.note_siteA_stmt); MSETF (dsl_hclear's __asan_memset); KILL_DEF / KILL_INF (the destructors); BK25 / BKK25
   (     arm 25 is a bud_ndA / blk_ndA arm,                    BudConcA.bud_keep_ndA / BlkConcA.blk_keep_ndA).
   THE 11-15 HEADER (the route's text; its offsets are the 11-15 image's) follows. *)
(* [11-15] r11 (g-residue,                ,           ;             's lane, the tops of arms 24, 25, 22; A TEXT OF MY TRIAL
   TREE tgr ONLY; UNREAD; NOTHING IS CALLED PROVED). r11 = r9 3ca45648 over the contract set r4, with two changes:
   (r10) the representation's two laws are cited from A_libfullA, not through A8_tailA; (r11) LR_KINDS is no Section
   hypothesis any more: it is LibRepAP.lr_kindsA_ok at the concrete representation (            's form rule,       ).
   THE TOP OF ARM 25 (dsl.c OP_END) OF THE ORIGINAL ASan target_run: `end_A : arm_stmtA .. 25`, THE CONTRACT's
   STATEMENT (Orig/DslSpec/ArmStmtA) word for word, AT THE CONCRETE LIBRARY REPRESENTATION (LibRepA.librepA, as
         's arms 4 .. 7; A38_kitA's closes are stated there). THE MODEL IS THE PATCHED ARM's (ZArmsGen.op_end).
   ITS START:       's exploring pilot (                                         ,       ): the flag, the second byte,
   the kind, the scan and the not-found path's 496 store are its lines, at LIB.
   THE PATH (over       's A25_segA / A14_accA segments):
   - a25A_s1 (the inlined flag; closed by A38_kitA.flag_closeA), a25A_s2 (the second byte; A38_kitA.rd8_closeA),
     a25A_s3 (the kind), a25A_loop (the inlined dsl_hdrop scan);
   - not found: a25A_nf (the op index parked in the frame word 496; A38_kitA.st496_closeA), the note "end kind=%s
     dropped=0" (NOTE), a25A_nf2 to the rc 2 entry: A_tr_closeA.arm_rc2Q_introA + A38_kitA.endR38;
   - found: a25A_hit, dsl_hclear (A_hclearA.dsl_hclear_segA; its window closed by [hclr_window25], the arm-side twin
     of       's A_fr_TD.hclr_windowA; the kill invariant by A_hsiteA.minvK_closeHA), the destructor at deflateEnd /
     inflateEnd (KILL_DEF / KILL_INF), a25A_hc, the note "dropped=1" (NOTE), back at + 0x2b94: arm_selfQ_introA +
     endR38. The inflateEnd exit is the deflateEnd exit's text with the kind's four substitutions (                   ).
   - the walk's post is arm_rc2QA \/ arm_selfQA; the first is closed by arm_rc2Q_closeA, the second by [self_close25]
     (the arm's own accounting: A14_accA.accA_rc0 + A_tr_closeA.arm_cnt0_evtA).
   SECTION HYPOTHESES (the instance discharges them): Z25; GS_ACI / ACI_FILE / ACI_BUF (arm 5's); NOTE (the note site);
   MSETF (dsl_hclear's __asan_memset); KILL_DEF / KILL_INF (the destructors, the patched top's, at the Orig entries).
   (r11: LR_KINDS is a lemma now, see above.) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: u8_* / obyte / flag_vmc (re-exported; 11-15: D17b.DU.Sp U_u8 U_u32 H_flag) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require EntryKitA A_hclearA ArmReadA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require PenvKeepA A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA A14_accA AFrameWA ATopKitA A_tr_tailA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit ASpKitS ASpPres AFpZoneA A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKitG ASpClose A_libfullA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A25_walk A_A16_walk.   (* r2: the arm's walk (11-15: Sp/A25_segA); A16_SKIP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.   (* r2: the SKIP close (11-15: A_tr_closeA's rc-2 family) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the lift (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A25.   (* the row's statement, edition 2 (RA-1) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

(** the walk's restated scan is the kit's (the patched A_endA l.52-58, for ASegKitA's copy of the scan) *)
Lemma hdrop_scanA_eq : forall hs t c kind, ASegKitA.hdrop_scanA hs t c kind = hdrop_scan hs t c kind.
Proof.
  intros hs t c. revert t. induction c as [|c IH]; intros t kind; [reflexivity|]. cbn [ASegKitA.hdrop_scanA hdrop_scan].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|]; [| reflexivity].
  destruct (k =? kind); [reflexivity| apply IH].
Qed.

(** dsl.c "end kind=%s dropped=%d\n" renders (the patched A_endA l.60-72, word for word; image-free) *)
Module PLE := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.
Module PLZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.
Module ZLineEndA.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_pieces
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zconvs.
  Lemma zline_endA : forall (kind : list Z) (dropped : Z),
    zlength kind <= 16 -> -2^31 <= dropped < 2^31 ->
    renders ZF_end_kind [PA_s kind; PA_i dropped]
      (DslBytes.s "end kind=" ++ kind ++ DslBytes.s " dropped=" ++ DslBytes.sdecZ dropped ++ [10]).
  Proof. intros. pose proof (zlength_nonneg' kind). pp_zline. Qed.
End ZLineEndA.

Section EndA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells (ArmStmtA's Section Variable, as Seg/A_A25's) *)
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA, cited directly: r10
     drops A8_tailA, whose Require of A_copyTA is red over the contract set r4) *)
  #[local] Abbreviation LR_FRAMEc := A_libfullA.lr_frame_full.
  #[local] Abbreviation LR_VM := A_libfullA.lr_vm_full.

  (** the arm-family equation (the patched text's Z25): THE SAME MODEL as the patched arm's *)
  Hypothesis Z25 : zstepD 25%N = ZArmsGen.op_end (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read (arm 5's, word for word) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the note site (arm 5's NOTE) *)
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** dsl_hclear's __asan_memset (A_hclearA's Section hypothesis; the patched top's MSETF) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the representation's kind law (the patched top's LR_KINDS), PROVED for the concrete representation:
      LibRepAP.lr_kindsA_ok (r11; it was a Section hypothesis in r9 / r10) *)
  Lemma LR_KINDS : forall m d ps LA LBL e, LIB m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Proof. exact (LibRepAP.lr_kindsA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA). Qed.
  (** the destructors dsl_hclear's tail jumps to (the patched top's KILL_DEF / KILL_INF, at the Orig entries) *)
  Hypothesis KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA LIB hp AI glob_shzA A_hclearA.A_DEFLATE_END (zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Hypothesis KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA LIB hp AI glob_shzA A_hclearA.A_INFLATE_END (zkillD_inf (amallocD RESV) afreeD z st) pv F i d.

  Lemma lr_hp_none25 : forall pv, hp None pv <-> pv = 0.
  Proof. intros pv. cbn. tauto. Qed.

  (** THE ARM's OWN ACCOUNTING (the found path, r2): the walk's post [A_tr_closeA.arm_selfQA .. A_ACC0 0] at
      target_run + 0x2adc (s4 = the op index), then the piece (A14_accA.accA_rc0: the digest and last_rc = 0 stored;
      the digest by A_tr_closeA.acct_digest_rc0A) and the rc 0 counter (A_tr_closeA.arm_cnt0_evtA, to the join).
               's placed                arm_self0_close0 (l.420-452), word for word but the laws' names (this text's
      LR_FRAMEc / LR_VM) and the name *)
  Lemma self_close25 : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (r : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      A_tr_closeA.arm_selfQA LIB hp AI glob_shzA F RNG0 k d m0 T sn st fsv gp tp s0 A14_accA.A_ACC0 0 (r, d4) s RNG ms ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (accountD (Z.of_N k) r d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA LIB hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK r d4 s RNG ms HQ.
    unfold A_tr_closeA.arm_selfQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & ER & E).
    destruct E as (FPK & RV6 & RS1 & [c MC] & AF & AK & PR & DI & AFR & FC). subst ms. subst r.
    unfold accountD. apply A_tr_closeA.implMDA_modifyA. cbv beta.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d4 s m c) MC) as (LA & LBL & errv & MO).
    pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & _).
    assert (KR : 0 <= Z.of_N k < 2 ^ 64) by lia.
    unfold arm_regsA.
    eapply (A14_accA.accA_rc0 FR fc (ac_s1 F) (V_A F) _ RNG m c (Z.of_N k) _);
      [ exact KR | apply A_tr_closeA.acct_digest_rc0A | exact WFC | exact V | exact MI | exact RV | exact RV6 | ].
    intros m' y10 y11 V' MI' MU' WM'.
    exact (A_tr_closeA.arm_cnt0_evtA LIB hp AI glob_shzA LR_FRAMEc LR_VM
             GS_ACI ACI_FILE ACI_BUF
             F RNG0 RNG k d d4 s c T X hv sn st h2 fsv m0 m m'
             ra gp tp t0 t1 t2 s0 y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N k)) s5 (wz (ac_fr F + 160)) t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MC AF AK PR DI AFR HK BOK BLE BSK FC MU' WM' MI' V').
  Qed.

  (** where V and target_run's frame lie: 11-15 V_below_frame25 (l.446-457), which the r2 A_tr_closeA states
      inline (its l.253 VF), restated here with its 11-15 proof on r2's module paths *)
  Lemma V_below_frame25 : forall F, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    0 <= ac_fr F /\ V_A F + 648 <= ac_lo F /\ V_A F + 648 <= ac_s1 F /\ 0 <= ac_s1 F /\ ac_s1 F + 704 <= 2^64.
  Proof.
    intros F AOK ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
  Qed.

  (** dsl_hclear's clearing path (A_hclearA.hclr_mem at sp = s1), closed IN THE ARM's CONTEXT: the arm-side twin of
            's A_fr_TD.hclr_windowA (the spine's teardown form), the same steps over the same shared kits (ASpKitS,
      ASpKitG, ASpKit, ASpClose, A_minvA); target_run's frame comes back as aframeA (its 704 bytes lie above the
      window), the locals as afkA. TO BE REPLACED BY A KIT's arm form if one is named. *)
  Lemma hclr_window25 : forall F RNG (d : DS) st m m' T X hv sn sw h2 fsv c LA LBL errv i,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d st m c LA LBL errv ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn sw h2 fsv m -> afkA F m -> 0 <= i < 16 ->
    A_hclearA.hclr_mem (V_A F) i (ac_s1 F) (ac_lo F) c m m' ->
    warmA F (A_hclearA.hclear_ws (V_A F + VH_OFF + 24 * i) (ac_s1 F)) []
    /\ stk_shz0 psegs m' (ac_sp F) ARM_STACK_A /\ stdout_file m' (psa_so st) /\ scratch_okA m' d LA
    /\ aframeA F T X hv sn sw h2 fsv m' /\ afkA F m' /\ presFA AI F (winVA F) m m'
    /\ stk psegs m' (ac_lo F) (ac_sp F).
  Proof.
    intros F RNG d st m m' T X hv sn sw h2 fsv c LA LBL errv i AOK ESP MO FSV AF AK IR (V' & MU & WM & MI' & ST' & SZ4).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    pose proof (V_below_frame25 F AOK ESP) as (VF0 & VF1 & VF2 & VF3 & VF4).
    unfold ARM_STACK_A in ALS.
    pose proof (div8_bounds (ac_s1 F - 4128)). pose proof (div8_bounds (ac_s1 F)). pose proof (div8_bounds (ac_sp F)).
    pose proof (div8_bounds (ac_lo F + 4096)).
    assert (N4 : Z.of_nat (nshz (ac_s1 F - 4128) 4096) = 512)
      by (rewrite nshz_val by lia; Z.div_mod_to_equations; lia).
    set (W := A_hclearA.hclear_ws (V_A F + VH_OFF + 24 * i) (ac_s1 F)) in MU |- *.
    assert (HWS1 : ASpKitS.win_vss1 F (ac_s1 F - 4128) W).
    { subst W. unfold A_hclearA.hclear_ws, ASpKitS.win_vss1. rewrite N4.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE in *. lia.
      - right. left. lia.
      - right. right. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (WA : warmA F W []).
    { subst W. unfold A_hclearA.hclear_ws, warmA, warmGA. rewrite N4.
      constructor; [| constructor; [| constructor; [| constructor]]]; unfold warm_bodyA, warm_baseA; cbn [fst snd].
      - right. right. left. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE in *. lia.
      - left. lia.
      - right. left. rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (DJW : forall A k, 0 <= k -> (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> A + k <= ac_s1 F - 4128 ->
                    (A + k <= SHB \/ HIGHMEM_LO <= A) -> disjoint_from W A k).
    { intros A k K0 D1 D2 D3. subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
      rewrite !shadow_of_div. unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *.
      repeat split; lia. }
    split; [exact WA|].
    split.
    { eapply (ASpKitG.stk_shz0_join3 W m m' (ac_sp F) (ac_s1 F) 4128);
        [lia| reflexivity| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| unfold ARM_STACK_A; lia
        | unfold ARM_STACK_A; lia| lia| exact SZ0| exact MU| | | exact SZ4].
      - subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
        rewrite nshz_val by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div.
        unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A in *.
        repeat split; Z.div_mod_to_equations; lia.
      - subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4.
        rewrite nshz_val by (unfold HIGHMEM_LO in *; lia). rewrite !shadow_of_div.
        unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *.
        repeat split; Z.div_mod_to_equations; lia. }
    split.
    { eapply ASpPres.stdout_file_munchA; [exact SO| exact MU| apply DJW| apply DJW]; unfold V_A, A_V_OFF, A_V_SIZE, SHB in *; lia. }
    split.
    { eapply ASpKit.scratch_okA_munchD; [exact SCR| reflexivity| exact MU| apply DJW; unfold V_A, A_V_OFF, A_V_SIZE, SHB in *; lia..|].
      intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (BK & B1 & BR).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
      apply DJW; unfold SHB, HIGHMEM_LO in *; lia. }
    split.
    { unfold aframeA in AF |- *.
      eapply rw_cells_transport; [exact AF| exact MU| exact WM|].
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn sw h2 fsv FSV).
      subst W. unfold A_hclearA.hclear_ws. cbn [disjoint_from]. rewrite N4. rewrite !shadow_of_div.
      unfold VH_OFF, V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *.
      repeat split; Z.div_mod_to_equations; lia. }
    pose proof (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI) as PRW.
    split; [exact (ASpKitS.afk_keepVA AI F m m' AOK PRW AK)|].
    split; [exact PRW|].
    eapply (ASpClose.stk_frame_upA F (ac_s1 F - 4128) W m m' STK ST' MU WM HWS1);
      unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia.
  Qed.

  Theorem end_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 25%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    unfold arm_actA.
    (* r2: the not-found path ends at the SKIP entry + 0x2ba0 (A_tr_skipA; 11-15: the rc 2 entry), the found path at the
       rc 0 accounting piece + 0x2adc (A14_accA.A_ACC0) *)
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s (fun p s' RNG' ms' =>
                A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 25%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                  p s' RNG' ms'
                \/ A_tr_closeA.arm_selfQA LIB hp AI glob_shzA F RNG 25%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A)
                     s0 A14_accA.A_ACC0 0 p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - eapply (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
             [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ].
         - exact (self_close25 F RNG 25%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP ltac:(lia) BOK BLE BSK
                    a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    pose proof MC as MC0.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof (actx_okA_site F AOK) as AOKS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof ROOM as (RM1 & RM2 & RM3).
    (* ---- the arm's standing facts (arm 5's) ---- *)
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SMF3 & _ & _ & _ & _ & _ & SMF0 & _).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO38). unfold VSIZE in VLO38.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    pose proof (vw_cur _ WF) as (_ & PCFE0 & _).
    (* ==== the walk: dtD_step to a tail entry ==== *)
    (* ---- the model: op_end's flag (the patched text's l.228-254) ---- *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 25%N d) with (zstepD 25%N d).
    rewrite Z25. unfold ZArmsGen.op_end.
    apply (implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (KFV & REL1 & WF1 & K1).
    destruct (flagD d) as [kf d1] eqn:EFL. cbn [fst snd] in KFV, REL1, WF1, K1 |- *.
    pose proof (flagD_mf d RM1) as MF1. pose proof (flagD_dinv d DI) as DI1. rewrite EFL in MF1, DI1. cbn [snd] in MF1, DI1.
    set (P := to_bytes (d_prog d)) in *. set (c1 := flag_vmc c P) in *.
    set (kind := if kf then K_DEF else K_INF) in *.
    assert (EKIND : kind = ASegKitA.n_kindA (flag_val c P)).
    { subst kind. unfold ASegKitA.n_kindA. rewrite <- KFV. destruct kf; reflexivity. }
    assert (KR : 0 <= kind < 2^31) by (subst kind; destruct kf; unfold K_DEF, K_INF; lia).
    (* ---- dropped <- dsl_hdrop: the slot start, then the scan over the handles ---- *)
    apply implMDA_bindD_cps. unfold DslPrimD.dsl_hdrop. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    change (N.to_nat 16) with 16%nat.
    apply (implMDA_run_bind RNG (DslPrimD.dsl_choice 16) (choiceDA 16)); [intros st0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (UB2 & REL2 & WF2 & K2).
    pose proof (u8D_prstep d1) as PS2. pose proof (mf_pcfe _ _ _ MF1) as PC1.
    pose proof (prstep_dinv _ _ PS2 PC1 DI1) as DI2. pose proof (prstep_mf _ _ PS2 PC1) as MF2.
    unfold choiceDA. destruct (u8DA d1) as [b d2] eqn:EU2. cbn [fst snd N.eqb] in UB2, REL2, WF2, K2, DI2, MF2, PS2 |- *.
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    assert (MF02 : mf 0 d d2) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF1| exact MF2| lia| lia]).
    pose proof (mf_pcfe _ _ _ MF02) as PC2.
    assert (K02 : dkeepA d d2) by (eapply dkeepA_trans; [exact (flagD_keep' _ _ _ EFL)| exact K2]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR2 & _).
    pose proof (u8_val_range c1 (to_bytes (d_prog d1))) as BR. rewrite <- UB2 in BR.
    pose proof (hdrop_sim hp 16 0 b kind (d_h d2) (mv_h c2) HSR2 (vw_h_len _ WF2) ltac:(lia)) as SIM.
    rewrite Z.add_0_r in SIM.
    (* ==== the machine: the arm's own code in target_run ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA _ RNG d s m c AOKS MC PLP)
      as (WFC & PRE & PB1 & SHB1' & SZV1 & SZP1 & RV1 & RP1 & VIM1 & PL1).
    (* the program in the input buffer: its range and its shadow's in the footprint (the patched l.303-315) *)
    fold (LBa F LA LBL) in HP.
    pose proof AOKS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb) (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb) with (to_ablock (pb, Ab, nb)).
      apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    (* the flag is taken from an EMPTY reservoir (the contract's d_nbits d = 0) *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    assert (NBC : mv_nbits c = 0) by (rewrite ENB; exact NB0).
    (* ==== s1: the flag (A_A25_walk.a25_s1) ==== *)
    unfold arm_regsA. change (A_ARM_ENTRY 25) with A_A25_walk.A25_ENTRY.
    eapply (A_A25_walk.a25_s1 FR fc (ac_s1 F) (V_A F) _ RNG m c P);
      [ exact V | exact PB1 | exact MI | exact PRE | exact PL1 | exact SZP1 | exact RV1 | exact RP1 | exact FV
      | rewrite E1, E2; apply RPG; unfold zlength in *; lia
      | rewrite E1, E2; apply RPG; unfold zlength in *; lia
      | ].
    intros m2 z14 V2 PB2 MI2 SZP2 MU2 WM2.
    rewrite <- (ASegKitA.flag_vmc_nb0S c P NBC) in V2. fold c1 in V2.
    (* the invariant after the inlined flag (A38_kitA.flag_closeA,       ) *)
    destruct (A38_kitA.flag_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d s m m2 c LA LBL errv
                T X hv sn st h2 fsv [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]
                AOK ESP MO0 DI (mf_refl 0 d ltac:(lia) PCFE0) ltac:(lia) FSV AF AK (ASpPres.presFA_refl AI F _ m)
                ltac:(repeat constructor; cbn [fst snd]; unfold A_V_SIZE; lia) V2 MI2 MU2 WM2)
      as (_ & MC2 & AF2 & AK2 & PR2 & _ & MF1c & _).
    rewrite EFL in MC2, MF1c. cbn [snd] in MC2, MF1c.
    (* ==== s2: the second byte (A_A25_walk.a25_s2), at V's record c1 ==== *)
    assert (EPG1 : mv_prog c1 = mv_prog c /\ mv_prog_len c1 = mv_prog_len c /\ mv_frame_end c1 = mv_frame_end c)
      by (subst c1; unfold flag_vmc; vmcbn; repeat split; reflexivity).
    destruct EPG1 as (EPG1 & EPL1 & EFE1).
    assert (EPC1 : mv_pc c1 = u8_pc c) by (subst c1; rewrite (ASegKitA.flag_vmc_nb0S c P NBC); reflexivity).
    pose proof (flag_pre_next _ _ _ PRE) as PRE1. fold c1 in PRE1.
    rewrite <- EPC1, <- EFE1.
    eapply (A_A25_walk.a25_s2 FR fc (ac_s1 F) (V_A F) _ RNG m2 (wz (u8_val c P)) c1 P);
      [ exact V2 | rewrite EPG1; exact PB2 | exact MI2 | exact PRE1 | rewrite EPL1; exact PL1
      | rewrite EPG1, EPL1; exact SZP2 | exact RV1 | rewrite EPG1, EPL1; exact RP1 | exact FV
      | rewrite EPG1, EPL1, E1, E2; apply RPG; lia
      | rewrite EPG1, EPL1, E1, E2; apply RPG; lia
      | ].
    intros m3 z12 z13 V3 PB3 MI3 SZP3 MU3 WM3. fold c2 in V3.
    (* the invariant after the second byte (A38_kitA.rd8_closeA) *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d1 s m2 c1) MC2) as (LA2 & LBL2 & errv2 & MO2).
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d1 d2 s m2 m3 c1 LA2 LBL2 errv2
                T X hv sn st h2 fsv AOK ESP MO2 ltac:(rewrite EU2; reflexivity) DI1 MF1c ltac:(lia) FSV AF2 AK2 PR2
                V3 MI3 MU3 WM3)
      as (_ & MC3 & AF3 & AK3 & PR3 & DI2c & MF2c & _).
    (* ==== s3: the flag and the kind wanted (A_A25_walk.a25_s3) ==== *)
    pose proof (u8_val_range c P) as B1R.
    eapply (A_A25_walk.a25_s3 FR fc (ac_s1 F) (V_A F) _ RNG m3 (u8_val c P) (u8_val c1 P)); [lia|].
    (* ---- the scan's inputs: the slot start b, the kind, V's record c2, the frame word 536 at m3 ---- *)
    assert (UB2' : b = u8_val c1 P) by (rewrite UB2; unfold P; destruct K1 as (K1P & _); rewrite K1P; reflexivity).
    rewrite <- UB2'.
    assert (FLR : 0 <= Z.land (u8_val c P) 1 <= 1).
    { change (Z.land (u8_val c P) 1) with (Z.land (u8_val c P) (Z.ones 1)). rewrite Z.land_ones by lia.
      change (2 ^ 1) with 2. pose proof (Z.mod_pos_bound (u8_val c P) 2 ltac:(lia)). lia. }
    assert (EK2 : 4 - Z.land (u8_val c P) 1 = kind).
    { rewrite EKIND. unfold ASegKitA.n_kindA. rewrite (ASegKitA.flag_val_nb0S c P NBC).
      destruct (Z.eqb_spec (Z.land (u8_val c P) 1) 0) as [E0|N0]; cbn [Z.b2z]; lia. }
    rewrite EK2.
    assert (WFC2 : vmc_wf c2).
    { subst c2 c1. apply u8_wf; [apply flag_wf; [exact WFC| destruct PRE as (_ & _ & _ & _ & _ & X0 & _); exact X0]|].
      pose proof (flag_pre_next _ _ _ PRE) as PRE1'. destruct PRE1' as (_ & _ & _ & _ & _ & X0 & _). exact X0. }
    pose proof (V_below_frame25 F AOK ESP) as (FR0 & VLO & VS & S10 & S1H).
    assert (AFSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)) = 704).
    { unfold aframe_cells, afhi_cells. rewrite cells_size_app, aflo_cells_size. cbn [cells_size csize]. rewrite FSV.
      reflexivity. }
    pose proof AF3 as AF3'. unfold aframeA, aframe_cells in AF3'.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in AF3'.
    destruct AF3' as [AFLO _]. unfold aflo_cells in AFLO.
    pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 67 AFLO)) as C536.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C536.
    change (ac_fr F + A_V_OFF + 192) with (V_A F + 192) in C536.
    change (Z.of_nat 536) with 536 in C536.
    (* ==== the scan (A_A25_walk.a25_loop) ==== *)
    (* r2's scan takes neither the frame word 536 nor a stack range (A_A25_walk.a25_loop) *)
    eapply (A_A25_walk.a25_loop FR fc (ac_s1 F) (V_A F) 16 _ RNG b kind c2 m3);
      [ exact V3 | exact WFC2 | exact RV1 | exact FV | lia | lia | cbn [Z.of_nat]; lia | exact KR | | ].
    + (* ===== not found ===== *)
      intros HN y10 y11 y13 y14 y15.
      rewrite hdrop_scanA_eq in HN.
      destruct (hscan DslZlib.Lz 16 0 (Z.to_N b mod 16) kind (d_h d2)) as [slot|] eqn:EHS;
        [destruct SIM as (SIM & _); rewrite HN in SIM; discriminate SIM|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      apply implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
      (* ---- r2: the note's call (A_A25_walk.a25_nf). Nothing is parked in the frame (11-15 stored the op index in the
         frame word 496 first: A38_kitA.st496_closeA is gone, as in A_A16_proof's sdA_s1) ---- *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A_A25_walk.a25_nf FR fc (ac_s1 F) (V_A F) _ RNG m3 (Z.land (u8_val c P) 1)); [ exact FLR | ].
      assert (OB : d_out_bytes d2 + 239 < 2^63)
        by (pose proof (mf_out_bytes _ _ _ MF2c) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
      assert (EFLV : Z.land (u8_val c P) 1 = Z.b2z kf)
        by (rewrite KFV; symmetry; apply ASegKitA.flag_val_nb0S; exact NBC).
      rewrite EFLV.
      (* ==== the note "end kind=%s dropped=0" (NOTE), then ret DSL_SKIP ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      apply implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE F RNG d2 s m3 c2 PLZ.ZF_end_kind _
                  [PLE.PA_s (if kf then DslBytes.s "def" else DslBytes.s "inf"); PLE.PA_i 0]
                  A_A25_walk.A25_FMT (ac_s1 F) []);
          [ exact AOKS | exact FP | exact MC3 | exact SMF0 | exact SMF3
          | (unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia)
          | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia)
          | (clear - A32 ESPn; Z.div_mod_to_equations; lia)
          | (cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia)
          | (vm_compute; reflexivity)
          | (cbn [A_nsiteS.args_staticA app]; split; [| split; [| exact I]]; cbn [A_nsiteS.arg_staticA];
             [destruct kf; vm_compute; reflexivity| split; [lia| vm_compute; reflexivity]])
          | (unfold DslZlib.nl; apply ZLineEndA.zline_endA; [destruct kf; vm_compute; intros HC; discriminate HC| lia])
          | (destruct kf; vm_compute; reflexivity)
          | (destruct kf; vm_compute; split; intros HC; discriminate HC)
          | (destruct kf; apply Forall_forall; intros x Hx; vm_compute in Hx;
             repeat (destruct Hx as [<-|Hx]; [lia|]); contradiction)
          | exact OB | exact FRM ]. }
      cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
      destruct PON as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRMN
                       & EdN & MCN & PR4N & MUN & WMN & KPN).
      cbn [fst snd] in EdN, MCN |- *. subst dN. cbv beta.
      match type of MCN with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
      change (A_nsiteS.vnote_dA true l1 d2) with (vnote_d true l1 d2) in *.
      assert (LL1 : 1 <= zlength l1 <= 239)
        by (subst l1; destruct kf; vm_compute; split; intros HC; discriminate HC).
      assert (DIN : dinv (vnote_d true l1 d2)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB| exact DI2c]).
      assert (MFN : mf 1 d (vnote_d true l1 d2)).
      { replace 1 with (0 + 1) by reflexivity.
        eapply mf_trans; [exact MF2c| apply vnote_d_mf; [clear - LL1; lia| exact (mf_pcfe _ _ _ MF2c)]| lia| lia]. }
      assert (FPN : fpA F RNGN)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNGN RNG _ _ m AOKS HP FPLEN FP).
      assert (AFN : aframeA F T X hv sn st h2 fsv mN).
      { pose proof AF3 as AF3c. unfold aframeA in AF3c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF3c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KPN. clear - Ha S1R. lia. }
      assert (AKN : afkA F mN) by exact (ASpKitS.afk_keepVA AI F m3 mN AOK PR4N AK3).
      assert (PRN : presFA AI F (winVA F) m mN) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR3 PR4N).
      (* ret DSL_SKIP. r2: the note returns to + 0x2ba0 = the SKIP entry A_A16_walk.A16_SKIP (11-15: + 0x2c5c, j the
         rc 2 entry), so the walk's post is the SKIP's (A_tr_skipA.arm_skipQ_introA, as A_A16_proof l.406-411) *)
      apply implMDA_retD'.
      (* the note's return pc + 0x2ba0 is the SKIP entry's *)
      change (Z_to_bv 64 A_A25_walk.A25_RET_N0) with (Z_to_bv 64 A_A16_walk.A16_SKIP).
      rewrite (ret_pc_even A_A16_walk.A16_SKIP) by (unfold A_A16_walk.A16_SKIP; vm_compute; intuition discriminate).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. left.
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNGN 25%N d (vnote_d true l1 d2) sN
                T X hv sn st h2 fsv m mN).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNGN d (vnote_d true l1 d2) sN m mN _ T X hv sn st h2 fsv 1);
        [ exact FPLEN | exact FPN | exact ESP | exact AOK | exact MCN | exact AFN | exact AKN
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRN| exact WVA]
        | exact DIN | exact MFN | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRMN ].
    + (* ===== found: dsl_hclear (the slot cleared, then the destructor), the note with dropped = 1, the arm's own
         accounting ===== *)
      intros slotZ y10 y13 y14 y15 HS. rewrite hdrop_scanA_eq in HS.
      destruct (hscan DslZlib.Lz 16 0 (Z.to_N b mod 16) kind (d_h d2)) as [slot|] eqn:EHS;
        [| rewrite HS in SIM; discriminate SIM].
      destruct SIM as (SIM & SLT & HK). rewrite HS in SIM. injection SIM as ESL. subst slotZ.
      pose proof (hdrop_scan_some _ _ _ _ _ HS) as (SR & p0 & n0 & NTH).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      (* the model: dsl_hclear slot (the slot cleared, then the destructor) ;;; ret true *)
      apply implMDA_bindD_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at.
      apply (implMDA_run_bind RNG _ (fun dd : DS => (nthN slot (d_h dd) h_empty, dd))); [intros st0; reflexivity|].
      cbn [fst snd].
      set (e := nthN slot (d_h d2) h_empty) in *.
      rewrite HK.
      replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; clear - KR; subst kind; destruct kf; cbv; discriminate).
      apply implMDA_modify_bind.
      change (sd_h d2 (set_nthN slot (d_h d2) h_empty)) with (hclr slot d2).
      (* the invariant at m3, opened *)
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m3 c2) MC3) as (LA3 & LBL3 & errv3 & MO3).
      pose proof MO3 as (V3' & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3
                         & SPC3 & MI3' & STK3 & AUX3 & RTC3 & SZ03 & SW3 & SHZV3 & GLOB3 & VHU3 & PEN3).
      pose proof (stk_split _ _ _ (ac_s1 F) _ STK3 ltac:(unfold ARM_STACK_A, A_TRF_SIZE in *; lia)) as (STK3l & STK3h).
      (* the machine: a25A_hit (mv a0,s11 ; jal dsl_hclear), then dsl_hclear (A_hclearA.dsl_hclear_segA) *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A_A25_walk.a25_hit FR fc (ac_s1 F) (V_A F) _ RNG m3 (wz (Z.of_N slot))).
      eapply (A_hclearA.dsl_hclear_segA MSETF _ RNG (V_A F) (Z.of_N slot) (ac_s1 F) (ac_lo F) c2 kind p0 n0 m3 FR fc);
        [ exact V3 | exact WFC2
        | (unfold V_A, A_V_OFF in *; clear - FR32; Z.div_mod_to_equations; lia)
        | exact RV1 | exact VIM1 | exact MI3 | lia | exact NTH | exact RTC3
        | exact SHZV3
        | exact VHU3
        | exact STK3l
        | (unfold ARM_STACK_A, A_TRF_SIZE in *; lia)
        | (unfold ARM_STACK_A, A_TRF_SIZE in *; lia)
        | (unfold VSIZE; lia)
        | (clear - A32 ESPn; Z.div_mod_to_equations; lia)
        | (unfold ARM_STACK_A, A_TRF_SIZE in *; lia)
        | (unfold stk_shz0 in SZ03 |- *;
           eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 (ac_sp F - ARM_STACK_A)
                     ARM_STACK_A); [| | | | | exact SZ03]; unfold ARM_STACK_A, A_TRF_SIZE in *; lia)
        | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
             [exact FSTK| unfold A_TRF_SIZE, ARM_STACK_A in *; lia| unfold A_TRF_SIZE, ARM_STACK_A in *; lia])
        | exact FIMG
        | exact FV | exact FVS
        | | | | ].
      * intros E0. exfalso. clear - E0 KR. subst kind. destruct kf; discriminate E0.
      * intros N0 N3 N4. exfalso. subst kind. destruct kf; [apply N3| apply N4]; reflexivity.
      * (* deflateEnd *)
        intros EK m4 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 HM.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        (* the slot's object (LR_KINDS) *)
        assert (INe : In e (d_h d2)) by (subst e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF2); lia).
        pose proof (LR_KINDS m3 d2 (pws c2) LA3 LBL3 e LR3 INe) as (KD & KI & _).
        rewrite HK in KD, KI.
        destruct (proj1 KD EK) as (z & ds & EP).
        unfold z_killD. rewrite EP.
        (* the clearing path closed (hclr_window25), then the kill's invariant (A_hsiteA.minvK_closeHA) *)
        destruct (hclr_window25 F RNG d2 s m3 m4 T X hv sn st h2 fsv c2 LA3 LBL3 errv3 (Z.of_N slot)
                    AOK ESP MO3 FSV AF3 AK3 ltac:(lia) HM)
          as (WA4 & SZ4 & SO4 & SCR4 & AF4 & AK4 & PR34 & STK4).
        pose proof HM as (V4 & MU4h & WM4h & MI4h & _ & _).
        set (cK := set_h c2 (A_hclearA.hclear_list (mv_h c2) (Z.to_nat (Z.of_N slot)))) in *.
        pose proof (hs_rel_length _ _ _ HSR2) as HSL2.
        assert (HL16 : length (mv_h c2) = 16%nat) by (rewrite <- HSL2; exact (vw_h_len _ WF2)).
        assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr slot d2) cK).
        { subst cK. pose proof (A_hsiteA.vm_rel_hclrHA hp lr_hp_none25 F d2 c2 (Z.of_N slot) REL3 ltac:(lia)
                                  ltac:(rewrite HL16; lia)) as Xr.
          rewrite N2Z.id in Xr. exact Xr. }
        assert (PWSK : set_nthN slot (pws cK) p0 = pws c2).
        { subst cK. pose proof (A_hsiteA.pws_hclear_restoreA c2 (Z.of_N slot) kind p0 n0 NTH ltac:(lia)) as Xp.
          rewrite N2Z.id in Xp. exact Xp. }
        assert (EAR3 : mv_arena cK = mv_arena c2) by (subst cK; reflexivity).
        assert (MKc : MemInvKcA LIB hp AI glob_shzA F RNG slot p0 d2 s m4 cK LA3 LBL3).
        { apply (A_hsiteA.minvK_closeHA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F
                   RNG d2 d2 s m3 m4 _ c2 cK LA3 LBL3 errv3 slot p0 MO3 AOKS MU4h WM4h WA4 MI4h STK4 SO4 SZ4 SCR4 V4 RELK WF3
                   EAR3 PWSK); reflexivity. }
        (* the destructor (KILL_DEF at deflateEnd, entered by dsl_hclear's tail jump at sp = s1) *)
        pose proof (KILL_DEF F d2 slot z ds p0 EP) as KSt. unfold kill_stmtA in KSt.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (KSt RNG s);
            [ exact AOKS | exact FP | exact MKc | exact DI2c | | | reflexivity | reflexivity | | reflexivity | exact FRM ].
          - rewrite unsigned_lit by (unfold ARM_STACK_A, A_TRF_SIZE in *; lia).
            unfold KILL_STACK_A, ARM_STACK_A, A_TRF_SIZE in *. lia.
          - rewrite unsigned_lit by (unfold ARM_STACK_A, A_TRF_SIZE in *; lia). clear - A32 ESPn. Z.div_mod_to_equations. lia.
          - unfold A_A25_walk.A25_RET_HC. rewrite unsigned_lit by (cbn; lia). vm_compute. reflexivity. }
        cbv beta. intros [[] dk] st4 RNG4 ms4 [FPLE4 PO4]. unfold kill_postA in PO4. cbn [snd] in PO4.
        destruct PO4 as (k0 & k1 & k2 & ka0 & ka1 & ka2 & ka3 & ka4 & ka5 & ka6 & ka7 & k3 & k4 & k5 & k6 & FR4 & fc4 & m5 & -> & FRM4
                         & MC5 & PR45 & PA45 & KP45 & DINV5 & KF5 & WV5).
        (* ret true; + 0x1fa8: the note's arguments (a25A_hc) *)
        apply implMDA_retD'. cbv beta. cbn [fst snd].
        assert (EFLVf : Z.land (u8_val c P) 1 = Z.b2z kf)
          by (rewrite KFV; symmetry; apply ASegKitA.flag_val_nb0S; exact NBC).
        rewrite EFLVf.
        eapply (A_A25_walk.a25_hc FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m5 (Z.b2z kf)); [destruct kf; cbn; lia|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply implMDA_bindD_cps.
        (* the facts the note asks at dk / m5 / cK *)
        pose proof (kill_frame_pcfe _ _ KF5) as (PCk & FEk & OBk & _ & _).
        pose proof (sd_h_pcfe d2 (set_nthN slot (d_h d2) h_empty)) as (PCh & FEh & OBh).
        unfold hclr in PCk, FEk, OBk.
        assert (OB4 : d_out_bytes dk + 239 < 2^63).
        { rewrite OBk, OBh. pose proof (mf_out_bytes _ _ _ MF2c) as Xa.
          unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - Xa RM3. lia. }
        assert (PC4 : d_pc dk <= d_fe dk) by (rewrite PCk, FEk, PCh, FEh; exact (mf_pcfe _ _ _ MF2c)).
        assert (FP4 : fpA F RNG4)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG4 RNG _ _ m AOKS HP FPLE4 FP).
        (* ==== the note "end kind=%s dropped=1" (NOTE), then ret DSL_OK ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTE F RNG4 dk st4 m5 cK PLZ.ZF_end_kind _
                    [PLE.PA_s (if kf then DslBytes.s "def" else DslBytes.s "inf"); PLE.PA_i 1]
                    A_A25_walk.A25_FMT (ac_s1 F) []);
            [ exact AOKS | exact FP4 | exact MC5 | exact SMF0 | exact SMF3
            | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia
            | clear - A32 ESPn; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia
            | vm_compute; reflexivity
            | cbn [A_nsiteS.args_staticA app]; split; [| split; [| exact I]]; cbn [A_nsiteS.arg_staticA];
              [destruct kf; vm_compute; reflexivity| split; [lia| vm_compute; reflexivity]]
            | unfold DslZlib.nl; apply ZLineEndA.zline_endA; [destruct kf; vm_compute; intros HC; discriminate HC| lia]
            | destruct kf; vm_compute; reflexivity
            | destruct kf; vm_compute; split; intros HC; discriminate HC
            | destruct kf; apply Forall_forall; intros x Hx; vm_compute in Hx;
              repeat (destruct Hx as [<-|Hx]; [lia|]); contradiction
            | exact OB4 | exact FRM4 ]. }
        cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
        destruct PON as (n0' & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRMN
                         & EdN & MCN & PR5N & MUN & WMN & KPN).
        cbn [fst snd] in EdN, MCN |- *. subst dN. cbv beta.
        match type of MCN with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
        change (A_nsiteS.vnote_dA true l1 dk) with (vnote_d true l1 dk) in *.
        assert (LL1 : 1 <= zlength l1 <= 239)
          by (subst l1; destruct kf; vm_compute; split; intros HC; discriminate HC).
        assert (DIN : dinv (vnote_d true l1 dk)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB4| exact DINV5]).
        assert (MFN : mf 1 d (vnote_d true l1 dk)).
        { assert (MFh : mf 0 d2 (hclr slot d2)).
          { apply A_libfullA.mf_of_mfA8. apply A_libfullA.mfA_hputA. exact (mf_pcfe _ _ _ MF2c). }
          assert (MFk : mf 0 (hclr slot d2) dk).
          { apply kill_frame_mf; [exact KF5|]. unfold hclr. rewrite PCh, FEh. exact (mf_pcfe _ _ _ MF2c). }
          replace 1 with (0 + 0 + 0 + 1) by reflexivity.
          eapply mf_trans; [| apply vnote_d_mf; [clear - LL1; lia| exact PC4]| lia| lia].
          eapply mf_trans; [| exact MFk| lia| lia].
          eapply mf_trans; [exact MF2c| exact MFh| lia| lia]. }
        assert (FPL4N : fpk (ac_L F) RNG RNGN)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE4| exact FPLEN]).
        assert (FPN : fpA F RNGN)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNGN RNG _ _ m AOKS HP FPL4N FP).
        assert (AF5 : aframeA F T X hv sn st h2 fsv m5).
        { pose proof AF4 as AF4c. unfold aframeA in AF4c |- *.
          eapply A_hsiteA.rw_cells_agreeA; [exact AF4c|]. intros a Ha.
          rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha.
          rewrite unsigned_lit in KP45 by (unfold ARM_STACK_A, A_TRF_SIZE in *; lia).
          apply KP45. clear - Ha S1R S1H AB47 ESPn. unfold A_TRF_SIZE in *. lia. }
        assert (PR45w : presFA AI F (winVA F) m4 m5) by exact (A_hsiteA.presFA_False_winA AI F m4 m5 PR45).
        assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR45w AK4).
        assert (AFN : aframeA F T X hv sn st h2 fsv mN).
        { pose proof AF5 as AF5c. unfold aframeA in AF5c |- *.
          eapply A_hsiteA.rw_cells_agreeA; [exact AF5c|]. intros a Ha.
          rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KPN. clear - Ha S1R. lia. }
        assert (AKN : afkA F mN) by exact (ASpKitS.afk_keepVA AI F m5 mN AOK PR5N AK5).
        assert (PRN : presFA AI F (winVA F) m mN)
          by exact (ASpPres.presFA_trans AI F _ _ _ _
                      (ASpPres.presFA_trans AI F _ _ _ _ (ASpPres.presFA_trans AI F _ _ _ _ PR3 PR34) PR45w) PR5N).
        (* ret DSL_OK, back at + 0x2b94 (the arm's own accounting): the arm_selfQA disjunct *)
        apply implMDA_retD'.
        replace (ret_pc (wz A_A25_walk.A25_RET_N1)) with (wz A14_accA.A_ACC0) by (apply bv_eq; vm_compute; reflexivity).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. right.
        eapply (A_tr_closeA.arm_selfQ_introA LIB hp AI glob_shzA F RNG RNGN 25%N A14_accA.A_ACC0 0 d
                  (vnote_d true l1 dk) sN T X hv sn st h2 fsv m mN).
        eapply (A38_kitA.endR38 AI glob_shzA F RNG RNGN d (vnote_d true l1 dk) sN m mN _ T X hv sn st h2 fsv 1);
          [ exact FPL4N
          | exact FPN | exact ESP | exact AOK | exact MCN | exact AFN | exact AKN
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRN| exact WVA]
          | exact DIN | exact MFN | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRMN ].
      * (* inflateEnd (the deflateEnd exit's text with the kind's four substitutions:                    ) *)
        intros EK m4 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 HM.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        (* the slot's object (LR_KINDS) *)
        assert (INe : In e (d_h d2)) by (subst e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF2); lia).
        pose proof (LR_KINDS m3 d2 (pws c2) LA3 LBL3 e LR3 INe) as (KD & KI & _).
        rewrite HK in KD, KI.
        destruct (proj1 KI EK) as (z & ist & EP).
        unfold z_killD. rewrite EP.
        (* the clearing path closed (hclr_window25), then the kill's invariant (A_hsiteA.minvK_closeHA) *)
        destruct (hclr_window25 F RNG d2 s m3 m4 T X hv sn st h2 fsv c2 LA3 LBL3 errv3 (Z.of_N slot)
                    AOK ESP MO3 FSV AF3 AK3 ltac:(lia) HM)
          as (WA4 & SZ4 & SO4 & SCR4 & AF4 & AK4 & PR34 & STK4).
        pose proof HM as (V4 & MU4h & WM4h & MI4h & _ & _).
        set (cK := set_h c2 (A_hclearA.hclear_list (mv_h c2) (Z.to_nat (Z.of_N slot)))) in *.
        pose proof (hs_rel_length _ _ _ HSR2) as HSL2.
        assert (HL16 : length (mv_h c2) = 16%nat) by (rewrite <- HSL2; exact (vw_h_len _ WF2)).
        assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr slot d2) cK).
        { subst cK. pose proof (A_hsiteA.vm_rel_hclrHA hp lr_hp_none25 F d2 c2 (Z.of_N slot) REL3 ltac:(lia)
                                  ltac:(rewrite HL16; lia)) as Xr.
          rewrite N2Z.id in Xr. exact Xr. }
        assert (PWSK : set_nthN slot (pws cK) p0 = pws c2).
        { subst cK. pose proof (A_hsiteA.pws_hclear_restoreA c2 (Z.of_N slot) kind p0 n0 NTH ltac:(lia)) as Xp.
          rewrite N2Z.id in Xp. exact Xp. }
        assert (EAR3 : mv_arena cK = mv_arena c2) by (subst cK; reflexivity).
        assert (MKc : MemInvKcA LIB hp AI glob_shzA F RNG slot p0 d2 s m4 cK LA3 LBL3).
        { apply (A_hsiteA.minvK_closeHA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F
                   RNG d2 d2 s m3 m4 _ c2 cK LA3 LBL3 errv3 slot p0 MO3 AOKS MU4h WM4h WA4 MI4h STK4 SO4 SZ4 SCR4 V4 RELK WF3
                   EAR3 PWSK); reflexivity. }
        (* the destructor (KILL_INF at inflateEnd, entered by dsl_hclear's tail jump at sp = s1) *)
        pose proof (KILL_INF F d2 slot z ist p0 EP) as KSt. unfold kill_stmtA in KSt.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (KSt RNG s);
            [ exact AOKS | exact FP | exact MKc | exact DI2c | | | reflexivity | reflexivity | | reflexivity | exact FRM ].
          - rewrite unsigned_lit by (unfold ARM_STACK_A, A_TRF_SIZE in *; lia).
            unfold KILL_STACK_A, ARM_STACK_A, A_TRF_SIZE in *. lia.
          - rewrite unsigned_lit by (unfold ARM_STACK_A, A_TRF_SIZE in *; lia). clear - A32 ESPn. Z.div_mod_to_equations. lia.
          - unfold A_A25_walk.A25_RET_HC. rewrite unsigned_lit by (cbn; lia). vm_compute. reflexivity. }
        cbv beta. intros [[] dk] st4 RNG4 ms4 [FPLE4 PO4]. unfold kill_postA in PO4. cbn [snd] in PO4.
        destruct PO4 as (k0 & k1 & k2 & ka0 & ka1 & ka2 & ka3 & ka4 & ka5 & ka6 & ka7 & k3 & k4 & k5 & k6 & FR4 & fc4 & m5 & -> & FRM4
                         & MC5 & PR45 & PA45 & KP45 & DINV5 & KF5 & WV5).
        (* ret true; + 0x1fa8: the note's arguments (a25A_hc) *)
        apply implMDA_retD'. cbv beta. cbn [fst snd].
        assert (EFLVf : Z.land (u8_val c P) 1 = Z.b2z kf)
          by (rewrite KFV; symmetry; apply ASegKitA.flag_val_nb0S; exact NBC).
        rewrite EFLVf.
        eapply (A_A25_walk.a25_hc FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m5 (Z.b2z kf)); [destruct kf; cbn; lia|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply implMDA_bindD_cps.
        (* the facts the note asks at dk / m5 / cK *)
        pose proof (kill_frame_pcfe _ _ KF5) as (PCk & FEk & OBk & _ & _).
        pose proof (sd_h_pcfe d2 (set_nthN slot (d_h d2) h_empty)) as (PCh & FEh & OBh).
        unfold hclr in PCk, FEk, OBk.
        assert (OB4 : d_out_bytes dk + 239 < 2^63).
        { rewrite OBk, OBh. pose proof (mf_out_bytes _ _ _ MF2c) as Xa.
          unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - Xa RM3. lia. }
        assert (PC4 : d_pc dk <= d_fe dk) by (rewrite PCk, FEk, PCh, FEh; exact (mf_pcfe _ _ _ MF2c)).
        assert (FP4 : fpA F RNG4)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG4 RNG _ _ m AOKS HP FPLE4 FP).
        (* ==== the note "end kind=%s dropped=1" (NOTE), then ret DSL_OK ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTE F RNG4 dk st4 m5 cK PLZ.ZF_end_kind _
                    [PLE.PA_s (if kf then DslBytes.s "def" else DslBytes.s "inf"); PLE.PA_i 1]
                    A_A25_walk.A25_FMT (ac_s1 F) []);
            [ exact AOKS | exact FP4 | exact MC5 | exact SMF0 | exact SMF3
            | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia
            | clear - A32 ESPn; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia
            | vm_compute; reflexivity
            | cbn [A_nsiteS.args_staticA app]; split; [| split; [| exact I]]; cbn [A_nsiteS.arg_staticA];
              [destruct kf; vm_compute; reflexivity| split; [lia| vm_compute; reflexivity]]
            | unfold DslZlib.nl; apply ZLineEndA.zline_endA; [destruct kf; vm_compute; intros HC; discriminate HC| lia]
            | destruct kf; vm_compute; reflexivity
            | destruct kf; vm_compute; split; intros HC; discriminate HC
            | destruct kf; apply Forall_forall; intros x Hx; vm_compute in Hx;
              repeat (destruct Hx as [<-|Hx]; [lia|]); contradiction
            | exact OB4 | exact FRM4 ]. }
        cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
        destruct PON as (n0' & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRMN
                         & EdN & MCN & PR5N & MUN & WMN & KPN).
        cbn [fst snd] in EdN, MCN |- *. subst dN. cbv beta.
        match type of MCN with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
        change (A_nsiteS.vnote_dA true l1 dk) with (vnote_d true l1 dk) in *.
        assert (LL1 : 1 <= zlength l1 <= 239)
          by (subst l1; destruct kf; vm_compute; split; intros HC; discriminate HC).
        assert (DIN : dinv (vnote_d true l1 dk)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB4| exact DINV5]).
        assert (MFN : mf 1 d (vnote_d true l1 dk)).
        { assert (MFh : mf 0 d2 (hclr slot d2)).
          { apply A_libfullA.mf_of_mfA8. apply A_libfullA.mfA_hputA. exact (mf_pcfe _ _ _ MF2c). }
          assert (MFk : mf 0 (hclr slot d2) dk).
          { apply kill_frame_mf; [exact KF5|]. unfold hclr. rewrite PCh, FEh. exact (mf_pcfe _ _ _ MF2c). }
          replace 1 with (0 + 0 + 0 + 1) by reflexivity.
          eapply mf_trans; [| apply vnote_d_mf; [clear - LL1; lia| exact PC4]| lia| lia].
          eapply mf_trans; [| exact MFk| lia| lia].
          eapply mf_trans; [exact MF2c| exact MFh| lia| lia]. }
        assert (FPL4N : fpk (ac_L F) RNG RNGN)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE4| exact FPLEN]).
        assert (FPN : fpA F RNGN)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNGN RNG _ _ m AOKS HP FPL4N FP).
        assert (AF5 : aframeA F T X hv sn st h2 fsv m5).
        { pose proof AF4 as AF4c. unfold aframeA in AF4c |- *.
          eapply A_hsiteA.rw_cells_agreeA; [exact AF4c|]. intros a Ha.
          rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha.
          rewrite unsigned_lit in KP45 by (unfold ARM_STACK_A, A_TRF_SIZE in *; lia).
          apply KP45. clear - Ha S1R S1H AB47 ESPn. unfold A_TRF_SIZE in *. lia. }
        assert (PR45w : presFA AI F (winVA F) m4 m5) by exact (A_hsiteA.presFA_False_winA AI F m4 m5 PR45).
        assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR45w AK4).
        assert (AFN : aframeA F T X hv sn st h2 fsv mN).
        { pose proof AF5 as AF5c. unfold aframeA in AF5c |- *.
          eapply A_hsiteA.rw_cells_agreeA; [exact AF5c|]. intros a Ha.
          rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KPN. clear - Ha S1R. lia. }
        assert (AKN : afkA F mN) by exact (ASpKitS.afk_keepVA AI F m5 mN AOK PR5N AK5).
        assert (PRN : presFA AI F (winVA F) m mN)
          by exact (ASpPres.presFA_trans AI F _ _ _ _
                      (ASpPres.presFA_trans AI F _ _ _ _ (ASpPres.presFA_trans AI F _ _ _ _ PR3 PR34) PR45w) PR5N).
        (* ret DSL_OK, back at + 0x2b94 (the arm's own accounting): the arm_selfQA disjunct *)
        apply implMDA_retD'.
        replace (ret_pc (wz A_A25_walk.A25_RET_N1)) with (wz A14_accA.A_ACC0) by (apply bv_eq; vm_compute; reflexivity).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. right.
        eapply (A_tr_closeA.arm_selfQ_introA LIB hp AI glob_shzA F RNG RNGN 25%N A14_accA.A_ACC0 0 d
                  (vnote_d true l1 dk) sN T X hv sn st h2 fsv m mN).
        eapply (A38_kitA.endR38 AI glob_shzA F RNG RNGN d (vnote_d true l1 dk) sN m mN _ T X hv sn st h2 fsv 1);
          [ exact FPL4N
          | exact FPN | exact ESP | exact AOK | exact MCN | exact AFN | exact AKN
          | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRN| exact WVA]
          | exact DIN | exact MFN | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRMN ].

  Qed.

  (** the two forms the machine record asks, by the contract's own lifts (A_A16_proof's form) *)
  Theorem end_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 25%N.
  Proof. apply arm_stmtAx_of. exact end_A. Qed.
  Theorem end_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 25%N.
  Proof. apply arm_stmtAxT_of. exact end_Ax. Qed.

  (** ===== THE RA-1 INSTANCE (Seg/A_A25 edition 2) AND THE BUDGET LIFT (   ), as          's A_A16_proof: this Section
      is already at the instance (LIB, hp), so the lift needs only the two pure model facts for op 25 ===== *)
  (** the budget lift's two pure model facts for op 25 (   ; the composition discharges them,    ;                   
      arm 25 is a bud_ndA / blk_ndA arm, BudConcA.bud_keep_ndA / BlkConcA.blk_keep_ndA) *)
  Hypothesis BK25 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.
  Hypothesis BKK25 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 25%N.

  (** Seg/A_A25 edition 2's A_A25_stmt, its body word for word *)
  Theorem A_A25_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 25%N.
  Proof.
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK25| exact BKK25].
    exact (ArmStmtAS.arm_stmtAxTS_of RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 25%N
             end_AxT).
  Qed.

  (** THE ROW: Seg/A_A25 edition 2 (                                      ) *)
  Theorem A_A25_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A25.A_A25_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A25.A_A25_stmt. exact A_A25_body. Qed.
End EndA.
