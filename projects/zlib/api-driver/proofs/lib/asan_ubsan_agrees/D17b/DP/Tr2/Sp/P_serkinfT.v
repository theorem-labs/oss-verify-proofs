(*                      (                          ; api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/P_serkinfT.v =           's
   r2 D17b/DP/Sp/P_serkinf.v sr5          (published, never built): p_dsl_ser_kinf_spec, dsl_serialize's whole K_INF path on
   the r2 plain pin, stream ZSerPub.ser_inf_pub, composed from the Tr2 head P_serki1T and tail P_serkinfBT. The statement and
   the proof are the base's; changes are imports only, and the one name of the head's output:
   -      D17b/DP/Tr2/Sp/ZiStmtDP (was D17b/DP/Zi/ZiStmtDP); ArmStmtP / LibRepP from D17b/DP/Tr2 (was D17b/DslSpec);
   - P_serki1 / P_serkinfB / P_serkK -> P_serki1T / P_serkinfBT / P_serkKT (D17b/DP/Tr2/Sp); the DU H_sergz / H_serki1 dropped;
   - the last unfold names ZSerPub.ser_zhead only (H_serki1.ki_out1 is the same expression and is no longer used);
   - STATEMENT TRIMMED: the 11-15 state-struct / gz-header premises the proof never used are dropped (0 < S, S mod 8 = 0,
     S + 7176 <= lo, ser_inf_cellsP m S h ist, ser_inf_ranges ist, 0 <= is_mode ist, 0 <= h < 2^64, the head-pointer test, the
     header rep), with their binders h / hid / g: r2's public-only serializer reads no inflate state and no header, and the
     glue (generic in trep) could not give the header facts. The intros line follows.
   ---- the base's header: ----
           (Part D,           ): dsl_serialize's K_INF path (kind 4) on the PLAIN image (dsl.c; table form; H_serkinf's twin),
   compositional over the S cells: [s] -> [s ++ DslZlib.ser_inf n z ist g]. Three segments, each its own file: P_serki1.pki_s1
   (entry to + 0x1c4: tag 'I', n, the z_stream counters, data_type, msg), P_serki2.pki_s2 (to + 0x770: tag 1, the inflate state's
   scalars, ser_gzhead in reading mode), P_serkinfB.pkinf_tail (inflateMark / CodesUsed / SyncPoint / GetDictionary, the
   window, the epilogue). This file composes them.
                         (edition sr5): the             plain serializer is public-only: TWO segments, P_serki1.pki_s1
   (entry to + 0x1b4) and P_serkinfB.pkinf_tail (inflateMark, inflateGetDictionary, the window, the epilogue); the
   stream is ZSerPub.ser_inf_pub. The premises are the 11-15 statement's (the header / state-cell ones unused now). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZSerPub.                       
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtHrepP.   (*                       (   ): the Tr2/Sp twins, not the 11-15 D17b/DP ones *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSerU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres P_zmisc P_serraw P_seru32 P_serlaws P_serwin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_serkKT P_serkinfBT P_serki1T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Section PKInf.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis ZI : zi_libDP srep_inf.

  Lemma p_dsl_ser_kinf_spec : forall (SPF lo ab A pv n S : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m : mem) (errv : word) (junk : list byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + ZI_STACK_P + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= ab -> ab <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 -> x4 = Z_to_bv 64 RATP -> frm0 fc ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> pscells m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF - 64) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    (* r2 (         ): the z_stream's fields only; the 11-15 state-struct / gz-header premises (0 < S, S mod 8, S + 7176 <= lo,
       ser_inf_cellsP, ser_inf_ranges, 0 <= is_mode, h, the header rep) were unused by this proof and are dropped *)
    zsrep m pv S z -> 0 <= n < 2^64 ->
    (* dsl.c's ser_win, apart from the stream *)
    rw_cells psegs m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    is_whave ist <= 32768 ->   (* GD_WHAVE32 (       ): inflateGetDictionary's new premise, for ser_win *)
    evt psegs (pkinf_post srep_inf x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F x1 SPF lo ab A LB st L HA pv z ist s
                 (ZSerPub.ser_inf_pub n z ist) m)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_SERIALIZE') fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB RA TP FRM A8 ASP AV SC SREP HP ERR AUX P0 P8 PCR PBL FPLO ZS NR
           SW PSW STW WH32.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold ZI_STACK_P in LOSP.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).
    assert (PVLO : pv + 112 <= lo) by (pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); lia).
    subst x4.
    (* ==== segment 1: to + 0x1b4 ==== *)
    eapply pki_s1; [exact MI| exact ST| exact CE| lia| exact A16| lia| exact RA| exact A8| exact ASP| exact AV| exact SC
                   | exact P0| exact P8| exact PVLO| exact ZS| exact NR|].
    intros m1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 j12 MI1 ST1 FR1 SC1 MU1 WM1.
    (* the stream state, the heap picture, errno, auxv and ser_win: from the entry memory across the head's footprint *)
    assert (SREP1 : srep_inf m1 L HA pv z ist)
      by (eapply srep_inf_frame; [exact SREP|]; intros a Ha; pose proof (FPLO a Ha) as Hal; apply MU1; rewrite wa_unsigned by lia; cbn; lia).
    assert (HP1 : RHEAP st LB m1)
      by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|];
          apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv])
      by (eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn; unfold RERRNO in *; lia]).
    assert (AUX1 : rauxv_ok m1 ab)
      by (eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|];
          apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv).
    assert (SW1 : rw_cells psegs m1 SERWINP [CB (Z.to_nat 32768) junk])
      by (eapply rw_cells_transport; [exact SW| exact MU1| exact WM1| cbn; unfold SERWINP in *; lia]).
    assert (PRA : rpres LB SPF (pkinf_X SPF lo A) m m1)
      by (eapply prpres_of_munch_k; [exact MU1| exact WM1|]; intros a Ha NX; unfold pkinf_X in NX; cbn [outside];
          repeat split; try exact I; intros HH; apply NX; lia).
    (* the stream is below the stack floor, so only the static / heap disjuncts of the client range can hold *)
    assert (PCR' : rclient_range LB (SPF + -48) pv ZSTRM_SIZE')
      by (destruct PCR as [X|[X|X]]; [exfalso; lia| right; left; exact X| right; right; exact X]).
    (* ==== the tail (P_serkinfB): inflateMark, the window, the epilogue ==== *)
    eapply evt_mono.
    { eapply (pkinf_tail srep_inf srep_inf_frame ZI SPF lo ab A pv st LB L HA z ist).
      1: exact MI1. 1: exact ST1. 1: exact CE. 1: lia. 1: exact A16. 1: exact AB. 1: exact ABB. 1: exact FRM. 1: exact RA.
      1: exact A8. 1: exact ASP. 1: exact AV. 1: exact FR1. 1: exact SC1.
      1: exact SREP1. 1: exact HP1. 1: exact ERR1. 1: exact AUX1.
      1: exact P0. 1: exact P8. 1: exact PCR'. 1: exact PBL. 1: exact FPLO.
      1: exact SW1. 1: exact PSW. 1: exact STW. 1: exact WH32. 1: exact PRA. }
    intros ms' HK. unfold pkinf_post in HK |- *. unfold ZSerPub.ser_inf_pub, ZSerPub.ser_zhead in *.
    cbv delta [DslBytes.byte] in HK |- *. rewrite <- ?app_assoc in HK. rewrite <- ?app_assoc.
    lazymatch goal with |- ?G => let T := type of HK in
      tryif constr_eq_nounivs G T then exact HK else (idtac "NEQ-GOAL" G; idtac "NEQ-HYP" T; fail 1 "pkinf: not syntactic") end.
  Qed.
End PKInf.
