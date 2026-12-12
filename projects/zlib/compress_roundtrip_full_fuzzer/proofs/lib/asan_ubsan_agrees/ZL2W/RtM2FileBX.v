(*          (          , G8e item 3, v6; the B twin of JK2's RtM2FileAX         ): m2_fileJKB from the v6 split B JK
   (RtM2FileFrontJKB); FSITE_F at (2 * fuel + 25) * wC with fstat / getcwd / errno / memcmp bounded at wC (team-lead
   RULED       ; their costs 0); OPNJ := the stream open at J (DiagIoIfaceJFB.open_implJF, RtOpenBXJK         's);
   EA := D_defs.ERRNO_A; LLIT / LEA := RtM2FileLlitB.llit_env / lea_env; EA_OK by computation.  NAMED (no BX instance
   yet, declared last): FSTATKX / GETCWDKX / ERRNOKX, the v6 front's fstat, getcwd and __errno_location at K, and
   MEMCMPKX, its bcmp at rta_memcmp_fspecJK (the B tree has no memcmp walk yet: no twin of A's            ,
   RtBcmpAXJK, RtBcmpFAXJK). *)
(*          (    s2.2 / s2.3): ERRNOKX and MEMCMPKX are no longer named: Lemma ERRNOK_F from ZL2W/RtErrnoBXJK (the
   B twin of JK3's RtErrnoAXJK) and Lemma MEMCMPK_F from                  (the B twin of JK2's RtBcmpFAXJK; the B tree
   has the memcmp walk W5B/A/N_cmp / N_cmpw, W5E/RtbaCmpA and ZL2W/RtBcmpBXJK); FSTATKX / GETCWDKX stay named. *)
(* [B14] d2: ISR_ENDA in RtRunEndKB 1.4's form, word for word (window pointer at state + 88, 1.3.1: + 72). *)
(* [B14]                         DEV d1 (         ): ISR_INITA is RtIinitBXJK 1.4's / RtRunInitKB 1.4's (                    ), word for word: RtIinitJ14B_cells.ibr_repR14 at IBR_ZALLOC / IBR_ZFREE / 0 in place of ibr_repR + iar_keptR. The ASan twin is g-residue's [A14] RtM2FileAX. *)
(** * ZL2W.RtM2FileBX — DRAFT d6 = r4 (       ,           ;           s2,        s4): MFK at B, m2_file_stmtJKB at the
      B AX instance.  r4: the B stacks are        's W5E/RtStkA (           ) and the run pair is             's
      RtRunInitKB / RtRunEndKB (          ), each premise named as       's MemBX d4 names it; no Module alias (         
      s2: every name is fully qualified).  Below, d5's header (its NAMED list now reads: the stacks and the run pair are
      CLOSED; NL_HRE / NL_MNRI are closed at the run pair's costs; ri_bB / NL_HRI stay, ctabbx section 2 r2b).
      DRAFT d5 (       ,           ;           s2): MFK at B, m2_file_stmtJKB at the B AX instance
      over RT := W5E's RTBA, the B twin of               's RtM2FileAX (               ).  NEW.
    [m2_fileBX]: RtM3DefsJKB.m2_file_stmtJKB at the B instance (env := RtEnvBX.envAX at (slot5_B, rt_cstatic, flag5_B,
    allowBA), frameAX / clientAX / ffrAX / ffrelAX / ffcellsAX / ffheldAX, glk := RtEnvBXLawsJK2.glk2), e := reffA,
    z := rzc_specA cu u2win, fscost := RtCostTabBX.fscost_tab ri_bB, hneed := RtCostTabBX.hneed_tab.  It is        's
    RtM2FileJKB.m2_fileJKB (        ) with its Section discharged as FileAX discharges U7's, B names throughout, in
          's RtM2MemBX d3 (         3e96bdf6) style: the same instance, law texts, cost table and named-premise names.
    Closed here: the laws (       's RtLawsRtbaXB / X2B / B at rt_cstatic, the generic AXL_* laws), the run core
    (RtM2KitB2.rcore_cA_xport, RtLawsRtbaB.RCC_AX), the K bridges of malloc / free (            's RtMallocKBX /
    RtFreeKBX,          ), memchr (unit-d's RtMemchrBXJK,       ), stream_done / shclr (      's RtStreamDoneKB /
    RtShclrKBX), fsfree (       's RtFsfreeKBX), DSTEPFK (          's RtM2DStepFJKB rta_deflate_step_file_cJK over
    DEFLATEK / ICKF, with FSTAB / FHOME at fcmpA as RtDStepFAXJK proves them at A), FSITE (g-residue's
    RtCostSitesBX.FSITE_of), FNEED and HRPOT by arithmetic, CHKM_R at       's RtMemsetBXJK.chkmAX (as FileAX).
    NAMED, each with its A source and owner; when its B text lands it is closed by `exact` (the statement keeps its
    shape):
    - the B stacks (W5D RtStkA at B;        's B export spec): Variables cstkB hstkB fcstkB fsstkB zstkB icstkB and
      NL_MSTK / NL_FRSTK / NL_FCSTK / NL_FSSTK / NL_HSD / NL_HDS (as MemBX, plus the malloc / free depths and the
      file callees' NL_FCSTK : RT_STACK <= fcstkB, A: RtStkA.fcstkA, from which memchr's 2208 / memcpy's 2224 / open's
      and close's 128 follow);
    - run_init's / run_end's K bridges (            's RtRunInitKB / RtRunEndKB): NL_RUNINITK / NL_RUNENDK with
      cost_riB / need_riB / cost_reB;
    - the B table's section 2 (g-residue): ri_bB with NL_HRI / NL_HRE, NL_MNRI (as MemBX);
    - the file callees' K bridges, every one at B now: memcpy (d3,        's RtMemcpyKBX, reloc of RtMemcpyKAX), open /
      close (d4,        's RtOpenBXJK / RtCloseBXJK, relocs of mmap-port's        texts over        's DiagIoIfaceJB /
      W5E DrvErrnoA), read (d5,        's RtReadBXJK over        's carry of the read chain: W5B/GzA IcptGz / I_readHw
      / I_readHw2 / I_readHe / I_readH, ZL2W JLiftIoB / DiagIoJHB); their premises are named as FileAX names them at
      A: CHKOK, ERRNS, OPNJ, READJH, CLSJ;
    - the inflate rep (A: g-residue's RtIRepAX): abstract isr / isown with ISR_K (as MemBX) and NL_ISOWN (A:
      RtIRepAX.isownA_len);
    - DEFLATEK (the file form) and ICKF with their rows (A r2: RtcaDeflTop's file top; the B deflate chain), named as
      in FileAX r2 / MemBX: cost_deflate cneed_deflate dpot need_icf ipot nmw nmx, HNW HND IP0 DP0 HNMX HPOT NPOT52. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP MState Mem Frame Cells Step Exec ImageA RzCPS
  Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs RtM2DefsB RtM2MemDefsB
  RtM2FileDefs RtM2FileDefsB RtM2DStepFileDefs RtM2DStepFileDefsB RtM3DefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2CoreB RtM2FsFFB RtM2FileB RtEnvLawsJ2B RtM2KitB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2 RtM3DefsJKB RtM2FileJKB.
(*          (v6): the split B JK's second half, the stream open, the literals' and errno cell's instance lines *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2FileFrontJKB DiagIoIfaceJFB RtM2FileLlitB UB_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2DefsJKB RtM2FileDefsJKB RtM2MemDefsJKB RtM2DStepFileDefsJKB
  RtM2FsEJKB RtM2ZDefsJKB RtM2ICGenDefsJKB RtM2DStepFJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB RtLawsRtbaXB RtLawsRtbaX2B RtCostTabBX RtCostSitesBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtErrnoBXJK RtBcmpFBXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaCmpA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtMallocKBX RtFreeKBX RtMemchrBXJK RtStreamDoneKB RtFsfreeKBX
  RtShclrKBX RtMemsetBXJK RtMemcpyKBX RtOpenBXJK RtCloseBXJK RtReadBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM0DRepB RtDsrKeepB RtDeflInpBX.
(* r4:             's run pair (          ) and        's B stacks (           ); the run pair's premises read as in
         's MemBX d4 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtRunInitKB RtRunEndKB RtIinitJB RtDendBXJK RtIendBXJK RtIinitJ14B_cells.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memchrw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** ** the callee costs at the instance (each the least its bridge allows; FileAX's, with malloc's / free's as
    RtRunInitKA / RtRunEndKA define them at A) *)
Definition cost_maF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (n : Z) : Z := mcost n.
Definition need_maF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (n : Z) : Z := 1.
Definition cost_frF (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (p : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (n : Z) : Z := 0.
Definition cost_mchF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (A c0 : Z) (xs : list Z) : Z := 0.
Definition cost_mcpF (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (p : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (k off S : Z) (xs : list Z) : Z := 0.
Definition cost_opF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (p : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (k : Z) (xs : list Z) : Z := 0.
Definition cost_rdF (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (k fd want : Z) : Z := 0.
Definition cost_clF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (fd : Z) : Z := 0.
Definition cost_ffF (c : rcX) (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (FF : Z) : Z := 0.
Definition cost_scF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (A : Z) : Z := 0.
Definition cost_sdF {Rn : Type} (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (r : Rn) (R PL total : Z) : Z := 0.
(*          (v6): the front's fstat / getcwd / errno / memcmp *)
Definition cost_fsF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (fd ST : Z) : Z := 0.
Definition cost_gcF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (B : Z) : Z := 0.
Definition cost_erF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (x : word) : Z := 0.
Definition cost_mcmpF (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (A B : Z) (xs ys : list Z) : Z := 0.

Lemma mcost_nnF : forall n, 0 <= mcost n.
Proof. intros n. unfold mcost. destruct (Z.leb_spec n 64512); lia. Qed.

(** malloc's cost within the B table's block bound (A: RtCostSitesAX section 2's HMA_AX) *)
Lemma HMA_F : forall O n, 0 <= n -> cost_maF O n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_MB n.
Proof. intros O n Hn. unfold cost_maF, mcost, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_MB. destruct (Z.leb_spec n 64512); lia. Qed.

Section M2FileBX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.PState.

(**        's export header (as MemBX / FileAX) *)
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).

(** NAMED as at A: the client statics are client statics (CstaticNeA.KCS_ne) *)
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.
(** the runtime's malloc / free cores, chain forms (RtMallocKBX / RtFreeKBX), as at A (A5InstA's instance) *)
Hypothesis MALLCH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.malloc_coreJch step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREECH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.free_coreJch step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_free_k.
(** r4: the run pair's runtime premises, as       's MemBX d4 (and MemAX / FileAX at A) name them *)
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.vmgrow_stable MR RTBA.
Hypothesis MALLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.malloc_coreJ step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.free_coreJ step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_free_k.

(** the inflate stream rep, abstract (as MemBX d4; A: g-residue's RtIRepAX.isrA), its keep, its block count, and the
    run pair's init / end forms of it (MemBX d4's ISR_INITA / ISOWN_A / ISR_ENDA, word for word) *)
Variable isr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.ibr_wb_ok wb ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIinitJ14B_cells.ibr_repR14 m S A wb OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.IBR_ZALLOC OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.IBR_ZFREE 0 ->
  (* [B14] no kept bytes at 1.4 *)
  Z.of_nat (length junk) = 7176 ->
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.ibr_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_adler (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.iz_z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.zi_init_wb wb))))]) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.ichunk_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.haII A 7176 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.istrm_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.haII S -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart S 112 A 7176 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.sh_apart S A 7176 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.sh_apart S S 112 ->
  isr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.iW (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.fit 7176 (map bv_unsigned junk)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.iW j (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.bA A, A) wb) = [((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.bA A, A), 7176)].
Hypothesis ISR_K : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.
Hypothesis ISOWN_LEN : forall is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA, (length (isown is) <= 2)%nat.
Hypothesis ISR_ENDA : forall (is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zIS zA) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte), isr is m S ->
  rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.zs_pub ni ai ti no ao to p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.ii_s is = ps
    /\ rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR.ibr_strmF ni ai ti no ao to p1 p2 msgp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps) jdt adl jrs)
    /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps) [C8 (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps mod 8 = 0
    /\ ((exists (pw : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (nw : Z), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.ii_w is = Some pw
           /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pw))] /\ 0 <= nw
           /\ Permutation (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (isown is)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pw, nw); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps, 7176)])
        \/ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.ii_w is = None /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (isown is)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ps, 7176)])).

(** the instance *)
Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA).
Local Notation dsrR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr).
Local Notation dsownR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr).
Local Notation rcoreR := (RtM2CoreB.rcore_cA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr dsrR isr).
Local Notation rownR := (rown_c zA dsownR isown).
Local Notation chkmB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMemsetBXJK.chkmAX RTBA (St := St)).

(** r4: the B stacks,        's W5E/RtStkA (           ), at A's identifiers; each depth a bridge reads is one of its
    lemmas (               table), fcstkA's RT_STACK by its definition (112 + RT_STACK) *)
Local Notation cstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA.
Local Notation hstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA.
Local Notation fcstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA.
Local Notation fsstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.
Local Notation zstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.zstkA.
Local Notation icstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.icstkA.
Lemma MSTK_F : RT_STACK <= cstkB RCMalloc.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.MSTK_B. Qed.
Lemma FRSTK_F : RT_STACK <= cstkB RCFree.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.FSTK_B. Qed.
Lemma FCSTK_F : RT_STACK <= fcstkB.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA. lia. Qed.
Lemma FSSTK_F : 208 <= fsstkB.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HFS_B. Qed.
Lemma HSD_F : 16 <= hstkB HStreamDone.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HSD_A. Qed.
Lemma HDS_F : 0 <= zstkB ZDeflate /\ 0 <= icstkB /\ 272 + zstkB ZDeflate <= hstkB HDeflateStep
  /\ 272 + icstkB <= hstkB HDeflateStep.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HDS_B. Qed.

(** r4: run_init's / run_end's costs and need are             's RtRunInitKB / RtRunEndKB's (as       's MemBX d4; A:
    RtRunInitKA.cost_riAX / need_riAX, RtRunEndKA.cost_reAX).  NAMED: the B table's section 2 (g-residue r2b): the run
    budget ri_bB and HRI (A: RtCostSitesAX's ri_bAX / HRI_AX), as MemBX d4 *)
Local Notation cost_riB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.cost_riAX.
Local Notation need_riB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.need_riAX.
Local Notation cost_reB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.cost_reAX cu u2win isown).
Variable ri_bB : rt_plan -> Z.
Hypothesis NL_HRI : forall O pl R PL, cost_riB O pl R PL <= ri_bB pl.
(** HRE at run_end's B cost (MemBX d4's HRE_M, as RtCostSitesAX.HRE_AX) *)
Lemma HRE_F : forall O r R PL fin, cost_reB O r R PL fin <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.cost_reAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.cost_frAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDendBXJK.dend_costAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIendBXJK.iend_costAX.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL. cbv. discriminate.
Qed.
(** run_init's need fits the B table (need_riAX = 9 <= hneed_tab = 54; MemBX d4's MNRI_M) *)
Lemma MNRI_F : forall (pl : rt_plan) R PL, need_riB [] pl R PL <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab.
Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.need_riAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab. lia. Qed.
(** run_init's checked range moves down a frame push (MemBX d4's / FileAX's CHKM_MOVE, at chkmB) *)
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmB c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmB c s m' sp' A' n'.

(** d3: memcpy's checked range at RTBA (RtMemcpyKBX's CHKOK; named as FileAX names it at A) *)
Hypothesis CHKOK : forall Σ m p n, ART RTBA Σ m -> 0 <= n <= 2^40 -> (0 < n -> acc psegs m p n /\ rng_class RTBA Σ p n) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMemcpyKBX.IQK.chk_ok m p n.

(** d4 / d5: NAMED as at A (FileAX's ERRNS / OPNJ / READJH / CLSJ): the client statics miss the errno cell
    (CstaticNeA.ERRNS_ne), and the open / read / close implementations (unit-d's J impls; mmap-port) *)
Hypothesis ERRNS : forall a, rt_cstatic a -> ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4).
(*          (v6): the harness's STREAM open at J (RtOpenBXJK e8ab44b4's OPNJ) *)
Hypothesis OPNJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJFB.open_implJF step nexit silent MR RTBA St.
Hypothesis READJH : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtReadBXJK.DXJ.read_implJH step nexit silent MR RTBA St.
Hypothesis CLSJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.DIJ.close_implJ step nexit silent MR RTBA St.

(** NAMED (A r2: RtcaDeflTop's file top; the B deflate chain): deflate's file-form K spec, the IcF instance ICKF and
    the cost table's rows (FileAX r2's ICKF / HNW / IP0 / IPB / NPOT52, MemBX's HND / DP0 / HNMX / HPOT) *)
Variable cost_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS zA -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z * zDS zA * Z * list Z -> Z.
Variable cneed_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS zA -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable dpot : zDS zA -> Z.
Variable need_icf : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun zA -> Z -> Z -> Z -> Z.
Variable ipot : zIS zA -> Z.
Variable nmw : Z.
Variable nmx : Z.
Hypothesis DEFLATEK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2ZDefsJKB.rta_deflate_spec_fileJK step nexit silent MR RTBA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstkB dsrR
  dsownR glkR cost_deflate cneed_deflate ffrR ffheldR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX dpot.
Hypothesis ICKF : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2ICGenDefsJKB.ic_gen_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR dsrR isr dsownR isown icstkB
    glkR need_icf ffrR ffheldR ipot nmw
    (fun r s m R => es_relA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (m_es zA r) 0 m R /\ fcmpA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Hypothesis HNW : nmw <= nmx.
Hypothesis HND : forall O1 O2 pq kq ds S0 P Q room fl din p1 p2,
  cneed_deflate O1 O2 pq kq ds S0 P Q room fl din p1 p2 <= nmx.
Hypothesis IP0 : forall is, 0 <= ipot is.
Hypothesis DP0 : forall ds, 0 <= dpot ds.
Hypothesis HNMX : nmx <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Hypothesis HPOT : forall r : mrun zA, dpot (m_ds zA r) + ipot (m_is zA r) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Hypothesis NPOT52 : forall Obs pl fuel2 (r2 : mrun zA) R PL MV2,
  2 + Z.of_nat (length (rownR r2)) + need_icf Obs pl fuel2 r2 R PL MV2 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab.
(**          (v6): the front's fstat and getcwd at K, NAMED: no BX instance yet (open items); declared last, so
    m2_fileBX takes them after NPOT52.           (    s2.2 / s2.3): __errno_location's and bcmp's are no longer named:
    Lemmas ERRNOK_F (RtErrnoBXJK, the B twin of JK3's RtErrnoAXJK) and MEMCMPK_F (RtBcmpFBXJK, the B twin of JK2's
    RtBcmpFAXJK) below, as A's RtM2FileAX *)
Hypothesis FSTATKX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_fstat_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  (fun _ => fcstkB) glkR cost_fsF ffrR ffheldR.
Hypothesis GETCWDKX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_getcwd_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  (fun _ => fcstkB) glkR cost_gcF ffrR ffheldR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A.

(** ** 0. The B instance facts: the laws at rt_cstatic (       's B twins, as MemBX) *)
Lemma LAWS_F : env_laws psegs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LAWS_X rt_cstatic). Qed.
Lemma CLAWS_F : client_laws envR frameR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.CLAWS_X rt_cstatic). Qed.
Lemma L_cown_F : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  envR c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> clientR c s fp A n.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cown (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
           (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA).
Qed.
Lemma LSP_F : law_sha_place envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LSP_X rt_cstatic). Qed.
Lemma LSA_F : law_sha_apart envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LSA_X rt_cstatic). Qed.
Lemma LSE_F : law_sha_env envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LSE_X rt_cstatic). Qed.
Lemma LSO_F : law_sha_owned OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LSO_X2 rt_cstatic). Qed.
Lemma LSFREE_F : law_sha_free envR frameR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LSFREE_X2 rt_cstatic). Qed.
Lemma LFP_F : law_ff_place envR ffrR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LFP_X rt_cstatic). Qed.
Lemma LF8_F : law_ffheld_frame envR frameR ffcellsAX ffheldR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LF8_X rt_cstatic). Qed.
Lemma LF9_F : law_ffcells_apart envR clientR ffrR ffcellsAX.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LF9_X rt_cstatic). Qed.
Lemma JLAWS_F : forall k R, RtEnvLawsJ2B.env_lawsJ2 RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR clientR ffrR (glkR k R).
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.JLAWS_X rt_cstatic). Qed.
Lemma LSOWN_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsFFB.law_sha_own_ff envR frameR ffrR.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsFFB.law_sha_own_ff. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LSOWN_ff_X2 rt_cstatic). Qed.
Lemma LOU_F : RtM2FileB.law_own_unsha OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LOU_X2 rt_cstatic). Qed.
Lemma LA7_F : law_sha_own_apart OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LA7_X2 rt_cstatic). Qed.
Lemma L_cmono_F : forall c s (sp sp' : word) a n,
  clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> clientR c s sp' a n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cmono St). Qed.
Lemma LSF_F : law_sha_frame frameR clientR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_sha_frame St). Qed.
Lemma LFC_F : law_ff_client clientR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_ff_client St). Qed.
Lemma LFF_F : law_ff_frame frameR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_ff_frame St). Qed.
Lemma GLKM_F : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo -> glkR k' R Σ c s m O sp tp lo.
Proof.
  intros k k' R Σ c s m O sp tp lo HK H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.glk2_mono _ _ _ _ _ _ _ _ _ _ _ k k' R R Σ c s m O sp tp lo HK (Z.le_refl R) H).
Qed.
Lemma L_fclient_F : forall c s s' (m m' : mem) sp X a n,
  frameR c s s' m m' sp X -> clientR c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ clientR c s' sp a n.
Proof.
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

(** the run core: the deflate rep's keep (      's RtDsrKeepB), the transport (RtM2KitB2), RCC (RtLawsRtbaB) *)
Lemma DSRK_F : forall ds (m m' : mem) S, dsrR ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (dsownR ds)) m m' -> dsrR ds m' S.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDsrKeepB.dsrA_keep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr). Qed.
Lemma RCX_F : rcore_xportA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr rcoreR rownR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2KitB2.rcore_cA_xport zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr dsrR isr dsownR isown DSRK_F ISR_K). Qed.
Lemma RCE_F : rcore_es zA rcoreR.
Proof. intros r es s m R PL H. exact H. Qed.
Lemma ROE_F : rown_es zA rownR.
Proof. intros r es. reflexivity. Qed.
Lemma RCC_F : forall c r s s' m m' sp X R PL,
  rcoreR r s m R PL -> frameR c s s' m m' sp X -> clientR c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rownR r)) m m' ->
  rcoreR r s' m' R PL.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.RCC_AX cu u2win dsrR isr dsownR isown DSRK_F ISR_K). Qed.

(** run_init's checked range from the arm, at chkmAX (FileAX's CHKM_R_F, at W5E's RtcGlueA) *)
Lemma CHKM_R_F : forall c s m (sp : word) A n FRx, 0 <= n <= 2 ^ 40 ->
  ((bv_unsigned sp <= A /\ A + n + 16 <= UTOP)
   \/ (ffrR c s FRx /\ ffheldR c s m FRx /\ FRx <= A /\ A + n <= FRx + rta_ff_size - 8)) ->
  chkmB c s m sp A n.
Proof.
  intros c s m sp A n FRx HN [(H1 & H2)|((EF & _) & (EF2 & Σ0 & A0 & F0 & _) & H3 & H4)].
  - split; [lia|]. right. left. unfold USTACK_TOP, UTOP in *. lia.
  - split; [lia|]. right. right. right. subst FRx.
    split; [lia|]. split; [lia|]. intros Σ HA.
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.ART_fr_det_RTBA Σ Σ0 m HA A0), F0. left. reflexivity.
Qed.

(** ** 1. The K bridges at the instance *)
Local Ltac rt_facts :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.AF_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.AXF_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.ART_fr_det_RTBA| exact KCS| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KS_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KC_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.K5_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KSH_RTBA| exact MALLCH| exact FREECH| exact MR_mat
        | exact MSTK_F| exact FRSTK_F| exact FCSTK_F| exact FSSTK_F| exact HSD_F| exact CHKOK
        | exact ERRNS| exact OPNJ| exact READJH| exact CLSJ| (cbv beta; pose proof FCSTK_F; unfold RT_STACK in *; lia)
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_place_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ART_live_disj_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_ff_apart_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ART_user_write_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ARTM_ms_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_shw| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ic
        | (intros Σ m H; pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ic Σ m H) as IC; tauto)
        | (intros Σ m f H S; exact (proj1 (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA Σ m f H S))))
        | (intros; unfold cost_maF; lia)
        | (intros; unfold need_maF; lia)
        | (intros; unfold cost_frF, cost_mchF, cost_mcpF, cost_opF, cost_rdF, cost_clF, cost_ffF, cost_scF,
             cost_fsF, cost_gcF, cost_erF, cost_mcmpF; lia)
        (*          (    s2.3): the bcmp walk's runtime cells (AF_CMP) and its stack budget (MSTKC), as FileAX's *)
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaCmpA.rtba_icells_cmp
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA RT_STACK]; lia) ].

Lemma MALLOCK_F : RtM2DefsJKB.rta_malloc_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR cstkB glkR
  cost_maF need_maF ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMallocKBX.rta_malloc_AXJK; rt_facts. Qed.

Lemma FREEK_F : RtM2DefsJKB.rta_free_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR cstkB glkR
  cost_frF ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtFreeKBX.rta_free_AXJK; rt_facts. Qed.

Lemma MEMCHRK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_memchr_cspecJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR fcstkB
  glkR cost_mchF ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMemchrBXJK.rta_memchr_AXJK; rt_facts. Qed.

(** d3: memcpy's K bridge at B,        's RtMemcpyKBX (as FileAX's MEMCPYK_F over RtMemcpyKAX) *)
Lemma MEMCPYK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_memcpy_cspecJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR fcstkB
  glkR cost_mcpF ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMemcpyKBX.rta_memcpy_AXJK; rt_facts. Qed.

(** d4: open's and close's K bridges at B,        's RtOpenBXJK / RtCloseBXJK (as FileAX's OPENK_F / CLOSEK_F) *)
Lemma OPENK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_open_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR
  (fun _ => fcstkB) glkR cost_opF.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenBXJK.rta_open_AXJK; rt_facts. Qed.

Lemma CLOSEK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_close_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR
  (fun _ => fcstkB) glkR cost_clF.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.rta_close_AXJK; rt_facts. Qed.

(** d5: read's K bridge at B,        's RtReadBXJK (as FileAX's READK_F) *)
Lemma READK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_read_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR
  (fun _ => fcstkB) glkR cost_rdF.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtReadBXJK.rta_read_AXJK; rt_facts. Qed.

Lemma SDONEK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_stream_done_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  hstkB rcoreR rownR glkR cost_sdF ffrR ffheldR.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStreamDoneKB.rta_stream_done_KA;
    first [exact MR_mat| exact DSRK_F| exact ISR_K| exact HSD_F| (intros; unfold cost_sdF; lia)].
Qed.

Lemma FSFREEK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsEJKB.rta_fsfree_specJKe RTBA envR frameR ffrR fsstkB ffrelR ffcellsAX ffheldR glkR cost_ffF.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtFsfreeKBX.rta_fsfree_AXJKe; first [exact FSSTK_F| (intros; unfold cost_ffF; lia)]. Qed.

(** r4: run_init's and run_end's K bridges at B,             's RtRunInitKB / RtRunEndKB (          ), as       's
    MemBX d4's RUNINITK_M / RUNENDK_M *)
Lemma RUNINITK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_run_init_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  hstkB rcoreR rownR glkR cost_riB need_riB chkmB ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.rta_run_init_KA; first [assumption| exact DSRK_F]. Qed.
Lemma RUNENDK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_run_end_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA envR frameR clientR
  hstkB rcoreR rownR glkR cost_reB ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.rta_run_end_KA; first [assumption| exact DSRK_F]. Qed.

Lemma SHCLRK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsEJKB.rta_shclr_specJKe RTBA envR frameR clientR fsstkB glkR cost_scF.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtShclrKBX.rta_shclr_AXJKe; intros; unfold cost_scF; lia. Qed.

(**          (    s2.2): the errno cell's K spec at the instance (RtErrnoBXJK, the B twin of JK3's RtErrnoAXJK), in
    place of the former Section hypothesis ERRNOKX (A:        's ERRNOK_F in RtM2FileAX) *)
Lemma ERRNOK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_errno_specJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR (fun _ => fcstkB) glkR cost_erF
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtErrnoBXJK.errno_specJK_AX2; rt_facts. Qed.

(**          (    s2.3): the file mode's bcmp at the instance (RtBcmpFBXJK, the B twin of JK2's RtBcmpFAXJK), in place
    of the former Section hypothesis MEMCMPKX (A:           's MEMCMPK_F in RtM2FileAX); AF_CMP is
    W5E/RtbaCmpA.rtba_icells_cmp *)
Lemma MEMCMPK_F : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_memcmp_fspecJK step nexit silent MR RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR cstkB glkR cost_mcmpF ffrR ffheldR
  UB_rt_entry_file.lffb_sys UB_rt_entry_file.lffb_proc.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBcmpFBXJK.rta_memcmp_fAXJK; rt_facts. Qed.

(**          (v6): the errno cell: a nonzero, 4-aligned int (RtM2FileJKB's EA_OK at D_defs.ERRNO_A) *)
Lemma EA_OK_F : 0 < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A mod 4 = 0
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4 <= 2 ^ 64.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileLlitB.ea_ok_B. Qed.

(**          (v6): the two .rodata literals and the errno cell addressable at every envR state (RtM2FileLlitB's
    lines through envAX's ART, as JK2's LLIT_F at A) *)
Lemma LLIT_F : forall c s m O sp tp lo, envR c s m O sp tp lo ->
  acc psegs m UB_rt_entry_file.lffb_sys 3 /\ acc psegs m UB_rt_entry_file.lffb_proc 4.
Proof.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileLlitB.llit_env (St := St) envR).
  intros c s m O sp tp lo [B HB]. exists (fst B). exact (proj1 (RtbArA.art_rtba_rtb B m (proj1 HB))).
Qed.

Lemma LEA_F : forall c s m O sp tp lo, envR c s m O sp tp lo ->
  acc psegs m OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A 4.
Proof.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileLlitB.lea_env (St := St) envR).
  intros c s m O sp tp lo [B HB]. exists (fst B). exact (proj1 (RtbArA.art_rtba_rtb B m (proj1 HB))).
Qed.

(** ** 2. The cost side: FSITE at the B table (RtCostSitesBX.FSITE_of, rpb = rps = 0), FNEED by arithmetic *)
Lemma FSITE_F : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wC wL wP : Z, (0 <= wL <= wC) /\ 0 <= wP
    /\ wP + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL + 2 * Z.of_nat fuel * wL + 25 * wC <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.fscost_tab ri_bB pl fuel data
    /\ (forall O, cost_maF O RT_PIECE_MAX <= wC)
    /\ (forall O, cost_maF O (rlen data + 1) <= wP)
    /\ (forall O1 O2 p n, cost_frF O1 O2 p n <= wC)
    /\ (forall O A c0, cost_mchF O A c0 data <= wC)
    /\ (forall O1 O2 p k off S, cost_mcpF O1 O2 p k off S data <= wC)
    /\ (forall O p k, cost_opF O p k data <= wC)
    /\ (forall O1 O2 b k fd want, 0 <= want <= RT_PIECE_MAX -> cost_rdF O1 O2 b k fd want <= wL)
    /\ (forall O fd, cost_clF O fd <= wC)
    /\ (forall O R PL, cost_riB O pl R PL <= wC)
    /\ (forall O (r : mrun zA) R PL total, cost_sdF O r R PL total <= wC)
    /\ (forall O r R PL fin, cost_reB O r R PL fin <= wC)
    /\ 0 * RT_PIECE_MAX + 0 <= wL
    /\ (forall c0 O FF, cost_ffF c0 O FF <= wC)
    /\ (forall O A, cost_scF O A <= wC)
    (*          (v6): fstat, getcwd, errno, memcmp *)
    /\ (forall O fd ST, cost_fsF O fd ST <= wC)
    /\ (forall O B, cost_gcF O B <= wC)
    /\ (forall O x, cost_erF O x <= wC)
    /\ (forall O A B xs ys, cost_mcmpF O A B xs ys <= wC).
Proof.
  intros pl fuel data.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostSitesBX.FSITE_of with (z := zA) (ri_b := ri_bB) (cost_rta_malloc_spec := cost_maF)
            (cost_rta_free_spec := cost_frF) (cost_rta_memchr_cspec := cost_mchF)
            (cost_rta_memcpy_cspec := cost_mcpF) (cost_rta_open_spec := cost_opF) (cost_rta_read_spec := cost_rdF)
            (cost_rta_close_spec := cost_clF) (cost_rta_run_init_spec := cost_riB)
            (cost_rta_stream_done_spec := cost_sdF) (cost_rta_run_end_spec := cost_reB)
            (cost_rta_fsfree_spec := cost_ffF) (cost_rta_shclr_spec := cost_scF)
            (cost_rta_fstat_spec := cost_fsF) (cost_rta_getcwd_spec := cost_gcF) (cost_rta_errno_spec := cost_erF)
            (cost_rta_memcmp_spec := cost_mcmpF)
            (rpb := 0) (rps := 0) (nmd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL) (rpmax := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL).
  all: first
    [ reflexivity
    | lia
    | exact HMA_F
    | exact NL_HRI
    | exact HRE_F
    | (intros; unfold cost_sdF, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL; lia)
    | (intros; unfold cost_frF, cost_mchF, cost_mcpF, cost_opF, cost_rdF, cost_clF, cost_ffF, cost_scF, cost_fsF, cost_gcF,
         cost_erF, cost_mcmpF, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL;
       lia)
    | (intros; cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL; lia) ].
Qed.

Lemma dsownB_len_F : forall ds : zDS zA, (length (dsownR ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

Lemma rown_len_F : forall r, (length (rownR r) <= 9)%nat.
Proof.
  intros r. unfold rown_c. rewrite !length_app. cbn [length].
  pose proof (dsownB_len_F (m_ds zA r)). pose proof (ISOWN_LEN (m_is zA r)). lia.
Qed.

(** deflate_step's need on the file is the room the run's owned blocks leave; the run potential is dpot + ipot *)
Definition need_dsF (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (Obs : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (pl : rt_plan) (fuel : nat)
  (r : mrun zA) (R PL Q : Z) (p : list Z) (fl room : Z) (pb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (kb : Z) : Z :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab - 2 - Z.of_nat (length (rownR r)).
Definition rpotF (r : mrun zA) : Z := dpot (m_ds zA r) + ipot (m_is zA r).

Lemma FNEED_F : forall (pl : rt_plan) (fuel : nat),
  (forall n, need_maF [] n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab)
  /\ (forall r n, Z.of_nat (length (rownR r)) + need_maF (rownR r) n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab)
  /\ (forall r p k n, 1 + Z.of_nat (length (rownR r)) + need_maF ((p, k) :: rownR r) n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab)
  /\ (forall R PL, need_riB [] pl R PL <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab)
  /\ (forall fd eb Ob fuel' r R PL Q p fl room pb kb, (fuel' <= fuel)%nat ->
        2 + Z.of_nat (length (rownR r)) + need_dsF fd eb Ob pl fuel' r R PL Q p fl room pb kb <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab).
Proof.
  intros pl fuel. unfold need_maF, need_dsF, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab.
  split; [intros; lia|]. split; [intros r n; pose proof (rown_len_F r); lia|].
  split; [intros r p k n; pose proof (rown_len_F r); lia|]. split; [intros; apply MNRI_F|].
  intros; lia.
Qed.

Lemma HRPOT_F : forall r, 0 <= rpotF r <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Proof.
  intros r. unfold rpotF. pose proof (DP0 (m_ds zA r)). pose proof (IP0 (m_is zA r)). pose proof (HPOT r). lia.
Qed.

(** ** 3. DSTEPFK at B:           's RtM2DStepFJKB over DEFLATEK / ICKF (as RtDStepFAXJK at A), FSTAB / FHOME at
    fcmpA (RtDStepFAXJK's fcmpA_stableA / fcmpA_home, at RtM2KitB2) *)
Lemma fcmpB_stable : forall fd eb, fcmp_stableA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (fcmpA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr fd eb) [(eb, RT_PIECE_MAX)].
Proof.
  intros fd2 eb. unfold fcmp_stableA.
  intros r r' s s' m m' R ((buf & EB) & A0 & A1 & W) E K.
  split; [exists buf; rewrite E; exact EB|]. split; [exact A0|]. split; [exact A1|].
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2KitB2.wr_at_keeps_rA _ m m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr eb) RT_PIECE_MAX (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr eb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr eb + RT_PIECE_MAX));
    [exact K| left; reflexivity| lia| lia| exact W].
Qed.

Lemma fcmpB_home : forall fd eb, fcmp_home zA (fcmpA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr fd eb) [(eb, RT_PIECE_MAX)].
Proof.
  intros fd2 eb. unfold fcmp_home.
  intros r s m R fd' eb' buf ((buf0 & E0) & _) E. rewrite E0 in E. injection E as H1 H2 H3.
  rewrite <- H2. left. reflexivity.
Qed.

Lemma NPOT_F : forall fd eb Obs pl fuel r R PL Q p fl room pb kb fuel2 r2 MV2,
  Z.of_nat (length (rownR r2)) + need_icf Obs pl fuel2 r2 R PL MV2
  <= Z.of_nat (length (rownR r)) + need_dsF fd eb Obs pl fuel r R PL Q p fl room pb kb.
Proof. intros. unfold need_dsF. pose proof (NPOT52 Obs pl fuel2 r2 R PL MV2). lia. Qed.

Lemma DSTEPFK_F : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2DStepFileDefsJKB.rta_deflate_step_file_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
    hstkB rcoreR rownR (fcmpA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr fd eb) [(eb, RT_PIECE_MAX)] glkR (need_dsF fd eb) ffrR ffheldR rpotF 0 0
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Proof.
  intros fd eb.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2DStepFJKB.rta_deflate_step_file_cJK step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr rcX
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.JM_evt step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ARTM_ms_RTBA MR_mat)
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstkB hstkB dsrR isr dsownR isown icstkB
           (fcmpA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr fd eb) [(eb, RT_PIECE_MAX)] (fcmpB_stable fd eb) (fcmpB_home fd eb)
           LAWS_F OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.MON_RTBA DSRK_F ISR_K
           L_cmono_F (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cstate St) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_csub St)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ART_live_disj_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_ff_apart_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ART_user_write_RTBA)
           L_cown_F
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_fdrop2 _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA)
           LSE_F LSF_F LSO_F LSP_F LSA_F CLAWS_F HDS_F
           glkR ffrR ffheldR ffcellsAX LFF_F LF8_F LF9_F JLAWS_F GLKM_F
           cost_deflate cneed_deflate dpot need_icf ipot nmw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX DEFLATEK (ICKF fd eb) nmx HNW HND IP0 DP0
           rpotF 0 0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL (fun r => eq_refl) (Z.le_refl 0) (Z.le_refl 0) HNMX (need_dsF fd eb) (NPOT_F fd eb)).
Qed.

(** ** 4. MFK at B *)
Theorem m2_fileBX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3DefsJKB.m2_file_stmtJKB step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA envR frameR clientR cstkB hstkB
  fcstkB fsstkB ffrR ffrelR ffcellsAX ffheldR glkR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.fscost_tab ri_bB) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win KCS MALLCH FREECH MR_P MALLC FREEC isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA ri_bB NL_HRI CHKM_MOVE CHKOK ERRNS OPNJ READJH CLSJ cost_deflate cneed_deflate dpot need_icf ipot nmw nmx DEFLATEK ICKF HNW HND IP0 DP0 HNMX HPOT NPOT52 FSTATKX GETCWDKX.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileFrontJKB.m2_fileJKB with (rcore := rcoreR) (rown := rownR)
            (cost_rta_malloc_spec := cost_maF) (need_rta_malloc_spec := need_maF)
            (cost_rta_free_spec := cost_frF) (cost_rta_memchr_cspec := cost_mchF)
            (cost_rta_memcpy_cspec := cost_mcpF) (cost_rta_open_spec := cost_opF) (cost_rta_read_spec := cost_rdF)
            (cost_rta_close_spec := cost_clF) (cost_rta_run_init_spec := cost_riB)
            (need_rta_run_init_spec := need_riB) (cost_rta_stream_done_spec := cost_sdF)
            (cost_rta_run_end_spec := cost_reB)
            (need_rta_deflate_step_file_spec := need_dsF) (cost_rta_fsfree_spec := cost_ffF)
            (cost_rta_shclr_spec := cost_scF) (chkm := chkmB)
            (cost_rta_fstat_spec := cost_fsF) (cost_rta_getcwd_spec := cost_gcF) (cost_rta_errno_spec := cost_erF)
            (cost_rta_memcmp_spec := cost_mcmpF) (EA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A)
            (rpot := rpotF) (rpb := 0) (rps := 0) (nmd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL) (rpmax := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL).
  all: first
    [ exact LF8_F| exact LF9_F| exact LAWS_F| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.MON_RTBA| exact CLAWS_F| exact L_cmono_F| exact L_cown_F
    | exact LSP_F| exact LSA_F| exact LSOWN_F| exact LFP_F| exact LFC_F| exact LSF_F| exact LSFREE_F| exact LFF_F
    | exact LSO_F| exact RCX_F| exact RCE_F| exact ROE_F| exact RCC_F| exact JLAWS_F| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.LFREL_RTBA
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ARTM_ms_RTBA| exact MR_mat| exact GLKM_F
    | exact HRPOT_F| (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL; lia)| lia
    | exact FSITE_F| exact FNEED_F| exact CHKM_R_F
    | exact MALLOCK_F| exact FREEK_F| exact MEMCHRK_F| exact MEMCPYK_F| exact OPENK_F| exact READK_F
    | exact CLOSEK_F| exact RUNINITK_F| exact SDONEK_F| exact RUNENDK_F| exact DSTEPFK_F| exact FSFREEK_F
    | exact SHCLRK_F| exact LOU_F| exact LA7_F
    | exact FSTATKX| exact GETCWDKX| exact ERRNOK_F| exact MEMCMPK_F| exact EA_OK_F| exact LLIT_F| exact LEA_F ].
Qed.

End M2FileBX.
