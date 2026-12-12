(* [B14] d2: ISR_ENDA in RtRunEndKB 1.4's form, word for word (window pointer at state + 88, 1.3.1: + 72). *)
(* [B14]                         DEV d1 (         ): ISR_INITA is RtIinitBXJK 1.4's / RtRunInitKB 1.4's (                    ), word for word: RtIinitJ14B_cells.ibr_repR14 at IBR_ZALLOC / IBR_ZFREE / 0 in place of ibr_repR + iar_keptR. The ASan twin is unit-d's a14 RtM2MemAX. *)
(** * ZL2W.RtM2MemBX — DRAFT d5 (      ,           ;           s2,        s2,        s2): MMK at B, m2_mem_stmtJKB at the B AX instance
      over RT := W5E's RTBA, the B twin of g-residue's RtM2MemAX (                 ).  NEW.
    [m2_memBX]: RtM3DefsJKB.m2_mem_stmtJKB at the B instance (env := RtEnvBX.envAX at (slot5_B, rt_cstatic, flag5_B,
    allowBA), frameAX / clientAX / ffrAX / ffrelAX / ffcellsAX / ffheldAX, glk := RtEnvBXLawsJK2.glk2), e := reffA,
    z := rzc_specA cu u2win, cin := RtDeflInpBX.cinpAX, mscost := RtCostTabBX.mscost_tab ri_bB,
    hneed := RtCostTabBX.hneed_tab, the stacks := W5E/RtStkA's.  It is       's RtM2MemJKB.m2_memJKB with its Section
    discharged as MemAX discharges U6's, B names throughout.
    Closed here as at A: the laws (       's B twins RtLawsRtbaXB / X2B at rt_cstatic, and the generic AXL_cown), the
    runtime facts (       's RtLawsRtbaB: MON / LFREL / ARTM_ms / ART_live_disj / ART_user_write), RCE / ROE, MNEED's
    deflate half, HRPOT, NPOT, DEFSTEPK (          's RtM2DStepJKB rta_deflate_step_cJK over DEFLATEK / ICK, named as
    at A), RCX (RtM2KitB2.rcore_cA_xport), GLK_MONO (glk2_mono), the K bridges of stream_done / shclr (      's
    RtStreamDoneKB / RtShclrKBX), fsfree (       's RtFsfreeKBX) and run_init / run_end (            's RtRunInitKB /
    RtRunEndKB,       ), the deflate rep's keep (      's RtDsrKeepB), chkm :=       's RtMemsetBXJK.chkmAX, MSITE
    (g-residue's RtCostSitesBX.MSITE_of), the stack bounds (       's W5E/RtStkA,              HDS_B, HSD_A, HFS_B),
    HRE and MNRI by arithmetic as at A.
    NAMED, with its A source; when its B text lands it is closed by `exact` (the statement keeps its shape):
    - the B table's section 2 (g-residue): Variable ri_bB with NL_HRI (A: RtCostSitesAX's ri_bAX / HRI_AX).
    d5 has no Module alias (          s2: d4's aliases made a 143 MB .vo); every name is written in full.
    Section hypotheses as at A (MemAX's own): MR_mat, MR_clV, MALLC, MALLCH, FREEC, FREECH, KCS, ISR_INITA, ISOWN_A,
    ISR_K, ISOWN_LEN, ISR_ENDA, CHKM_R, CHKM_MOVE, DEFLATEK, ICK, HNW, HND, IP0, DP0, HNMX, HPOT, NPOT54.
    History: d1 (      ) named 29 facts; d2 (      ) closed the keep / stream_done / shclr from       's relocations;
    d3 (      ) closes the laws, runtime facts, fsfree, CT0 and MSITE from        's DEV r3 and g-residue's          ;
    d4 (      , DEV) closes the run pair, the stacks, HRE and MNRI over             's            and its stand-in;
    d5 (      ) is d4 without Module aliases, over        's real B stacks (HDS_B / HFS_B) and         *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Tac Bytes FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzP Require Import GzCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvLawsJ2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2CoreB RtM2KitB2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2DefsJKB RtM2ZDefsJKB RtM2IcWDefsJKB RtM2MemDefsJKB RtM2FsEJKB
  RtM2FsFFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2DStepJKB RtM2MemJKB RtM3DefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM0DRepB RtDeflInpBX.
(* d2:       's B AX K relocations (          s2) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtDsrKeepB RtShclrKBX RtMemsetBXJK RtStreamDoneKB.
(* d3:        's B instance laws and fsfree K bridge (DEV r3), g-residue's B cost table (         ) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB RtLawsRtbaXB RtLawsRtbaX2B RtFsfreeKBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtCostTabBX RtCostSitesBX.
(* d4 / d5:             's run pair (      ) and        's B stacks W5E/RtStkA (           ) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtRunInitKB RtRunEndKB RtIinitJB RtDendBXJK RtIendBXJK RtIinitJ14B_cells.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section MemBX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
(** d4: MemAX's own Section hypotheses that the run pair reads (MemAX l.152-161 at A), at B *)
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.vmgrow_stable MR RTBA.
Hypothesis MALLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.malloc_coreJ step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis MALLCH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.malloc_coreJch step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.free_coreJ step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_free_k.
Hypothesis FREECH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.free_coreJch step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.a_free_k.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.
(** the inflate stream rep, abstract (MemAX's isr / isown with its facts; d4: the run pair's, word for word) *)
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

(** ** 0. The B instance facts.  d3 (             ): the laws come from        's B twins (DEV r3) at rt_cstatic, as
    MemAX takes them from RtLawsRtbaX / X2 at A; the runtime facts from        's RtLawsRtbaB *)
Lemma LAWS_M : env_laws psegs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LAWS_X rt_cstatic). Qed.
Lemma CLAWS_M : client_laws envR frameR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.CLAWS_X rt_cstatic). Qed.
(** L_cown at rt_cstatic: the generic AXL_cown (RtLawsRtbaB.L_cown_RTBA's term; the B X2 has no L_cown_X2) *)
Lemma L_cown_M : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  envR c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> clientR c s fp A n.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cown (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
           (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA).
Qed.
Lemma LSP_M : law_sha_place envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LSP_X rt_cstatic). Qed.
Lemma LSA_M : law_sha_apart envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LSA_X rt_cstatic). Qed.
Lemma LSE_M : law_sha_env envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LSE_X rt_cstatic). Qed.
Lemma LSO_M : law_sha_owned OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LSO_X2 rt_cstatic). Qed.
Lemma LSFREE_M : law_sha_free envR frameR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LSFREE_X2 rt_cstatic). Qed.
Lemma LFP_M : law_ff_place envR ffrR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LFP_X rt_cstatic). Qed.
Lemma LF8_M : law_ffheld_frame envR frameR ffcellsAX ffheldR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LF8_X rt_cstatic). Qed.
Lemma LF9_M : law_ffcells_apart envR clientR ffrR ffcellsAX.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.LF9_X rt_cstatic). Qed.
Lemma JLAWS_M : forall k R, RtEnvLawsJ2B.env_lawsJ2 RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR clientR ffrR (glkR k R).
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.JLAWS_X rt_cstatic). Qed.
Lemma LSOWN_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsFFB.law_sha_own_ff envR frameR ffrR.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsFFB.law_sha_own_ff. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.LSOWN_ff_X2 rt_cstatic). Qed.
(** d2: the deflate rep's keep,       's RtDsrKeepB (B twin of RtDsrKeepA) *)
Lemma DSRK_M : forall ds (m m' : mem) S, dsrR ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (dsownR ds)) m m' -> dsrR ds m' S.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDsrKeepB.dsrA_keep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr). Qed.
(** d5: the B stacks at        's W5E/RtStkA (            8cbe780b, A's identifiers at B's constants); deflate_step's
    frame at B is 272 (UB_deflate_step), its HDS_B *)
Local Notation hstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA.
Local Notation fsstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.
Local Notation zstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.zstkA.
Local Notation icstkB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.icstkA.
Lemma HDS_M : 0 <= zstkB ZDeflate /\ 0 <= icstkB /\ 272 + zstkB ZDeflate <= hstkB HDeflateStep
  /\ 272 + icstkB <= hstkB HDeflateStep.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HDS_B. Qed.
(** stream_done's 16 bytes (A: W5D.RtStkA.HSD_A), read by RtStreamDoneKB *)
Lemma HSD_M : 16 <= hstkB HStreamDone.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HSD_A. Qed.
(** fsfree's frame bound (A: 208 <= RT_STACK), read by        's RtFsfreeKBX *)
Lemma FSSTK_M : 208 <= fsstkB.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HFS_B. Qed.
(** the cost table at B is g-residue's           (RtCostTabBX / RtCostSitesBX section 1): mscost := mscost_tab ri_bB,
    hneed := hneed_tab, the call budget := CT_CALL, as MemAX at A.  Its section 2 gives the B run_init budget (A:
    ri_bAX := cost_riAX [] pl 0 0) with HRI; until then ri_bB is a Variable and HRI is named (NL_HRI). *)
Variable ri_bB : rt_plan -> Z.
(** run_init's checked range: d2,       's RtMemsetBXJK.chkmAX at RTBA.  d4: run_init's / run_end's costs and need are
                's RtRunInitKB / RtRunEndKB's (A: RtRunInitKA.cost_riAX / need_riAX, RtRunEndKA.cost_reAX) *)
Local Notation chkmB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMemsetBXJK.chkmAX RTBA (St := St)).
Local Notation cost_riB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.cost_riAX.
Local Notation need_riB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.need_riAX.
Local Notation cost_reB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.cost_reAX cu u2win isown).
Hypothesis NL_HRI : forall O pl R PL, cost_riB O pl R PL <= ri_bB pl.
(** HRE at run_end's B cost (deflateEnd's ZA_END_COST + inflateEnd's 0 + two frees' 0), as RtCostSitesAX.HRE_AX *)
Lemma HRE_M : forall O r R PL fin, cost_reB O r R PL fin <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.cost_reAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.cost_frAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDendBXJK.dend_costAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIendBXJK.iend_costAX.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL. cbv. discriminate.
Qed.
(** CHKM_R / CHKM_MOVE: MemAX's own Section hypotheses of these names (U6's at A), here at chkmB *)
Hypothesis CHKM_R : forall c s m (sp : word) A n FRx, 0 <= n <= 2 ^ 40 ->
  ((bv_unsigned sp <= A /\ A + n + 16 <= UTOP)
   \/ (ffrR c s FRx /\ ffheldR c s m FRx /\ FRx <= A /\ A + n <= FRx + rta_ff_size - 8)) ->
  chkmB c s m sp A n.
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmB c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmB c s m' sp' A' n'.

(** ** 1. The instance's costs, needs and potential (MemAX's) *)
Definition cost_sd0 (Ob : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (r : mrun zA) (R PL total : Z) : Z := 0.
Definition cost_ff0 (c : rcX) (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (FF : Z) : Z := 0.
Definition cost_sc0 (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (A : Z) : Z := 0.

(** deflate_step's callees and rows (as MemAX names them: RtDStepAXJK's at AX) *)
Variable cost_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS zA -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z * zDS zA * Z * list Z -> Z.
Variable cneed_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS zA -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable dpot : zDS zA -> Z.
Variable need_icw : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun zA -> Z -> Z -> Z -> Z -> list Z -> Z.
Variable ipot : zIS zA -> Z.
Variable nmw : Z.
Hypothesis DEFLATEK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2ZDefsJKB.rta_deflate_specJK step nexit silent MR RTBA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstkB dsrR dsownR
  glkR cost_deflate cneed_deflate ffrR ffheldR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX dpot.
Hypothesis ICK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2IcWDefsJKB.ic_whole_spec_genJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR dsrR isr
  dsownR isown icstkB glkR need_icw ffrR ffheldR ipot nmw (fun _ => True).
Variable nmx : Z.
Hypothesis HNW : nmw <= nmx.
Hypothesis HND : forall O1 O2 pq kq ds S0 P Q room fl din p1 p2,
  cneed_deflate O1 O2 pq kq ds S0 P Q room fl din p1 p2 <= nmx.
Hypothesis IP0 : forall is, 0 <= ipot is.
Hypothesis DP0 : forall ds, 0 <= dpot ds.
(** the cost table's rows at B (MemAX's HNMX / HPOT / NPOT54, at the B table's CT_CALL / hneed_tab) *)
Hypothesis HNMX : nmx <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Hypothesis HPOT : forall r : mrun zA, dpot (m_ds zA r) + ipot (m_is zA r) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Hypothesis NPOT54 : forall Ob pl fuel2 (r2 : mrun zA) R PL PE MV2 exp2,
  Z.of_nat (length (rown_c zA dsownR isown r2)) + need_icw Ob pl fuel2 r2 R PL PE MV2 exp2 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab.

Definition rpotM (r : mrun zA) : Z := dpot (m_ds zA r) + ipot (m_is zA r).
Definition need_dsM (Ob : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun zA) (R PL PE Q : Z)
  (exp p : list Z) (fl room : Z) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab - Z.of_nat (length (rown_c zA dsownR isown r)).

(** d4 / d5: run_init's and run_end's K bridges at B,             's RtRunInitKB / RtRunEndKB (      ), as MemAX's
    RUNINITK_M / RUNENDK_M *)
Lemma RUNINITK_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_run_init_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  hstkB rcoreR rownR glkR cost_riB need_riB chkmB ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.rta_run_init_KA; first [assumption| exact DSRK_M]. Qed.
Lemma RUNENDK_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_run_end_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA envR frameR clientR
  hstkB rcoreR rownR glkR cost_reB ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunEndKB.rta_run_end_KA; first [assumption| exact DSRK_M]. Qed.

(** d3: fsfree's K bridge at B,        's RtFsfreeKBX (DEV r3) *)
Lemma FSFREEK_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsEJKB.rta_fsfree_specJKe RTBA envR frameR ffrR fsstkB ffrelR ffcellsAX ffheldR glkR cost_ff0.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtFsfreeKBX.rta_fsfree_AXJKe; first [exact FSSTK_M| (intros; unfold cost_ff0; lia)].
Qed.

(** d2: stream_done's and the shadow clear's K bridges at B,       's RtStreamDoneKB / RtShclrKBX *)
Lemma SDONEK_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_stream_done_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  hstkB rcoreR rownR glkR cost_sd0 ffrR ffheldR.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStreamDoneKB.rta_stream_done_KA;
    first [exact MR_mat| exact DSRK_M| exact ISR_K| exact HSD_M| (intros; unfold cost_sd0; lia)].
Qed.
Lemma SHCLRK_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsEJKB.rta_shclr_specJKe RTBA envR frameR clientR fsstkB glkR cost_sc0.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtShclrKBX.rta_shclr_AXJKe; intros; unfold cost_sc0; lia. Qed.
(** d3: MSITE at the B table, g-residue's RtCostSitesBX.MSITE_of (as MemAX's MSITE_M at A), over NL_HRI / NL_HRE *)
Lemma MSITE_M : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wI wSD wE wRel : Z,
    0 <= wI /\ 0 <= wSD /\ 0 <= wE /\ 0 <= wRel
    /\ wI + (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL + (0 + 0) * rlen data + 0 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL) + wSD + wE + wRel <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.mscost_tab ri_bB pl fuel data
    /\ (forall R PL, cost_riB [] pl R PL <= wI)
    /\ (forall r R PL total, cost_sd0 [] r R PL total <= wSD)
    /\ (forall r R PL fin, cost_reB [] r R PL fin <= wE)
    /\ (forall c0 FF, cost_ff0 c0 [] FF <= wRel)
    /\ (forall A, cost_sc0 [] A <= wRel).
Proof.
  intros pl fuel data.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostSitesBX.MSITE_of.
  all: first
    [ reflexivity| (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL; lia)| exact NL_HRI| (intros; apply HRE_M)
    | (intros; unfold cost_sd0, cost_ff0, cost_sc0, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL; lia)].
Qed.
(** d4: run_init's need fits the B table (need_riAX = 9 <= hneed_tab = 54, as MemAX's MNEED_M by lia) *)
Lemma MNRI_M : forall (pl : rt_plan) R PL, need_riB [] pl R PL <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab.
Proof. intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtRunInitKB.need_riAX, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab. lia. Qed.

(** ** 2. The laws closed here (generic B env laws, as MemAX) *)
Lemma L_cmono_M : forall c s (sp sp' : word) a n,
  clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> clientR c s sp' a n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cmono St). Qed.
Lemma LSF_M : law_sha_frame frameR clientR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_sha_frame St). Qed.
Lemma LFC_M : law_ff_client clientR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_ff_client St). Qed.
Lemma LFF_M : law_ff_frame frameR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_ff_frame St). Qed.
Lemma GLKM_M : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo -> glkR k' R Σ c s m O sp tp lo.
Proof.
  intros k k' R Σ c s m O sp tp lo HK H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.glk2_mono _ _ _ _ _ _ _ _ _ _ _ k k' R R Σ c s m O sp tp lo HK (Z.le_refl R) H).
Qed.

(** the run core (RtM2KitB2's rcore_cA_xport at dsrA / isr) *)
Lemma RCX_M : rcore_xportA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr rcoreR rownR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2KitB2.rcore_cA_xport zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr dsrR isr dsownR isown DSRK_M ISR_K). Qed.
Lemma RCE_M : rcore_es zA rcoreR.
Proof. intros r es s m R PL H. exact H. Qed.
Lemma ROE_M : rown_es zA rownR.
Proof. intros r es. reflexivity. Qed.

(** L_fclient at AX (RtDStepAXJK's) *)
Lemma L_fclient_M : forall c s s' (m m' : mem) sp X a n,
  frameR c s s' m m' sp X -> clientR c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ clientR c s' sp a n.
Proof.
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

(** ** 3. DEFSTEPK at B:           's RtM2DStepJKB proof with the instance's laws *)
Lemma NPOT_M : forall Ob pl fuel r R PL PE Q exp p fl room fuel2 r2 MV2 exp2,
  Z.of_nat (length (rown_c zA dsownR isown r2)) + need_icw Ob pl fuel2 r2 R PL PE MV2 exp2
  <= Z.of_nat (length (rown_c zA dsownR isown r)) + need_dsM Ob pl fuel r R PL PE Q exp p fl room.
Proof. intros. unfold need_dsM. pose proof (NPOT54 Ob pl fuel2 r2 R PL PE MV2 exp2). lia. Qed.

Lemma DEFSTEPK_M : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemDefsJKB.rta_deflate_step_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
  hstkB rcoreR rownR glkR need_dsM ffrR ffheldR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX rpotM 0 0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2DStepJKB.rta_deflate_step_cJK step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr rcX
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.JM_evt step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ARTM_ms_RTBA MR_mat)
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstkB hstkB dsrR isr dsownR isown icstkB
           LAWS_M OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.MON_RTBA DSRK_M ISR_K
           L_cmono_M (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cstate St) (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_csub St) L_fclient_M
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ART_live_disj_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_ff_apart_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ART_user_write_RTBA)
           L_cown_M
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.AXL_fdrop2 _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA)
           LSE_M LSF_M LSO_M LSP_M LSA_M CLAWS_M HDS_M
           glkR ffrR ffheldR ffcellsAX LFF_M LF8_M LF9_M JLAWS_M GLKM_M
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX_sub cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0
           rpotM 0 0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL (fun r => eq_refl) (Z.le_refl 0) (Z.le_refl 0) HNMX need_dsM NPOT_M).
Qed.

(** ** 4. MNEED by arithmetic, the potential's bound *)
Lemma MNEED_M : forall (pl : rt_plan) (fuel : nat),
  (forall R PL, need_riB [] pl R PL <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab)
  /\ (forall fuel' r R PL PE Q exp p fl room, (fuel' <= fuel)%nat ->
        Z.of_nat (length (rownR r)) + need_dsM [] pl fuel' r R PL PE Q exp p fl room <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab).
Proof. intros pl fuel. split; [intros; apply MNRI_M| intros; unfold need_dsM; lia]. Qed.

Lemma HRPOT_M : forall r, 0 <= rpotM r <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL.
Proof. intros r. unfold rpotM. pose proof (DP0 (m_ds zA r)). pose proof (IP0 (m_is zA r)). pose proof (HPOT r). lia. Qed.


(** ** 5. MMK at B *)
Theorem m2_memBX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3DefsJKB.m2_mem_stmtJKB step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA zA envR frameR clientR hstkB fsstkB
  ffrR ffrelR ffcellsAX ffheldR glkR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.mscost_tab ri_bB) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.hneed_tab OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat MR_P MALLC MALLCH FREEC FREECH cu u2win KCS isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA ri_bB NL_HRI CHKM_R CHKM_MOVE cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2MemJKB.m2_memJKB with (rcore := rcoreR) (rown := rownR) (cost_rta_run_init_spec := cost_riB)
    (need_rta_run_init_spec := need_riB) (need_rta_deflate_step_spec := need_dsM)
    (cost_rta_stream_done_spec := cost_sd0) (cost_rta_run_end_spec := cost_reB)
    (cost_rta_fsfree_spec := cost_ff0) (cost_rta_shclr_spec := cost_sc0) (chkm := chkmB)
    (rpot := rpotM) (rpb := 0) (rps := 0) (nmd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL) (rpmax := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL).
  all: first
    [ exact LF8_M| exact LF9_M| exact LAWS_M| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.MON_RTBA| exact CLAWS_M| exact L_cmono_M| exact L_cown_M
    | exact LSP_M| exact LSA_M| exact LSOWN_M| exact LFP_M| exact LFC_M| exact LSF_M| exact LSFREE_M| exact LFF_M
    | exact RCX_M| exact RCE_M| exact ROE_M| exact JLAWS_M| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.LFREL_RTBA| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.ARTM_ms_RTBA| exact MR_mat
    | exact GLKM_M| exact HRPOT_M| exact MSITE_M| exact MNEED_M| exact CHKM_R| exact RUNINITK_M| exact DEFSTEPK_M
    | exact SDONEK_M| exact RUNENDK_M| exact FSFREEK_M| exact SHCLRK_M| (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.CT_CALL; lia)| lia ].
Qed.

End MemBX.
