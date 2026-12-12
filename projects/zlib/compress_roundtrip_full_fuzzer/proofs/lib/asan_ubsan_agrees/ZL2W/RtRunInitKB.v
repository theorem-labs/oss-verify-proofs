(* [B14]                         DEV d1 (         ): ISR_INITA is RtIinitBXJK 1.4's (                    ), word for word: RtIinitJ14B_cells.ibr_repR14 at IBR_ZALLOC / IBR_ZFREE / 0 in place of ibr_repR + iar_keptR, 7176 (1.3.1 B: 7160); ISOWN_A at 7176; mcost_nn 7176. The ASan twin is g-residue's [A14] RtRunInitKA. *)
(* B bridge DEV (            ,           ;           s3):             's c4b-out RtRunInitKA after           r4 (md5                                 ), its B modules pointed at (                 ) *)
(*               (          ): ZL2W/RtRunInitKA.v from ZL2W/RtRunInitKA.v, stage md5                                  *)
(** * ZL2W.RtRunInitKA —                   (          s5a: RUNINITK, the harness K instance at RTBA with the AX tops;
      g-residue        s3: the stream reps as Variables with their keep laws as hypotheses, run_init's cost the sum of
      its callees'; unit-d         MEMSETK := RtMemsetAXJK.memset_specJK_AX2, chkm := chkmAX).  NEW.
    [rta_run_init_KA]: RtM2MemDefsJKB.rta_run_init_specJK (RtM2MemJKB's RUNINITK) at the AX instance over RT := RTBA,
    ZL2W/RtRunEndKA's instance (envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX / clientAX / ffrAX /
    ffheldAX, glk2, hstk := RtStkA.hstkA, rcore := rcore_cA at RtM0DRepB.dsrA and an abstract inflate rep isr), with
    chkm := RtMemsetAXJK.chkmAX and the cost / need below.
    It is g-residue's RtM2RunInitJKB.rta_run_init_cJK (        ) with its Section discharged:
    - the laws: ZL2W/RtLawsRtbaX; MON := RtLawsRtba.MON_RTBA; HRI := RtStkA.HRI_A;
    - the callees, each with its RTBA runtime facts (RtcGlueA's AXF / KS / KC / K5 / KSH / ART_fr_det, RtbaSlotsA.AF_RTBA,
      RtbaLawsA / RtLawsRtba's ART_*, RtbaLiftV's memset V / H_VER / ic / shw, Zr_dresetAR4V's closed RESETR):
      MEMSETK := unit-d's RtMemsetAXJK.memset_specJK_AX2 at cost 0; DINITK := RtDinitBXJK.rta_dinit_AXJK;
      IINITK := RtIinitBXJK.rta_iinit_AXJK; MALLOCK :=             's RtMallocKAX.rta_malloc_AXJK (      ) at cost
      mcost n and need 1 (the least its COSTM / NEEDM allow);
    - the cost: [cost_riAX] = memset's + deflateInit2_'s + inflateInit2_'s + the two mallocs', every callee cost
      independent of the owned list, so CT1-CT4 hold by unfolding; the need [need_riAX] = 9 covers NT1-NT4 with
      deflate's 5 owned blocks (RtM0DRepB.dsownA) and at most 2 inflate blocks (ISOWN_LEN).
    NAMED hypotheses (none assumed in a shipped closure):
    - MR_mat, MR_clV, MALLC / MALLCH (the malloc core, plain and chain): CLOSED at A5InstA's instance (nstep_ok, nexit,
      mem_node, JInstS.MRS) by JInstS.MRS_mat, MrsVmgrowA.MR_clV_MRS, MallocJRtba.mallc_RTBA, MallocJch.mallc_RTBA_ch
      (the       applies all four);
    - DSR_K at dsrA:             's open point (a) (          s4a);
    - isr / isown with ISR_INITA / ISOWN_A (RtIinitBXJK's forms, word for word; r3:        's RtIinitBXJK r2
      76724d37 ISR_INITA, D2), ISR_K and ISOWN_LEN: g-residue's text 2 (at isr := RtIRepAX.isrA: RtIInitRepAX's
      isrA_init_kept, RtIRepAX's isownA_iW / isrA_keep / isownA_len);
    - CHKM_MOVE at chkmAX: the cost table's (unit-d        s2; g-residue's ZzChkmFwdProbe). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2CoreB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2DefsJKB RtM2ZDefsJKB RtM2MemDefsJKB RtM2RunInitJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB RtLawsRtbaXB RtM0DRepB RtDinitBXJK RtIinitBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtMallocKBX RtMemsetBXJK RtIinitJB RtIinitJ14B_cells.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dresetAR4V OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
(* r3: ISR_INITA's D2 modules *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Module RGA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Module RLV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.
Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.
Module DXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDinitBXJK.
Module IIX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIinitBXJK.
Module MKX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMallocKBX.
Module MSX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMemsetBXJK.
Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIinitJB.
Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2RunInitJKB.
Module MCJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Module MCH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Module RIP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Module DRV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dresetAR4V.
Module AIF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Module RVG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Module I3I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
(* r3: ISR_INITA's D2 names (       's RtIinitBXJK aliases) *)
Module IIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Module ZGI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Module ZIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Module ZDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Module ZGD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Module ZIF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Module ZTI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** ** the callee costs and needs the instance takes (each the least its K wrapper allows) *)
Definition cost_msAX (O : list (RMS.gptr * Z)) (A n : Z) : Z := 0.
Definition cost_maAX (O : list (RMS.gptr * Z)) (n : Z) : Z := mcost n.
Definition need_maAX (O : list (RMS.gptr * Z)) (n : Z) : Z := 1.

Lemma mcost_nn : forall n, 0 <= mcost n.
Proof. intros n. unfold mcost. destruct (Z.leb_spec n 64512); lia. Qed.

Section RunInitKA.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl RVG.vmgrow_stable MR RTBA.
(** the runtime's malloc core, plain (RtDinitBXJK / RtIinitBXJK) and chain (RtMallocKAX) forms *)
Hypothesis MALLC : MCJ.malloc_coreJ step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Hypothesis MALLCH : MCH.malloc_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
(** the client statics the runtime keeps (CstaticNeA.client_static_ne in KFIX) *)
Variable rt_cstatic : Z -> Prop.
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.

(** the deflate stream rep is RtDendBXJK's (RtM0DRepB.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : RMP.zDS zA) (m m' : mem) S, RDA.dsrA RMS.gptr RMS.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (RDA.dsownA RMS.gptr ds)) m m' -> RDA.dsrA RMS.gptr RMS.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2): RtIinitBXJK's two facts, word for word, the keep law, and
    the owned list's length bound *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMS.gptr * Z).
(* r3 (       ;               ,           s5):        's RtIinitBXJK r2 ISR_INITA, word for word (D2: the block's
   kept bytes, their length, the raw-windowBits adler cell, and the layout facts) *)
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  IIR.ibr_wb_ok wb ->
  RtIinitJ14B_cells.ibr_repR14 m S A wb IIR.IBR_ZALLOC IIR.IBR_ZFREE 0 ->
  (* [B14] no kept bytes at 1.4 *)
  Z.of_nat (length junk) = 7176 ->
  (IIR.ibr_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (ZIF.zs_adler (ZAI.iz_z (ZTI.zi_init_wb wb))))]) ->
  ZGI.ichunk_ok ZIA.haII A 7176 -> ZGI.istrm_ok ZIA.haII S -> ZDR.apart S 112 A 7176 -> ZGD.sh_apart S A 7176 ->
  ZGD.sh_apart S S 112 ->
  isr (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown (I3I.iW j (RMSA.bA A, A) wb) = [((RMSA.bA A, A), 7176)].
Hypothesis ISR_K : forall (is : RMP.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown is)) m m' -> isr is m' S.
Hypothesis ISOWN_LEN : forall is : RMP.zIS zA, (length (isown is) <= 2)%nat.

Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation rcoreR := (RtM2CoreB.rcore_cA zA RMS.gaddr (RDA.dsrA RMS.gptr RMS.gaddr) isr).
Local Notation rownR := (rown_c zA (RDA.dsownA RMS.gptr) isown).
Local Notation chkmR := (MSX.chkmAX RTBA (St := St)).

(** memset's checked range moves down a frame push (RtM2RunInitJKB's CHKM_MOVE at chkmAX): the cost table's *)
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmR c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmR c s m' sp' A' n'.

(** run_init's cost: its calls' (RtM2RunInitJKB's CT4, left side; no callee cost reads the owned list) *)
Definition cost_riAX (O : list (RMS.gptr * Z)) (pl : rt_plan) (R PL : Z) : Z :=
  cost_msAX O (R + 8) 312
  + DXJ.dinit_costAX O (R + 8) (s_level (p_set pl)) (s_wbits (p_set pl)) (s_mem (p_set pl)) (s_strategy (p_set pl))
  + IIX.iinit_costAX O (R + 120) (s_iwbits (p_set pl))
  + cost_maAX O RT_PIECE_MAX + cost_maAX O RT_PIECE_MAX.
(** run_init's need: deflateInit2_'s 5, then its 5 blocks, inflateInit2_'s 1 and at most 2 blocks, two mallocs *)
Definition need_riAX (O : list (RMS.gptr * Z)) (pl : rt_plan) (R PL : Z) : Z := 9.

Lemma dsownA_len : forall ds : RMP.zDS zA, (length (RDA.dsownA RMS.gptr ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

(** ** the four callees at the instance *)
Local Ltac rt_facts :=
  first [ exact RSA.AF_RTBA| exact RGA.AXF_RTBA| exact RGA.ART_fr_det_RTBA| exact KCS| exact RGA.KS_RTBA
        | exact RGA.KC_RTBA| exact RGA.K5_RTBA| exact RGA.KSH_RTBA| exact MALLC| exact MALLCH| exact MR_mat
        | exact MR_P| exact ISR_INITA| exact ISOWN_A| exact RLA.ART_live_place_RTBA| exact LR.ART_live_disj_RTBA
        | exact RSA.ART_flag_place_RTBA| exact RLA.ART_live_ff_apart_RTBA| exact LR.ART_user_write_RTBA
        | exact RIP.rip_proof| exact RLV.rtba_asan_memsetV| exact RLV.H_VER_RTBA| exact RLV.rtba_shw
        | exact (DRV.dresetAR_proofV_closed _ RSA.AF_RTBA RGA.AXF_RTBA RLV.rtba_asan_memsetV)
        | (intros Σ m H; pose proof (RLV.rtba_ic Σ m H) as IC; tauto)
        | exact STK.ZSTK_dinitA| exact STK.ZSTK_iinitA
        | solve [unfold ALLOC_RAS; cbn [In]; repeat (first [left; reflexivity| right])]
        | (intros; cbv [cost_msAX]; lia)
        | (intros; unfold cost_maAX; lia)
        | (intros; unfold need_maAX; lia)
        | (cbv [STK.zstkA STK.cstkA RT_STACK]; lia) ].

Lemma MEMSETK_X : RtM2ZDefsJKB.rta_memset_specJK step nexit silent MR RTBA envR frameR clientR STK.zstkA glkR cost_msAX
  chkmR.
Proof. eapply MSX.memset_specJK_AX2; rt_facts. Qed.

Lemma DINITK_X : RtM2ZDefsJKB.rta_dinit_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR STK.zstkA
  (RDA.dsrA RMS.gptr RMS.gaddr) (RDA.dsownA RMS.gptr) glkR DXJ.dinit_costAX DXJ.dinit_needAX ffrR ffheldR.
Proof. eapply DXJ.rta_dinit_AXJK; rt_facts. Qed.

Lemma IINITK_X : RtM2ZDefsJKB.rta_iinit_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR STK.zstkA
  isr isown glkR IIX.iinit_costAX IIX.iinit_needAX ffrR ffheldR.
Proof. eapply IIX.rta_iinit_AXJK; rt_facts. Qed.

Lemma MALLOCK_X : RtM2DefsJKB.rta_malloc_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR STK.cstkA glkR
  cost_maAX need_maAX ffrR ffheldR.
Proof. eapply MKX.rta_malloc_AXJK; rt_facts. Qed.

(** ** RUNINITK *)
Theorem rta_run_init_KA : RtM2MemDefsJKB.rta_run_init_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR
  frameR clientR STK.hstkA rcoreR rownR glkR cost_riAX need_riAX chkmR ffrR ffheldR.
Proof.
  pose proof (mcost_nn 7176) as M1. pose proof (mcost_nn RT_PIECE_MAX) as M2.
  eapply RI.rta_run_init_cJK with (cstk := STK.cstkA) (zstk := STK.zstkA) (ffcells := ffcellsAX)
    (cost_ms := cost_msAX) (cost_di := DXJ.dinit_costAX) (need_di := DXJ.dinit_needAX)
    (cost_ii := IIX.iinit_costAX) (need_ii := IIX.iinit_needAX) (cost_ma := cost_maAX) (need_ma := need_maAX).
  all: first
    [ exact (LX.JMEVT_X _ _ _ _ MR_mat)| exact (LX.LAWS_X rt_cstatic)| exact LR.MON_RTBA| exact DSR_K| exact ISR_K
    | exact LX.L_cmono_X| exact LX.L_cstate_X| exact LX.L_csub_X| exact (LX.LSE_X rt_cstatic)
    | exact LX.LSF_X| exact (LX.LSP_X rt_cstatic)| exact (LX.LSA_X rt_cstatic)| exact (LX.CLAWS_X rt_cstatic)
    | exact STK.HRI_A| exact LX.LFF_X| exact (LX.LF8_X rt_cstatic)| exact (LX.LF9_X rt_cstatic)
    | exact (LX.LFP_X rt_cstatic)| exact (LX.JLAWS_X rt_cstatic)| exact (LX.GLK_MONO_X rt_cstatic)
    | exact CHKM_MOVE| exact MEMSETK_X| exact DINITK_X| exact IINITK_X| exact MALLOCK_X
    | (split; [intros; cbv [cost_msAX]; lia|];
       split; [intros; unfold DXJ.dinit_costAX, AIF.ZA_DINITAR_COST;
               repeat match goal with
                      | |- context [mcost ?x] => let H := fresh "MC" in pose proof (mcost_nn x) as H; revert H;
                                                 generalize (mcost x)
                      end;
               intros; lia|];
       split; intros; cbv [IIX.iinit_costAX cost_maAX]; apply mcost_nn)
    | solve [intros; cbv [cost_riAX cost_msAX cost_maAX IIX.iinit_costAX]; lia]
    | solve [intros; cbv [need_riAX DXJ.dinit_needAX]; lia]
    | solve [intros O pl R PL ds0; cbv [need_riAX IIX.iinit_needAX]; pose proof (dsownA_len ds0); lia]
    | solve [intros O pl R PL ds0 is0; cbv [need_riAX need_maAX]; pose proof (dsownA_len ds0);
             pose proof (ISOWN_LEN is0); lia]
    | solve [intros O pl R PL ds0 is0 q1; cbv [need_riAX need_maAX]; pose proof (dsownA_len ds0);
             pose proof (ISOWN_LEN is0); lia] ].
Qed.
End RunInitKA.
