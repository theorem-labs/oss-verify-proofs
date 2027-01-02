(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaSlotsA AsanUbsan.W5E.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcGlueA AsanUbsan.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2CoreB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2DefsJKB
  AsanUbsan.ZL2W.RtM2ZDefsJKB AsanUbsan.ZL2W.RtM2MemDefsJKB AsanUbsan.ZL2W.RtM2RunInitJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtLawsRtbaB
  AsanUbsan.ZL2W.RtLawsRtbaXB AsanUbsan.ZL2W.RtM0DRepB AsanUbsan.ZL2W.RtDinitBXJK AsanUbsan.ZL2W.RtIinitBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtMallocKBX
  AsanUbsan.ZL2W.RtMemsetBXJK AsanUbsan.ZL2W.RtIinitJB AsanUbsan.ZL2W.RtIinitJ14B_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.MallocCoreJ
  AsanUbsan.W5E.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.A.Zr_dresetAR4V.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
(* r3: ISR_INITA's D2 modules *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.GzIA.IB_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.A.ZG_irep AsanUbsan.W5B.A.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtJMcpsPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from ubsan_halts/Spec/ZInst.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** ** the callee costs and needs the instance takes (each the least its K wrapper allows) *)
Definition cost_msAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (A n : Z) : Z := 0.
Definition cost_maAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (n : Z) : Z := mcost n.
Definition need_maAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (n : Z) : Z := 1.

Lemma mcost_nn : forall n, 0 <= mcost n.
Proof. intros n. unfold mcost. destruct (Z.leb_spec n 64512); lia. Qed.

Section RunInitKA.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := ubsan_halts.Spec.Prog.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtJMcpsPB.mr_pcl
  AsanUbsan.W5B.A.RT_vmgrow.vmgrow_stable MR RTBA.
(** the runtime's malloc core, plain (RtDinitBXJK / RtIinitBXJK) and chain (RtMallocKAX) forms *)
Hypothesis MALLC : W5E.MallocCoreJ.malloc_coreJ step nexit silent MR RTBA ubsan_halts.Spec.Prog.ps_so
  RtMSpecA.a_malloc_k.
Hypothesis MALLCH : W5E.MallocCoreJch.malloc_coreJch step nexit silent MR RTBA ubsan_halts.Spec.Prog.ps_so
  RtMSpecA.a_malloc_k.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RtMSpecA.rzc_specA cu u2win).
(** the client statics the runtime keeps (CstaticNeA.client_static_ne in KFIX) *)
Variable rt_cstatic : Z -> Prop.
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.

(** the deflate stream rep is RtDendBXJK's (RtM0DRepB.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : RtMProg.zDS zA) (m m' : mem) S, RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr
  Core.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr ds)) m m' ->
    RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2): RtIinitBXJK's two facts, word for word, the keep law, and
    the owned list's length bound *)
Variable isr : RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : RtMProg.zIS zA -> list (Core.ZL2.RtMSpec.gptr * Z).
(* r3 (       ;               ,           s5):        's RtIinitBXJK r2 ISR_INITA, word for word (D2: the block's
   kept bytes, their length, the raw-windowBits adler cell, and the layout facts) *)
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  IB_InitR.ibr_wb_ok wb ->
  RtIinitJ14B_cells.ibr_repR14 m S A wb IB_InitR.IBR_ZALLOC IB_InitR.IBR_ZFREE 0 ->
  (* [B14] no kept bytes at 1.4 *)
  Z.of_nat (length junk) = 7176 ->
  (IB_InitR.ibr_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (ubsan_halts.Z.ZIface.zs_adler
    (ubsan_halts.Z.ZApiInst.iz_z (ubsan_halts.ZG.ZTaintI.zi_init_wb wb))))]) ->
  ZG_irep.ichunk_ok W5B.A.Z_iimgA.haII A 7176 -> ZG_irep.istrm_ok W5B.A.Z_iimgA.haII S -> Core.P.Z_drep.apart S 112 A
    7176 -> ZG_drep.sh_apart S A 7176 ->
  ZG_drep.sh_apart S S 112 ->
  isr (Core.ZL2.I3Init.iW (ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk)) (RtMSpecA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown (Core.ZL2.I3Init.iW j (RtMSpecA.bA A, A) wb) = [((RtMSpecA.bA
  A, A), 7176)].
Hypothesis ISR_K : forall (is : RtMProg.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (isown is)) m m' -> isr is m' S.
Hypothesis ISOWN_LEN : forall is : RtMProg.zIS zA, (length (isown is) <= 2)%nat.

Local Notation envR := (envAX (St := St) Core.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA)
  (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (RtEnvBXLawsJK2.glk2 (St := St) RTBA Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames
  RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation rcoreR := (RtM2CoreB.rcore_cA zA Core.ZL2.RtMSpec.gaddr (RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr
  Core.ZL2.RtMSpec.gaddr) isr).
Local Notation rownR := (rown_c zA (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr) isown).
Local Notation chkmR := (RtMemsetBXJK.chkmAX RTBA (St := St)).

(** memset's checked range moves down a frame push (RtM2RunInitJKB's CHKM_MOVE at chkmAX): the cost table's *)
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmR c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmR c s m' sp' A' n'.

(** run_init's cost: its calls' (RtM2RunInitJKB's CT4, left side; no callee cost reads the owned list) *)
Definition cost_riAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (pl : rt_plan) (R PL : Z) : Z :=
  cost_msAX O (R + 8) 312
  + RtDinitBXJK.dinit_costAX O (R + 8) (s_level (p_set pl)) (s_wbits (p_set pl)) (s_mem (p_set pl)) (s_strategy (p_set
    pl))
  + RtIinitBXJK.iinit_costAX O (R + 120) (s_iwbits (p_set pl))
  + cost_maAX O RT_PIECE_MAX + cost_maAX O RT_PIECE_MAX.
(** run_init's need: deflateInit2_'s 5, then its 5 blocks, inflateInit2_'s 1 and at most 2 blocks, two mallocs *)
Definition need_riAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (pl : rt_plan) (R PL : Z) : Z := 9.

Lemma dsownA_len : forall ds : RtMProg.zDS zA, (length (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

(** ** the four callees at the instance *)
Local Ltac rt_facts :=
  first [ exact W5E.RtbaSlotsA.AF_RTBA| exact W5E.RtcGlueA.AXF_RTBA| exact W5E.RtcGlueA.ART_fr_det_RTBA| exact KCS|
    exact W5E.RtcGlueA.KS_RTBA
        | exact W5E.RtcGlueA.KC_RTBA| exact W5E.RtcGlueA.K5_RTBA| exact W5E.RtcGlueA.KSH_RTBA| exact MALLC| exact
          MALLCH| exact MR_mat
        | exact MR_P| exact ISR_INITA| exact ISOWN_A| exact W5E.RtbaLawsA.ART_live_place_RTBA| exact
          RtLawsRtbaB.ART_live_disj_RTBA
        | exact W5E.RtbaSlotsA.ART_flag_place_RTBA| exact W5E.RtbaLawsA.ART_live_ff_apart_RTBA| exact
          RtLawsRtbaB.ART_user_write_RTBA
        | exact AsanUbsan.W5B.A.R_isPoisoned.rip_proof| exact W5E.RtbaLiftV.rtba_asan_memsetV| exact
          W5E.RtbaLiftV.H_VER_RTBA| exact W5E.RtbaLiftV.rtba_shw
        | exact (W5BC.A.Zr_dresetAR4V.dresetAR_proofV_closed _ W5E.RtbaSlotsA.AF_RTBA W5E.RtcGlueA.AXF_RTBA
          W5E.RtbaLiftV.rtba_asan_memsetV)
        | (intros Σ m H; pose proof (W5E.RtbaLiftV.rtba_ic Σ m H) as IC; tauto)
        | exact W5E.RtStkA.ZSTK_dinitA| exact W5E.RtStkA.ZSTK_iinitA
        | solve [unfold ALLOC_RAS; cbn [In]; repeat (first [left; reflexivity| right])]
        | (intros; cbv [cost_msAX]; lia)
        | (intros; unfold cost_maAX; lia)
        | (intros; unfold need_maAX; lia)
        | (cbv [W5E.RtStkA.zstkA W5E.RtStkA.cstkA RT_STACK]; lia) ].

Lemma MEMSETK_X : RtM2ZDefsJKB.rta_memset_specJK step nexit silent MR RTBA envR frameR clientR W5E.RtStkA.zstkA glkR
  cost_msAX
  chkmR.
Proof. eapply RtMemsetBXJK.memset_specJK_AX2; rt_facts. Qed.

Lemma DINITK_X : RtM2ZDefsJKB.rta_dinit_specJK step nexit silent MR RTBA zA Core.ZL2.RtMSpec.gaddr envR frameR clientR
  W5E.RtStkA.zstkA
  (RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr) glkR
    RtDinitBXJK.dinit_costAX RtDinitBXJK.dinit_needAX ffrR ffheldR.
Proof. eapply RtDinitBXJK.rta_dinit_AXJK; rt_facts. Qed.

Lemma IINITK_X : RtM2ZDefsJKB.rta_iinit_specJK step nexit silent MR RTBA zA Core.ZL2.RtMSpec.gaddr envR frameR clientR
  W5E.RtStkA.zstkA
  isr isown glkR RtIinitBXJK.iinit_costAX RtIinitBXJK.iinit_needAX ffrR ffheldR.
Proof. eapply RtIinitBXJK.rta_iinit_AXJK; rt_facts. Qed.

Lemma MALLOCK_X : RtM2DefsJKB.rta_malloc_specJK step nexit silent MR RTBA RtMSpecA.reffA Core.ZL2.RtMSpec.gaddr envR
  frameR W5E.RtStkA.cstkA glkR
  cost_maAX need_maAX ffrR ffheldR.
Proof. eapply RtMallocKBX.rta_malloc_AXJK; rt_facts. Qed.

(** ** RUNINITK *)
Theorem rta_run_init_KA : RtM2MemDefsJKB.rta_run_init_specJK step nexit silent MR RTBA RtMSpecA.reffA zA
  Core.ZL2.RtMSpec.gaddr envR
  frameR clientR W5E.RtStkA.hstkA rcoreR rownR glkR cost_riAX need_riAX chkmR ffrR ffheldR.
Proof.
  pose proof (mcost_nn 7176) as M1. pose proof (mcost_nn RT_PIECE_MAX) as M2.
  eapply RtM2RunInitJKB.rta_run_init_cJK with (cstk := W5E.RtStkA.cstkA) (zstk := W5E.RtStkA.zstkA) (ffcells :=
    ffcellsAX)
    (cost_ms := cost_msAX) (cost_di := RtDinitBXJK.dinit_costAX) (need_di := RtDinitBXJK.dinit_needAX)
    (cost_ii := RtIinitBXJK.iinit_costAX) (need_ii := RtIinitBXJK.iinit_needAX) (cost_ma := cost_maAX) (need_ma :=
      need_maAX).
  all: first
    [ exact (RtLawsRtbaXB.JMEVT_X _ _ _ _ MR_mat)| exact (RtLawsRtbaXB.LAWS_X rt_cstatic)| exact RtLawsRtbaB.MON_RTBA|
      exact DSR_K| exact ISR_K
    | exact RtLawsRtbaXB.L_cmono_X| exact RtLawsRtbaXB.L_cstate_X| exact RtLawsRtbaXB.L_csub_X| exact
      (RtLawsRtbaXB.LSE_X rt_cstatic)
    | exact RtLawsRtbaXB.LSF_X| exact (RtLawsRtbaXB.LSP_X rt_cstatic)| exact (RtLawsRtbaXB.LSA_X rt_cstatic)| exact
      (RtLawsRtbaXB.CLAWS_X rt_cstatic)
    | exact W5E.RtStkA.HRI_A| exact RtLawsRtbaXB.LFF_X| exact (RtLawsRtbaXB.LF8_X rt_cstatic)| exact (RtLawsRtbaXB.LF9_X
      rt_cstatic)
    | exact (RtLawsRtbaXB.LFP_X rt_cstatic)| exact (RtLawsRtbaXB.JLAWS_X rt_cstatic)| exact (RtLawsRtbaXB.GLK_MONO_X
      rt_cstatic)
    | exact CHKM_MOVE| exact MEMSETK_X| exact DINITK_X| exact IINITK_X| exact MALLOCK_X
    | (split; [intros; cbv [cost_msAX]; lia|];
       split; [intros; unfold RtDinitBXJK.dinit_costAX, W5BR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST;
               repeat match goal with
                      | |- context [mcost ?x] => let H := fresh "MC" in pose proof (mcost_nn x) as H; revert H;
                                                 generalize (mcost x)
                      end;
               intros; lia|];
       split; intros; cbv [RtIinitBXJK.iinit_costAX cost_maAX]; apply mcost_nn)
    | solve [intros; cbv [cost_riAX cost_msAX cost_maAX RtIinitBXJK.iinit_costAX]; lia]
    | solve [intros; cbv [need_riAX RtDinitBXJK.dinit_needAX]; lia]
    | solve [intros O pl R PL ds0; cbv [need_riAX RtIinitBXJK.iinit_needAX]; pose proof (dsownA_len ds0); lia]
    | solve [intros O pl R PL ds0 is0; cbv [need_riAX need_maAX]; pose proof (dsownA_len ds0);
             pose proof (ISOWN_LEN is0); lia]
    | solve [intros O pl R PL ds0 is0 q1; cbv [need_riAX need_maAX]; pose proof (dsownA_len ds0);
             pose proof (ISOWN_LEN is0); lia] ].
Qed.
End RunInitKA.
