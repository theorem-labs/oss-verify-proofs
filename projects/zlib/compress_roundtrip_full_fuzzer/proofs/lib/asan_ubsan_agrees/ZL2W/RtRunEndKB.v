(* [B14]                         DEV d1: ISR_ENDA in RtIendBXJK 1.4's form, word for word (window pointer at state + 88, 1.3.1: + 72); the ASan twin is unit-d's a14 RtRunEndKA. *)
(* B bridge DEV (            ,           ;           s3):             's c4b-out RtRunEndKA after           r4 (md5                                 ), its B modules pointed at (                 ) *)
(*               (          ): ZL2W/RtRunEndKA.v from ZL2W/RtRunEndKA.v, stage md5                                  *)
(** * ZL2W.RtRunEndKA —                   (          s5a: RUNENDK, the harness K instance at RTBA with the AX tops;
      g-residue        s3: isr / isown as Variables with their keep laws as hypotheses, run_end's cost the sum of its
      callees').  NEW.
    [rta_run_end_KA]: RtM2MemDefsJKB.rta_run_end_specJK (RtM2MemJKB's RUNENDK) at the AX instance over RT := RTBA:
      e := RtMSpecA.reffA, z := rzc_specA cu u2win, env := envAX at (slot5_B, rt_cstatic, flag5_B, allowBA),
      frameAX / clientAX / ffrAX / ffheldAX (flag5_B), glk := RtEnvBXLawsJK2.glk2, hstk := RtStkA.hstkA,
      rcore := rcore_cA at dsr := RtM0DRepB.dsrA (RtDendBXJK's rep) and an abstract inflate rep isr,
      cost := [cost_reAX] (deflateEnd's + inflateEnd's + the two frees', so CTIE is Z.le_refl), each free at
      [cost_frAX] = 0 (the least RtFreeKAX's COSTF allows; = 16 in all, ZA_END_COST).
    It is g-residue's RtM2RunEndJKB.rta_run_end_cJK (        ) with its Section discharged:
    - the laws: ZL2W/RtLawsRtbaX (RtLawsRtba's proofs, word for word, at an abstract rt_cstatic), JMEVT_X there,
      and MON := RtLawsRtba.MON_RTBA;
    - the callees: FREEK :=             's RtFreeKAX.rta_free_AXJK (      ), DENDK := RtDendBXJK.rta_dend_AXJK,
      IENDK := RtIendBXJK.rta_iend_AXJK, each with RtcGlueA's RTBA runtime facts (AXF / KS / KC / K5 / KSH /
      ART_fr_det) and RtbaSlotsA.AF_RTBA;
    - the stacks: RtStkA's tables (HRE_A, ZSTK_dendA, ZSTK_iendA, and cstkA RCFree = RT_STACK).
    rt_cstatic is a Variable with KCS (rt_cstatic a -> client_static a), so the text serves FUZZJ at
    W5D/CstaticNeA.client_static_ne (KFIX, KCS := KCS_ne) and at client_static (KCS := fun a h => h).
    NAMED hypotheses, each until its owner's text lands (none is assumed in a shipped closure):
    - FREEC / FREECH: the runtime's free core, plain and chain forms.  Both are CLOSED at the A5InstA instance
      (step nstep_ok, nexit, silent mem_node, MR JInstS.MRS): W5D/FreeJClosed.freec_RTBA_closed and             's
      W5D/FreeJch.freec_RTBA_closed_ch (      ); MR_mat there is JInstS.MRS_mat (the       applies all three);
    - DSR_K at dsrA:             's open point (a) (          s4a);
    - isr / isown, ISR_ENDA (RtIendBXJK's form, word for word; r2:        's RtIendBXJK r2         , with the K pre's
      zpub as a premise), ISR_K: g-residue's text 2 (the AX inflate rep; at isr := RtIRepAX.isrA they are
      RtIEndRepAX.isrA_end and RtIRepAX.isrA_keep). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvLawsJ2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2CoreB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2DefsJKB RtM2ZDefsJKB RtM2MemDefsJKB RtM2RunEndJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB RtM0DRepB RtDendBXJK RtIendBXJK RtFreeKBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaXB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.
(* B (            ;           (i)): the Require of W5D/FreeJClosed / FreeJch dropped: never cited *)
(* B (            ): W5D/JInstS dropped: never cited (the FreeJch case) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Module RGA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.
Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.
Module NXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDendBXJK.
Module IXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIendBXJK.
Module FKX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtFreeKBX.
Module RE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2RunEndJKB.
Module MCJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Module FCH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.
Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Module IER := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR.
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Module GR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** each free's cost: the least RtFreeKAX's COSTF allows *)
Definition cost_frAX (O1 O2 : list (RMS.gptr * Z)) (p : RMS.gptr) (n : Z) : Z := 0.

Section RunEndKA.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
(** the runtime's free core, plain (RtDendBXJK / RtIendBXJK) and chain (RtFreeKAX) forms; closed at A5InstA's
    instance below *)
Hypothesis FREEC : MCJ.free_coreJ step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
Hypothesis FREECH : FCH.free_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
(** the client statics the runtime keeps (CstaticNeA.client_static_ne in KFIX) *)
Variable rt_cstatic : Z -> Prop.
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.

(** the deflate stream rep is RtDendBXJK's (RtM0DRepB.dsrA); its keep law is             's open point (a) *)
Hypothesis DSR_K : forall (ds : RMP.zDS zA) (m m' : mem) S, RDA.dsrA RMS.gptr RMS.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (RDA.dsownA RMS.gptr ds)) m m' -> RDA.dsrA RMS.gptr RMS.gaddr ds m' S.
(** the inflate stream rep, abstract (g-residue's text 2): RtIendBXJK's one fact, word for word, and the keep law *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMS.gptr * Z).
(* r2 (       ;                order finding,           s2):        's RtIendBXJK r2 form, word for word: the
   stream's public 48 bytes come from the K pre (its zpub), not from isr *)
Hypothesis ISR_ENDA : forall (is : RMP.zIS zA) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte), isr is m S ->
  rw_cells psegs m S (ZI.zs_pub ni ai ti no ao to p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps : RMS.gptr),
    GR.ii_s is = ps
    /\ rw_cells psegs m S (IER.ibr_strmF ni ai ti no ao to p1 p2 msgp (RMS.gaddr ps) jdt adl jrs)
    /\ rw_cells psegs m (RMS.gaddr ps) [C8 (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ RMS.gaddr ps mod 8 = 0
    /\ ((exists (pw : RMS.gptr) (nw : Z), GR.ii_w is = Some pw
           /\ rw_cells psegs m (RMS.gaddr ps + 88) [C8 (Z_to_bv 64 (RMS.gaddr pw))] /\ 0 <= nw
           /\ Permutation (map (oblk RMS.gaddr) (isown is)) [(RMS.gaddr pw, nw); (RMS.gaddr ps, 7176)])
        \/ (GR.ii_w is = None /\ rw_cells psegs m (RMS.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (oblk RMS.gaddr) (isown is)) [(RMS.gaddr ps, 7176)])).
Hypothesis ISR_K : forall (is : RMP.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown is)) m m' -> isr is m' S.

(** the instance (RtLawsRtba's, at rt_cstatic) *)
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

(** run_end's cost: its four calls' (RtM2RunEndJKB's CTIE, left side) *)
Definition cost_reAX (Ob : list (RMS.gptr * Z)) (r : mrun zA) (R PL : Z) (fin : bool) : Z :=
  NXJ.dend_costAX (Ob ++ isown (m_is zA r) ++ [(m_cbuf zA r, RT_PIECE_MAX); (m_obuf zA r, RT_PIECE_MAX)]) (m_ds zA r)
    (R + 8)
  + IXJ.iend_costAX (Ob ++ [(m_cbuf zA r, RT_PIECE_MAX); (m_obuf zA r, RT_PIECE_MAX)]) (m_is zA r) (R + 120)
  + cost_frAX Ob [(m_obuf zA r, RT_PIECE_MAX)] (m_cbuf zA r) RT_PIECE_MAX
  + cost_frAX Ob [] (m_obuf zA r) RT_PIECE_MAX.

(** ** the three callees at the instance *)
Local Ltac rt_facts :=
  first [ exact RSA.AF_RTBA| exact RGA.AXF_RTBA| exact RGA.ART_fr_det_RTBA| exact KCS| exact RGA.KS_RTBA
        | exact RGA.KC_RTBA| exact RGA.K5_RTBA| exact RGA.KSH_RTBA| exact FREEC| exact FREECH| exact MR_mat
        | solve [intros; cbv [cost_frAX]; lia]| exact ISR_ENDA| exact STK.ZSTK_dendA| exact STK.ZSTK_iendA
        | (cbv [STK.cstkA]; lia) ].

Lemma FREEK_X : RtM2DefsJKB.rta_free_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR STK.cstkA glkR
  cost_frAX ffrR ffheldR.
Proof. eapply FKX.rta_free_AXJK; rt_facts. Qed.

Lemma DENDK_X : RtM2ZDefsJKB.rta_dend_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR STK.zstkA
  (RDA.dsrA RMS.gptr RMS.gaddr) (RDA.dsownA RMS.gptr) glkR NXJ.dend_costAX ffrR ffheldR.
Proof. eapply NXJ.rta_dend_AXJK; rt_facts. Qed.

Lemma IENDK_X : RtM2ZDefsJKB.rta_iend_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR STK.zstkA
  isr isown glkR IXJ.iend_costAX ffrR ffheldR.
Proof. eapply IXJ.rta_iend_AXJK; rt_facts. Qed.

(** ** RUNENDK *)
Theorem rta_run_end_KA : RtM2MemDefsJKB.rta_run_end_specJK step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR
  STK.hstkA rcoreR rownR glkR cost_reAX ffrR ffheldR.
Proof.
  eapply RE.rta_run_end_cJK with (cstk := STK.cstkA) (zstk := STK.zstkA) (ffcells := ffcellsAX)
    (cost_free := cost_frAX) (cost_dend := NXJ.dend_costAX) (cost_iend := IXJ.iend_costAX).
  all: first
    [ exact (LX.JMEVT_X _ _ _ _ MR_mat)| exact (LX.LAWS_X rt_cstatic)| exact LR.MON_RTBA| exact DSR_K| exact ISR_K
    | exact LX.L_cmono_X| exact LX.L_cstate_X| exact LX.L_csub_X| exact (LX.LSE_X rt_cstatic)
    | exact LX.LSF_X| exact (LX.LSP_X rt_cstatic)| exact (LX.LSA_X rt_cstatic)| exact (LX.CLAWS_X rt_cstatic)
    | exact STK.HRE_A| exact LX.LFF_X| exact (LX.LF8_X rt_cstatic)| exact (LX.LF9_X rt_cstatic)
    | exact (LX.LFP_X rt_cstatic)| exact (LX.JLAWS_X rt_cstatic)| exact (LX.GLK_MONO_X rt_cstatic)
    | exact FREEK_X| exact DENDK_X| exact IENDK_X
    | solve [split; [intros; cbv [cost_frAX]; lia|
                    split; intros; cbv [NXJ.dend_costAX IXJ.iend_costAX Zlib_iface.ZA_END_COST]; lia]]
    | (intros; unfold cost_reAX; apply Z.le_refl) ].
Qed.
End RunEndKA.

