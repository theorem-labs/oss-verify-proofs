(*                           (date -u read          ), ASan 1.4 r4w1 (          s3: RtInflJd takes the WIDE malloc):
   HU2J_AXC's two RTCA malloc premises become the wide ones, in the same places, so RtM3AXAll.m3AX_allJ (untyped
   binders) needs no edit: MALLCHW_CA : MallocCoreJchw.malloc_coreJchw (                       ; at the instance
   RtcaMallocJw.mallc_RTCA_chw) and MALLOCVW_CA : RT_ifaceVIw.malloc_contractV_gen_w (        ; the instance ships
   with               's depot package). inflateInit_JdM / inflateEnd_JdM get the finite-chain core by
   malloc_coreJch_of_w. HU2J_AX (RTBA) unchanged. Edit table                                 over the w14a17rw copy
   5125eb04. *)
(** * ZL2W.RtU2JAX — uncompress2's J statement at the AX instance over RTBA, with IINITJ / IENDJ discharged (       ,
                ;           s1b: wire ia-jd-r1 into the M3-at-AX assembly).  NEW.
    [HU2J_AX]: RtU2J0.uncompress2_JMstmtF at RT := RTBA, the premise HU2J of text 3 (RtM2WholeAX), PROVED by
    RtU2J0.uncompress2_JAF with
      AF    := W5D/RtbaSlotsA.AF_RTBA,
      MSETV := W5D/RtbaLiftV.rtba_asan_memsetV,
      IINITJ := pc-inflate's ia-jd-r1 RtU2TwinsP.inflateInit_JdM (            's RtIinitJd), at AF_RTBA / MALLCH /
                MR_mat / MR_clV / rtba_asan_memsetV,
      IENDJ  := ia-jd-r1 RtU2TwinsP.inflateEnd_JdM (            's RtIendJd), at AF_RTBA / AXF_RTBA (W5D/RtcGlueA) /
                FREEC / MR_mat.
    Left NAMED (Section hypotheses, premises of the final M3): MR_mat, MR_clV, MALLCH, FREEC (as in texts 4 / 5), the
    zlib rep R with RD, SM2V (the 2-slot stack malloc contract at RTBA), INFLJW (inflate's J statement at RTBA: the
    inflate J proof), and HCU / HUW (cu / u2win are the spec functions). No Module alias of a big library.
    r3 (       ,           s1): [HU2J_AXC] below, HU2J through the RTCA -> RTBA J bridge, with no premise false at
    RTBA; the FUZZJ assembly takes it (RtM3AXAll.m3AX_allJ). HU2J_AX is r2's, unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
(* [        ASan 1.4,           s3] the wide malloc core (              's         ) and its finite-chain projection *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJchw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtCuSpec RtU2Twin0S RtU2TwinsS RtU2J0 RtU2TwinsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtInflJd RtU2InflBr RtBridgeCA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaLiftV OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmAF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaClosedV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
(* [        ASan 1.4] the wide malloc contract (              's RT_ifaceVIw         ) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVIw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)

Section U2JAX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RTBA.
Hypothesis MALLCH : malloc_coreJch step nexit silent MR RTBA ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC : free_coreJ step nexit silent MR RTBA ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
(** the zlib rep the run's inflate state lives in, at the ASan rep *)
Variable R : zrepsA.
Hypothesis RD : Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.zr_iA.
(** the 2-slot stack malloc contract at RTBA, and inflate's J statement (the inflate J proof) *)
Hypothesis SM2V : stack_malloc_contractV RTBA 2.
Hypothesis INFLJW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtWI step nexit silent MR RTBA R.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Hypothesis HCU : forall cb n, cu cb n = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.cu_spec cb n.
Hypothesis HUW : forall cb n, u2win cb n = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.u2win_spec cb n.

Theorem HU2J_AX : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2J0.uncompress2_JMstmtF step nexit silent MR RTBA cu u2win.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2J0.uncompress2_JAF with (R := R).
  all: first
    [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA
    | exact MR_mat | exact MR_P | exact SM2V | exact INFLJW | exact HCU | exact HUW
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.rtba_asan_memsetV
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsP.inflateInit_JdM;
       first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.AXF_RTBA
             | exact MALLCH | exact FREEC | exact MR_mat | exact MR_P | exact RD
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.rtba_asan_memsetV ])
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsP.inflateEnd_JdM;
       first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.AXF_RTBA
             | exact MALLCH | exact FREEC | exact MR_mat | exact MR_P | exact RD
             | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.rtba_asan_memsetV ]) ].
Qed.
End U2JAX.

(** r3 (          route (ii), the J route ruled           s1): HU2J at RTBA from uncompress2_JAF at RTCA, through
           's RtBridgeCA.uncompress2_J_CA_BA. HU2J_AX above needs SM2V at RTBA, which no RTBA state can meet (RTBA's
    frames are class 5 only;           's        census); at RTCA every V-class record is proved in live: AF :=
    RtcArtA.rtca_art_facts, SM2V := RtcSmA.rtca_stack_malloc_2V, MSETV := RtcaLiftV.rtca_asan_memsetV, AXF :=
    RtcGlueA.AXF_RTCA, RCV := RtcaClosedV.rtca_contractsV, SMVF0 / SMVF2 := RtcSmAF.rtca_stack_malloc_0VF / 2VF.
    IINITJ / IENDJ are ia-jd-r1's at RTCA, INFLJW pc-inflate's chain at RTCA. Left named: the malloc / free cores and
    MALLOCV AT RTCA (route (i):           's RtcaMallocJ.mallc_RTCA_ch and RtcaMallocV.rtca_mallocV_gen,
                  's free core), the rep R / RD, HCU / HUW, MR_mat / MR_clV. *)
Section U2JAXC.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.RTCA CE__ AR__ LAY).
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RTCA.
(** the cores and the V malloc contract at RTCA (route (i)); 1.4 (          s3): the malloc core and the V contract are the WIDE ones (finite or wild chain), as RtInflJd's inflate_JdC_c14 takes them; the init / end texts get the finite-chain core by MallocCoreJchw.malloc_coreJch_of_w *)
Hypothesis MALLCHW_CA : malloc_coreJchw step nexit silent MR RTCA ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC_CA : free_coreJ step nexit silent MR RTCA ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.
Hypothesis MALLOCVW_CA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVIw.malloc_contractV_gen_w RTCA.
Variable R : zrepsA.
Hypothesis RD : Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_zriA.zr_iA.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Hypothesis HCU : forall cb n, cu cb n = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.cu_spec cb n.
Hypothesis HUW : forall cb n, u2win cb n = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.u2win_spec cb n.

Theorem HU2J_AXC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2J0.uncompress2_JMstmtF step nexit silent MR RTBA cu u2win.
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtBridgeCA.uncompress2_J_CA_BA.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.rtca_art_facts CE__ AR__ LAY) as AFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaLiftV.rtca_asan_memsetV CE__ AR__ LAY AFC) as MSC.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2J0.uncompress2_JAF with (R := R).
  all: first
    [ exact AFC | exact MR_mat | exact MR_P | exact HCU | exact HUW | exact MSC
    | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmA.rtca_stack_malloc_2V CE__ AR__ LAY)
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsP.inflateInit_JdM;
       first [ exact AFC | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.AXF_RTCA CE__ AR__ LAY)
             | exact (malloc_coreJch_of_w step nexit silent MR RTCA ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k MALLCHW_CA) | exact FREEC_CA | exact MR_mat | exact MR_P | exact RD | exact MSC ])
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsP.inflateEnd_JdM;
       first [ exact AFC | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.AXF_RTCA CE__ AR__ LAY)
             | exact (malloc_coreJch_of_w step nexit silent MR RTCA ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k MALLCHW_CA) | exact FREEC_CA | exact MR_mat | exact MR_P | exact RD | exact MSC ])
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2InflBr.inflate_JdMstmtWI_of_RWE step nexit silent MR RTCA AFC R
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflJd.inflate_JdC_c14 step nexit silent MR RTCA
                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaClosedV.rtca_contractsV CE__ AR__ LAY)
                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmAF.rtca_stack_malloc_0VF CE__ AR__ LAY)
                 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcSmAF.rtca_stack_malloc_2VF CE__ AR__ LAY)
                 MALLOCVW_CA MR_mat MR_P MALLCHW_CA R RD)) ].
Qed.
End U2JAXC.
