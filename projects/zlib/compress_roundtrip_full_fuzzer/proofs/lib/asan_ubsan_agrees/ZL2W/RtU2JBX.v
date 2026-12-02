(* mmap-port            r2 (          s1; pc-inflate        s3): r1 (       ,         ) with its Section hypothesis
   INFLJW_CA gone: inflate's J statement at RTCA is pc-inflate's ZL2W/RtInflJWCB.INFLJW_CA_B (         ), used by
   `eapply ..; eassumption` in HU2J0_CA. Over the final header texts (      ) and        , INFLJW_CA_B's header walks
   drop out, so it needs only premises this Section already has: MR_mat, MR_clV, MALLCH_CA, RD. Nothing else changes;
   HU2J_BXC's statement is r1's. *)
(*                    (B 1.4,           s1): MALLCH_CA -> MALLCHW_CA (the wide core INFLJW_CA_B takes); the
   init / end texts get the finite core by MallocCoreJchw.malloc_coreJch_of_w, as A's RtU2JAX.HU2J_AXC. *)
(** * ZL2W.RtU2JBX — uncompress2's J statement at the B (RT-both) AX instance over W5E's RTBA, through the RTCA bridge
      (mmap-port,           ;           s2: the B twin of        's RtU2JAX.HU2J_AXC, ovl-bra2       ).  NEW.
    [HU2J_BXC]: the premise HU2J of B's text 3 (unit-d's RtM2WholeBX: RtU2JSB.uncompress2_JMstmtF at RTBA), by
    RtBridgeCB.uncompress2_J_CA_BA over        's RtU2J0B.uncompress2_JAF at W5E's RTCA, where:
      AF     := W5E/RtcArtA.rtca_art_facts,
      SM2V   := W5E/RtcSmA.rtca_stack_malloc_2V,
      MSETV  := W5E/RtcaLiftV.rtca_asan_memsetV,
      IINITJ / IENDJ := ib-jd-r1's RtU2TwinsPB.inflateInit_JdM / inflateEnd_JdM at RTCA, with AXF := W5E/RtcGlueA.AXF_RTCA,
      INFLJW :=          's RtInflJWCB.INFLJW_CA_B (r2).
    RtU2J0B's statement is RtU2JSB's word for word (            's cut of the same carry), so the two close by
    conversion.
    Left NAMED (Section hypotheses), as in A's HU2J_AXC: MR_mat, MR_clV, the cores at RTCA (MALLCH_CA, FREEC_CA:
              's /               's B twins), the rep R / RD, HCU / HUW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
(* [        B 1.4] the wide malloc core (finite or wild chain), as RtInflJdB's inflate_JdC_c14 takes it *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJchw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArtA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaLiftV OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcSmA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtCuSpec RtU2Twin0SB RtU2J0B RtU2TwinsPB RtU2JSB RtBridgeCB RtInflJWCB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Open Scope Z_scope.

Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.

Section U2JBXC.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTCA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.RTCA CE__ AR__ LAY).
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.RTBA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable MR RTCA.
(** the cores at RTCA (route (i) at B) *)
Hypothesis MALLCHW_CA : malloc_coreJchw step nexit silent MR RTCA ps_so RMSA.a_malloc_k.
Hypothesis FREEC_CA : free_coreJ step nexit silent MR RTCA ps_so RMSA.a_free_k.
(** the zlib rep the run's inflate state lives in *)
Variable R : zrepsA.
Hypothesis RD : Zlib_iface.zr_iA R = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_zriA.zr_iA.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Hypothesis HCU : forall cb n, cu cb n = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec cb n.
Hypothesis HUW : forall cb n, u2win cb n = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec cb n.

(**        's proof at RTCA, in its own statement *)
Lemma HU2J0_CA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2J0B.uncompress2_JMstmtF step nexit silent MR RTCA cu u2win.
Proof.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArtA.rtca_art_facts CE__ AR__ LAY) as AFC.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaLiftV.rtca_asan_memsetV CE__ AR__ LAY AFC) as MSC.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2J0B.uncompress2_JAF with (R := R).
  all: first
    [ exact AFC | exact MR_mat | exact MR_P | exact HCU | exact HUW | exact MSC
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJWCB.INFLJW_CA_B; eassumption)
    | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcSmA.rtca_stack_malloc_2V CE__ AR__ LAY)
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2TwinsPB.inflateInit_JdM;
       first [ exact AFC | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.AXF_RTCA CE__ AR__ LAY)
             | exact (malloc_coreJch_of_w step nexit silent MR RTCA ps_so RMSA.a_malloc_k MALLCHW_CA) | exact FREEC_CA | exact MR_mat | exact MR_P | exact RD | exact MSC ])
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2TwinsPB.inflateEnd_JdM;
       first [ exact AFC | exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.AXF_RTCA CE__ AR__ LAY)
             | exact (malloc_coreJch_of_w step nexit silent MR RTCA ps_so RMSA.a_malloc_k MALLCHW_CA) | exact FREEC_CA | exact MR_mat | exact MR_P | exact RD | exact MSC ]) ].
Qed.

(** text 3's HU2J at B's RTBA *)
Theorem HU2J_BXC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.uncompress2_JMstmtF step nexit silent MR RTBA cu u2win.
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBridgeCB.uncompress2_J_CA_BA.
  exact HU2J0_CA.
Qed.
End U2JBXC.
