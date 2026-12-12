(** * W5D.RtcaDeflTopI — my AX deflate and deflate_file K tops at RTBA, at the A5 tower instance, with every runtime
      premise discharged except AF (              ,           ;                   RTC for the zlib call).  NEW.
    [rtba_deflate_AXJK_I] / [rtba_deflate_file_AXJK_I] are W5D/RtcaDeflTop at the instance choices of        W5D/RtcGlueA
    (rt_slot5 := slot5_B, rt_cstatic := client_static, rt_flag5 := flag5_B, rt_allowB := allowBA), with
    ART_fr_held := ART_fr_held_RTCA, GKCS := KCS_RTCA, GKS := KS_RTCA, GKC := KC_RTCA, GK5 := K5_RTCA, GKSH := KSH_RTCA,
    and AF := unit-d W5D/RtcArtA.rtca_art_facts (                 ).
    Section hypotheses = what is left, all runtime-free (the same witnesses as at RTBA): MR_clV, MR_mat, ZSTK,
    DPATHG.
    F4 r5 (                         ; RtM2ZDefsJK F4 r5         , the fake-frame fix): deflate spends 0, so the deflate
    specs are at RtDeflAXJK r5's costF / needF / dpotF (all 0); the r2 output potential, its rate and the two
    model facts (Pd-out, Pd) are gone (no reader), and the donor is the free one (W5D/RtcaRCVF). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import GzCallJ RtM2ZDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLawsJK RtEnvAXLawsJK2 RtShome RtM2ZDefsJK RtM0DRepA RtDeflKitC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtDeflInpAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaDeflTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module S4 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4 expanded *)
(* kitfix4 alias stage: Module DS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState expanded *)
(* kitfix4 alias stage: Module ZIf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface expanded *)
(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
(* kitfix4 alias stage: Module RIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX expanded *)
(* kitfix4 alias stage: Module TOPC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaDeflTop expanded *)
(* kitfix4 alias stage: Module GL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA expanded *)
(* kitfix4 alias stage: Module RB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B expanded *)
(* kitfix4 alias stage: Module RBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag expanded *)
(* kitfix4 alias stage: Module RBS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)

Section RtcaDeflTopI.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RT := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArA.RTCA CE__ AR__ LAY).
Local Notation RTB := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.RTBA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Local Notation St := Prog.PState.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RtMSpecA.rzc_specA cu u2win).
Variable zstk : rt_zcallee -> Z.

Local Notation rt_slot5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.slot5_B.
Local Notation rt_cstatic := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.client_static.
Local Notation rt_flag5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.flag5_B.
Local Notation rt_allowB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA.

(** RtDeflAXJK l.109-120 word for word: the runtime-free premises *)
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis ZSTK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.ZA_DEFL_STACK <= zstk ZDeflate.
Hypothesis DPATHG : forall (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.deflate_state) (zc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.dinvq6G x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.dcall_wf zc ->
  0 <= flush <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input zc) < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_avail_out zc < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.defl_pathgA4 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input zc) flush (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_w_size x) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_hash_size x) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_lit_bufsize x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.set_strm x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call zc)) flush)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.set_strm x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call zc)).

Local Notation envB := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTB) (ART RTB) (rt_live RTB) (rt_frames RTB) (rt_sp0 RTB)
                         (rt_ceil RTB) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkB := (RtEnvAXLawsJK2.glk2 (St := St) RTB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTB) (rt_live RTB) (rt_frames RTB)
                         (rt_sp0 RTB) (rt_ceil RTB) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation heldB := (ffheldAX (St := St) (rts RTB) (ART RTB) (rt_frames RTB) rt_flag5).

Local Ltac close_glue :=
  first [ assumption
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcArtA.rtca_art_facts
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.ART_fr_held_RTCA | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KCS_RTCA | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KS_RTCA | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KC_RTCA | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.K5_RTCA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KSH_RTCA ].

Theorem rtba_deflate_AXJK_I :
  @RtM2ZDefsJK.rta_deflate_specJK step nexit silent MR RTB St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envB (frameAX (St := St))
    (clientAX (St := St)) zstk (RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) (RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) glkB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.costF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.needF
    (ffrAX (St := St)) heldB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX.cinpAX
    (fun ds : zDS z => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.dpotF (snd ds)).
Proof using CE__ AR__ LAY step nexit silent MR cu u2win zstk MR_P MR_mat ZSTK DPATHG. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaDeflTop.rtba_deflate_AXJK_viaC; close_glue. Qed.

Theorem rtba_deflate_file_AXJK_I :
  @RtM2ZDefsJK.rta_deflate_spec_fileJK step nexit silent MR RTB St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envB (frameAX (St := St))
    (clientAX (St := St)) zstk (RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) (RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) glkB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.costF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.needF
    (ffrAX (St := St)) heldB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX.cinpAX
    (fun ds : zDS z => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAXJK.dpotF (snd ds)).
Proof using CE__ AR__ LAY step nexit silent MR cu u2win zstk MR_P MR_mat ZSTK DPATHG. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaDeflTop.rtba_deflate_file_AXJK_viaC; close_glue. Qed.
End RtcaDeflTopI.
