(*                           r5c (          s2,                  ;              ): over an ABSTRACT
   client-statics Section Variable rt_cstatic in each Section that names the env, so the chain serves the M3 at
   CstaticNeA.client_static_ne (the file walk's OPENK / READK / CLOSEK take ERRNS).  The env laws at rt_cstatic
   are       's RtLawsRtbaX (LAWS / LSE / LSP / LSA / CLAWS / LF8 / LF9 / JLAWS / GLK_MONO) and the generic
   RtEnvAXLaws terms (L_cown := AXL_cown, LSO := AXL_sha_owned); the laws whose statement names no env stay
   RtLawsRtba's.  No other change. *)
(** * ZL2W.RtDStepFAXJK — DSTEPFK: the harness's deflate_step FILE-walk K spec at the AX instance over RTBA
      (            ,           ;           s3, g-residue's done-list (b)).  NEW.
    [rta_deflate_step_file_AXJK]: RtM2DStepFileDefsJK.rta_deflate_step_file_specJK at pc-inflate's RtLawsRtba instance
    (the same instance as RtDStepAXJK: RT := RTBA, env / frame / client / ffr / ffheld / ffcells := RtEnvAX's AX forms
    with rt_slot5 := slot5_B, rt_cstatic := client_static, rt_flag5 := flag5_B, rt_allowB := allowBA; glk := glk2),
    with e := RtMSpecA.reffA, z := RtMSpecA.rzc_specA cu u2win, dsr / dsown := RtM0DRepA.dsrA / dsownA,
    rcore := RtM2CoreA.rcore_cA, rown := rown_c: RtM2DStepFJK.rta_deflate_step_file_cJK applied there.
    Closed here: JMEVT (ImplJAProofs.JM_evt at ARTM_ms_RTBA), LAWS, MON, L_cmono, L_csub, L_cown, LSE, LSF, LSO, LSP,
    LSA, CLAWS, LF3 (LFF), LF8, LF9, LAWSJK (JLAWS), GLK_MONO (RtLawsRtba); L_cstate, L_cwl, L_fdrop2 (RtEnvAXLaws at
    RTBA's runtime facts); DSR_K (RtDsrKeepA.dsrA_keep).  (The file walk takes no L_fclient and no L_cin_sub.)
    Named hypotheses (each with its owner): MR_mat (JInstS.MRS_mat); ISR_K (the inflate rep, isr / isown abstract as in
    RtIendAXJK); the file compare FCMP / Oc with FSTAB / FHOME (the file walk's caller); HDS (the stack table, RtStkA);
    DEFLATEK (the file form, rta_deflate_spec_fileJK, at this instance); ICK (the IcF / ic_gen instance at AX, its post
    es_relA ∧ FCMP over [] / Oc); the cost rows CB0 / CBD / CBI / CTIE / NPOT (the cost table).
    F4 r5 (                         ,           s1;                   ; one carrier,              does not edit): the
    callees at leaf r5 (cost at the result, cneed_deflate, dpot) and ICGen r4 (need, ipot, nmw); the cost rows are
    HNW / HND / IP0 / DP0 / RPOT / RPB / RPS / RNM / NPOT (the walk's d2b / m10 rows, rates 0: a fake frame costs no
    credit); the step spec takes rpot rpb rps nmd.  The rows named above r5 are history.
    In the consumer's form below, ICK, need_icg / need_dsf and NPOT are per (fd, eb).
    [rta_deflate_step_file_AXJK_fcmp]: the CONSUMER's form (         RtM2FileJK's DSTEPFK hypothesis: forall fd eb,
    FCMP := fcmpA z addr fd eb, Oc := [(eb, RT_PIECE_MAX)], costs indexed by fd eb), with FSTAB / FHOME proved here
    (fcmpA_stableA / fcmpA_home); ICK and CBI / CTIE / NPOT are then taken per (fd, eb). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes FP ITree Nodes Ceiling RzCPS MState Mem Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs
  RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX RtM2KitA RtM2DefsA RtM2MemDefsA RtM2ZDefsA RtM2CoreA RtM2KitA2
  RtM2DStepFileDefs RtM2DStepFileDefsA RtM2FileDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import GzCallJ RtM2ZDefsJK RtM2ICGenDefsJK RtM2DStepFileDefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLaws RtEnvAXLawsJK2 RtLawsRtba RtM2DStepFJK RtM0DRepA
  RtDsrKeepA RtDeflInpAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Import ListNotations.
Open Scope Z_scope.

Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws expanded *)
(* kitfix4 alias stage: Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2 expanded *)
(* kitfix4 alias stage: Module RL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba expanded *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
(* kitfix4 alias stage: Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX expanded *)
(* kitfix4 alias stage: Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA expanded *)
(* kitfix4 alias stage: Module DSF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2DStepFJK expanded *)
(* kitfix4 alias stage: Module DRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA expanded *)
(* kitfix4 alias stage: Module DSK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDsrKeepA expanded *)
(* kitfix4 alias stage: Module RIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)

Section DStepFAX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.
(** r5c (          s2): the client statics, abstract (CstaticNeA.client_static_ne at FUZZJ's instance) *)
Variable rt_cstatic : Z -> Prop.

(** the instance: RtLawsRtba's section 0 (as in RtDStepAXJK) *)
Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).

Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
(** JInstS.MRS_mat at the instance *)
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation dsrR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr).
Local Notation dsownR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr).
(** the inflate rep, abstract (g-residue's isrA), with its keep law *)
Variable isr : zIS z -> mem -> Z -> Prop.
Variable isown : zIS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (isown is)) m m' ->
  isr is m' S.
(** the file compare the walk carries (its caller's) *)
Variable FCMP : mrun z -> St -> mem -> Z -> Prop.
Variable Oc : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis FSTAB : fcmp_stableA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr FCMP Oc.
Hypothesis FHOME : fcmp_home z FCMP Oc.
(** the stack table (RtStkA) *)
Variable zstk : rt_zcallee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable icstk : Z.
Hypothesis HDS : 0 <= zstk ZDeflate /\ 0 <= icstk /\ 288 + zstk ZDeflate <= hstk HDeflateStep
  /\ 288 + icstk <= hstk HDeflateStep.
(** the callees in their K form at this instance (file forms; F4 r5,           14b49882: leaf r5 on GzCallJ3,
    ICGen r4; each callee charged by its potential's drop alone) *)
Variable cost_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z * zDS z * Z * list Z -> Z.
Variable cneed_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable dpot : zDS z -> Z.
Variable need_icg : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> Z.
Variable ipot : zIS z -> Z.
Variable nmw : Z.
Hypothesis DEFLATEK : rta_deflate_spec_fileJK step nexit silent MR RTBA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstk dsrR dsownR
  glkR cost_deflate cneed_deflate ffrR ffheldR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX.cinpAX dpot.
Hypothesis ICK : ic_gen_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR dsrR isr dsownR
  isown icstk glkR need_icg ffrR ffheldR ipot nmw
  (fun r s m R => es_relA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_es z r) 0 m R /\ FCMP r s m R) [] Oc.
(** the cost table's rows (F4 r5: RtM2DStepFJK m10's) *)
Variable nmx : Z.
Hypothesis HNW : nmw <= nmx.
Hypothesis HND : forall O1 O2 pq kq ds S0 P Q room fl din p1 p2,
  cneed_deflate O1 O2 pq kq ds S0 P Q room fl din p1 p2 <= nmx.
Hypothesis IP0 : forall is, 0 <= ipot is.
Hypothesis DP0 : forall ds, 0 <= dpot ds.
Variable rpot : mrun z -> Z.
Variable rpb rps nmd : Z.
Hypothesis RPOT : forall r, rpot r = dpot (m_ds z r) + ipot (m_is z r).
Hypothesis RPB : 0 <= rpb.
Hypothesis RPS : 0 <= rps.
Hypothesis RNM : nmx <= nmd.
Variable need_dsf : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> list Z -> Z -> Z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> Z.
Hypothesis NPOT : forall Obs pl fuel r R PL Q p fl room pb kb fuel2 r2 MV2,
  Z.of_nat (length (rown_c z dsownR isown r2)) + need_icg Obs pl fuel2 r2 R PL MV2
  <= Z.of_nat (length (rown_c z dsownR isown r)) + need_dsf Obs pl fuel r R PL Q p fl room pb kb.

Theorem rta_deflate_step_file_AXJK :
  @rta_deflate_step_file_specJK step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
    hstk (rcore_cA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr dsrR isr) (rown_c z dsownR isown) FCMP Oc glkR need_dsf ffrR ffheldR rpot rpb rps nmd.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K FCMP Oc FSTAB FHOME zstk hstk icstk HDS cost_deflate cneed_deflate dpot need_icg ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 rpot rpb rps nmd RPOT RPB RPS RNM need_dsf NPOT.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2DStepFJK.rta_deflate_step_file_cJK step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ARTM_ms_RTBA MR_mat)
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstk hstk dsrR isr dsownR isown icstk FCMP Oc FSTAB FHOME
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LAWS_X rt_cstatic) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.MON_RTBA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDsrKeepA.dsrA_keep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) ISR_K
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.L_cmono_RTBA (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cstate St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.L_csub_RTBA
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_live_disj_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_user_write_RTBA)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cown (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA)
              (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_fdrop2 _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSE_X rt_cstatic) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.LSF_RTBA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.af_acc_live_RTBA) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSP_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSA_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.CLAWS_X rt_cstatic) HDS
           glkR ffrR ffheldR ffcellsAX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.LFF_RTBA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LF8_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LF9_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)
           cost_deflate cneed_deflate dpot need_icg ipot nmw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX.cinpAX DEFLATEK ICK nmx HNW HND IP0 DP0 rpot rpb rps nmd
           RPOT RPB RPS RNM need_dsf NPOT).
Qed.
End DStepFAX.

(** ** FSTAB / FHOME at the consumer's compare: FCMP := fcmpA fd eb, Oc := [(eb, RT_PIECE_MAX)] (          's
    RtM2FileDefs.fcmp_keep / fcmp_in_home, at the AX image: RtM2KitA2.wr_at_keeps_rA) *)
Section FcmpA.
Context {St ptr : Type}.
Variable zz : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.

Lemma fcmpA_stableA : forall fd eb, fcmp_stableA zz addr (fcmpA zz addr fd eb) [(eb, RT_PIECE_MAX)].
Proof.
  intros fd2 eb. unfold fcmp_stableA.
  intros r r' s s' m m' R ((buf & EB) & A0 & A1 & W) E K.
  split; [exists buf; rewrite E; exact EB|]. split; [exact A0|]. split; [exact A1|].
  eapply (wr_at_keeps_rA _ m m' (addr eb) RT_PIECE_MAX (addr eb) (addr eb + RT_PIECE_MAX));
    [exact K| left; reflexivity| lia| lia| exact W].
Qed.

Lemma fcmpA_home : forall fd eb, fcmp_home zz (fcmpA zz addr fd eb) [(eb, RT_PIECE_MAX)].
Proof.
  intros fd2 eb. unfold fcmp_home.
  intros r s m R fd' eb' buf ((buf0 & E0) & _) E. rewrite E0 in E. injection E as H1 H2 H3.
  rewrite <- H2. left. reflexivity.
Qed.
End FcmpA.

(** ** DSTEPFK in the consumer's form (        's RtM2FileJK.DSTEPFK: [forall fd eb], FCMP := fcmpA z addr fd eb,
    Oc := [(eb, RT_PIECE_MAX)], costs indexed by fd eb): rta_deflate_step_file_AXJK there, FSTAB / FHOME closed.
    The IcF instance (ICK), its need and NPOT are taken per (fd, eb) (F4 r5). *)
Section DStepFAXfcmp.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.
(** r5c (          s2): the client statics, abstract (CstaticNeA.client_static_ne at FUZZJ's instance) *)
Variable rt_cstatic : Z -> Prop.
Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).

Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Local Notation dsrR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr).
Local Notation dsownR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr).
Variable isr : zIS z -> mem -> Z -> Prop.
Variable isown : zIS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (isown is)) m m' ->
  isr is m' S.
Variable zstk : rt_zcallee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable icstk : Z.
Hypothesis HDS : 0 <= zstk ZDeflate /\ 0 <= icstk /\ 288 + zstk ZDeflate <= hstk HDeflateStep
  /\ 288 + icstk <= hstk HDeflateStep.
Variable cost_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z * zDS z * Z * list Z -> Z.
Variable cneed_deflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable dpot : zDS z -> Z.
Variable need_icg : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> Z.
Variable ipot : zIS z -> Z.
Variable nmw : Z.
Hypothesis DEFLATEK : rta_deflate_spec_fileJK step nexit silent MR RTBA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstk dsrR dsownR
  glkR cost_deflate cneed_deflate ffrR ffheldR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflInpAX.cinpAX dpot.
Hypothesis ICK : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr),
  ic_gen_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR dsrR isr dsownR isown icstk glkR
    (need_icg fd eb) ffrR ffheldR ipot nmw
    (fun r s m R => es_relA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_es z r) 0 m R /\ fcmpA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
(** the cost table's rows (F4 r5), the step's need per (fd, eb) *)
Variable nmx : Z.
Hypothesis HNW : nmw <= nmx.
Hypothesis HND : forall O1 O2 pq kq ds S0 P Q room fl din p1 p2,
  cneed_deflate O1 O2 pq kq ds S0 P Q room fl din p1 p2 <= nmx.
Hypothesis IP0 : forall is, 0 <= ipot is.
Hypothesis DP0 : forall ds, 0 <= dpot ds.
Variable rpot : mrun z -> Z.
Variable rpb rps nmd : Z.
Hypothesis RPOT : forall r, rpot r = dpot (m_ds z r) + ipot (m_is z r).
Hypothesis RPB : 0 <= rpb.
Hypothesis RPS : 0 <= rps.
Hypothesis RNM : nmx <= nmd.
Variable need_dsf : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z ->
  list Z -> Z -> Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> Z.
Hypothesis NPOT : forall fd eb Obs pl fuel r R PL Q p fl room pb kb fuel2 r2 MV2,
  Z.of_nat (length (rown_c z dsownR isown r2)) + need_icg fd eb Obs pl fuel2 r2 R PL MV2
  <= Z.of_nat (length (rown_c z dsownR isown r)) + need_dsf fd eb Obs pl fuel r R PL Q p fl room pb kb.

Theorem rta_deflate_step_file_AXJK_fcmp : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr),
  @rta_deflate_step_file_specJK step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR
    hstk (rcore_cA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr dsrR isr) (rown_c z dsownR isown) (fcmpA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr fd eb) [(eb, RT_PIECE_MAX)] glkR
    (need_dsf fd eb) ffrR ffheldR rpot rpb rps nmd.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K zstk hstk icstk HDS cost_deflate cneed_deflate dpot need_icg ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 rpot rpb rps nmd RPOT RPB RPS RNM need_dsf NPOT.
  intros fd eb.
  exact (rta_deflate_step_file_AXJK rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K
           (fcmpA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr fd eb) [(eb, RT_PIECE_MAX)] (fcmpA_stableA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr fd eb) (fcmpA_home z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr fd eb)
           zstk hstk icstk HDS cost_deflate cneed_deflate dpot (need_icg fd eb) ipot nmw DEFLATEK (ICK fd eb)
           nmx HNW HND IP0 DP0 rpot rpb rps nmd RPOT RPB RPS RNM (need_dsf fd eb) (NPOT fd eb)).
Qed.
End DStepFAXfcmp.
