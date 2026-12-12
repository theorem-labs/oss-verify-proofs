(*                           r5c (          s2,                  ;              ; carrier moved from             , base                    ): over an ABSTRACT
   client-statics Section Variable rt_cstatic in each Section that names the env, so the chain serves the M3 at
   CstaticNeA.client_static_ne (the file walk's OPENK / READK / CLOSEK take ERRNS).  The env laws at rt_cstatic
   are       's RtLawsRtbaX (LAWS / LSE / LSP / LSA / CLAWS / LF8 / LF9 / JLAWS / GLK_MONO) and the generic
   RtEnvAXLaws terms (L_cown := AXL_cown, LSO := AXL_sha_owned); the laws whose statement names no env stay
   RtLawsRtba's.  No other change. *)
(** F4 r1 (            ,           ;           s1,           ): this text over g-residue's           (r5's INFLATEK:
    cost_inflate reads the call's result (rc, is', used, out), cneed_inflate is its credit need, ipot the state's
    potential) and        's           RtM2IcWJK (IcW r3: no cost_icw; the walk's need nmw; memcmp spends none,
    CMZ; NMW3 ties cneed / inflate's charge / + memcmp's cost to nmw).  The theorem is ic_whole_spec_genJK at the
    new arity (.. glk need_icw ffr ffheld ipot nmw (fun _ => True)); the proof is still RtM2IcWJK.ic_wholeJK at
    the AX instance.  Re-cut from the KFIX row          (            ); the header below is that text's. *)
(** * ZL2W.RtIcWAXJK — the IcW instance at AX: inflate_call's whole-file K contract at the AX instance over RTBA
      (            ,           ; after DEFSTEPK, whose ICK this is).  NEW.
    [ic_whole_AXJK]: RtM2IcWDefsJK.ic_whole_spec_genJK (fun _ => True) (= ic_whole_specJK, RtDStepAXJK's ICK) at
    pc-inflate's RtLawsRtba instance (RT := RTBA, env / frame / client / ffr / ffheld / ffcells := RtEnvAX's AX forms
    with rt_slot5 := slot5_B, rt_cstatic := client_static, rt_flag5 := flag5_B, rt_allowB := allowBA; glk := glk2), with
    e := RtMSpecA.reffA, z := RtMSpecA.rzc_specA cu u2win, dsr / dsown := RtM0DRepA.dsrA / dsownA:
    RtM2IcWJK.ic_wholeJK applied there.
    Closed here: JMEVT (ImplJAProofs.JM_evt at ARTM_ms_RTBA), LAWS, MON, L_cmono, L_csub, LSE, LSF, LSO, LSP, LSA,
    CLAWS, LF3 (LFF), LF8, LF9, LAWSJK (JLAWS), GLK_MONO (RtLawsRtba); L_cstate, L_cwl, L_fclient (RtEnvAXLaws at
    RTBA's runtime facts); DSR_K (RtDsrKeepA.dsrA_keep); HCF (RtCfE2HomeAX.cf_e2_home_AX).
    Named hypotheses (each with its owner): MR_mat (JInstS.MRS_mat); ISR_K (the inflate rep, isr / isown abstract as in
    RtIendAXJK); HIC (the stack table, RtStkA); INFLATEK (the inflate K top at RTBA); MEMCMPK (       's memcmp K at
    AX); the cost rows CNN / CTIE / NTIE (the cost table). *)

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
  RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX RtM2KitA RtM2DefsA RtM2MemDefsA RtM2ZDefsA RtM2CoreA RtM2KitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import GzCallJ RtM2DefsJK RtM2ZDefsJK RtM2IcWDefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLaws RtEnvAXLawsJK2 RtLawsRtba RtM2IcWJK RtM0DRepA
  RtDsrKeepA RtCfE2HomeAX.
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
(* kitfix4 alias stage: Module IW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2IcWJK expanded *)
(* kitfix4 alias stage: Module DRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepA expanded *)
(* kitfix4 alias stage: Module DSK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDsrKeepA expanded *)
(* kitfix4 alias stage: Module CFH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCfE2HomeAX expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)

Section IcWAX.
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
(** the stack table (RtStkA) *)
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 112 + zstk ZInflate <= icstk /\ 112 + cstk RCMemcmp <= icstk.
(** the callees in their K form at this instance *)
Variable cost_inflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> (Z * zIS z * Z * list Z) -> Z.
Variable cneed_inflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable need_inflate : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable cost_memcmp : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> list Z -> list Z -> Z.
Variable need_icw : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> Z -> list Z -> Z.
(** F4 (r5 /        's          , the fix world): the inflate state's potential and the walk's need *)
Variable ipot : zIS z -> Z.
Variable nmw : Z.
Hypothesis INFLATEK : rta_inflate_specJK step nexit silent MR RTBA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR zstk isr isown glkR
  cost_inflate cneed_inflate need_inflate ffrR ffheldR ipot.
Hypothesis MEMCMPK : rta_memcmp_specJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR cstk glkR cost_memcmp ffrR
  ffheldR.
(** the cost table's rows *)
Hypothesis CMZ : forall O A B xs ys, cost_memcmp O A B xs ys <= 0.
Hypothesis NMW3 : forall Ob pl r R PE exp P p2 p2' rc is1 used outb off,
  cneed_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2' <= nmw
  /\ cost_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2'
       (rc, is1, used, outb)
     + cost_memcmp (((Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) ++ (m_obuf z r, RT_PIECE_MAX) :: [])
                      ++ isown is1) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r)) (PE + off) outb
                   (firstn (length outb) (skipn (Z.to_nat off) exp))
     <= nmw
  /\ cost_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2'
       (rc, is1, used, outb) <= nmw.
Hypothesis NTIE : forall Ob pl fuel r R PL PE MV exp P p2 p2',
  need_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2'
  <= need_icw Ob pl fuel r R PL PE MV exp.

(** L_fclient at AX: the AX client laws' keep and frame halves (as RtDStepAXJK.L_fclient_AX) *)
Lemma L_fclient_AXw : forall c s s' (m m' : mem) sp X a n,
  frameR c s s' m m' sp X -> clientR c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ clientR c s' sp a n.
Proof.
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

Theorem ic_whole_AXJK :
  ic_whole_spec_genJK step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR dsrR isr dsownR isown icstk
    glkR need_icw ffrR ffheldR ipot nmw (fun _ => True).
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K cstk zstk icstk HIC cost_inflate cneed_inflate need_inflate cost_memcmp need_icw ipot nmw INFLATEK MEMCMPK CMZ NMW3 NTIE.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2IcWJK.ic_wholeJK step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr rcX
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt step nexit silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ARTM_ms_RTBA MR_mat)
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR cstk zstk dsrR isr dsownR isown
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LAWS_X rt_cstatic) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.MON_RTBA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDsrKeepA.dsrA_keep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) ISR_K
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.L_cmono_RTBA (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cstate St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.L_csub_RTBA L_fclient_AXw
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_live_disj_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_user_write_RTBA)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSE_X rt_cstatic) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.LSF_RTBA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.af_acc_live_RTBA) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSP_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LSA_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.CLAWS_X rt_cstatic) icstk HIC
           glkR ffrR ffheldR ffcellsAX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.LFF_RTBA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LF8_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.LF9_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)
           cost_inflate cneed_inflate need_inflate cost_memcmp need_icw ipot nmw INFLATEK
           (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCfE2HomeAX.cf_e2_home_AX St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
              (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA)
           MEMCMPK CMZ NMW3 NTIE).
Qed.
End IcWAX.
