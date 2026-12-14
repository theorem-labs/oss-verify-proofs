(** * ZL2W.RtIcWBXJK —                    (                           s1): the B discharger of MemBX's ICK, the B
      twin of RtIcWAXJK (               r5c, live         ).  NEW.
    [ic_whole_BXJK]: RtM2IcWDefsJKB.ic_whole_spec_genJK (fun _ => True) (= ic_whole_specJK; RtM2MemBX's ICK, word for
    word) at the AX instance over RT := RTBA (W5E), env / frame / client / ffr / ffheld / ffcells := RtEnvBX's AX forms
    at (slot5_B, an ABSTRACT rt_cstatic, flag5_B, allowBA), glk := RtEnvBXLawsJK2.glk2, e := RtMSpecA.reffA,
    z := RtMSpecA.rzc_specA cu u2win, dsr / dsown := RtM0DRepB.dsrA / dsownA: RtM2IcWJKB.ic_wholeJK applied there.
    Closed here: JMEVT (RtLawsRtbaXB.JMEVT_X), LAWS, LSE, LSP, LSA, CLAWS, LF8, LF9, LAWSJK, GLK_MONO (RtLawsRtbaXB);
    MON, L_cmono, L_csub, LSF, LF3 (RtLawsRtbaB); L_cstate, L_cwl, LSO, L_fclient (RtEnvBXLaws at RTBA's runtime
    facts); DSR_K (RtDsrKeepB.dsrA_keep); HCF (RtCfE2HomeBX.cf_e2_home_BX).
    Named hypotheses, exactly A's: MR_mat, ISR_K, HIC (W5E.RtStkA.HIC_A at the concrete table), INFLATEK, MEMCMPK,
    CMZ, NMW3, NTIE. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP ITree Nodes Ceiling RzCPS MState Mem Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs
  RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX RtM2KitB RtM2DefsB RtM2MemDefsB RtM2ZDefsB RtM2CoreB RtM2KitB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import GzCallJB RtM2DefsJKB RtM2ZDefsJKB RtM2IcWDefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2 RtLawsRtbaB RtLawsRtbaXB RtM2IcWJKB
  RtM0DRepB RtDsrKeepB RtCfE2HomeBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Module IW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2IcWJKB.
Module DRB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.
Module DSK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDsrKeepB.
Module CFH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCfE2HomeBX.

Section IcWBX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.
(** the client statics, abstract (as RtM2MemBX / RtLawsRtbaXB) *)
Variable rt_cstatic : Z -> Prop.

(** the instance: RtLawsRtbaXB's (= RtM2MemBX's envR .. glkR) *)
Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).

Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
(** JInstS.MRS_mat at the instance (RtM2MemBX's MR_mat) *)
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RMSA.rzc_specA cu u2win).
Local Notation dsrR := (DRB.dsrA RMS.gptr RMS.gaddr).
Local Notation dsownR := (DRB.dsownA RMS.gptr).
(** the inflate rep, abstract, with its keep law (RtM2MemBX's ISR_K) *)
Variable isr : zIS z -> mem -> Z -> Prop.
Variable isown : zIS z -> list (RMS.gptr * Z).
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown is)) m m' ->
  isr is m' S.
(** the stack table (W5E.RtStkA: HIC_A is this HIC at zstkA / cstkA / icstkA) *)
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 112 + zstk ZInflate <= icstk /\ 112 + cstk RCMemcmp <= icstk.
(** the callees in their K form at this instance *)
Variable cost_inflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> (Z * zIS z * Z * list Z) -> Z.
Variable cneed_inflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable need_inflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable cost_memcmp : list (RMS.gptr * Z) -> Z -> Z -> list Z -> list Z -> Z.
Variable need_icw : list (RMS.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> Z -> list Z -> Z.
(** the inflate state's potential and the walk's need *)
Variable ipot : zIS z -> Z.
Variable nmw : Z.
Hypothesis INFLATEK : rta_inflate_specJK step nexit silent MR RTBA z RMS.gaddr envR frameR clientR zstk isr isown glkR
  cost_inflate cneed_inflate need_inflate ffrR ffheldR ipot.
Hypothesis MEMCMPK : rta_memcmp_specJK step nexit silent MR RTBA RMS.gaddr envR frameR clientR cstk glkR cost_memcmp ffrR
  ffheldR.
(** the cost table's rows (RtM2IcWJKB's Section also states CNN, l.129, but its proof does not use it, so
    ic_wholeJK does not take it: the premise list is A's) *)
Hypothesis CMZ : forall O A B xs ys, cost_memcmp O A B xs ys <= 0.
Hypothesis NMW3 : forall Ob pl r R PE exp P p2 p2' rc is1 used outb off,
  cneed_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2' <= nmw
  /\ cost_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2'
       (rc, is1, used, outb)
     + cost_memcmp (((Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) ++ (m_obuf z r, RT_PIECE_MAX) :: [])
                      ++ isown is1) (RMS.gaddr (m_obuf z r)) (PE + off) outb
                   (firstn (length outb) (skipn (Z.to_nat off) exp))
     <= nmw
  /\ cost_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2'
       (rc, is1, used, outb) <= nmw.
Hypothesis NTIE : forall Ob pl fuel r R PL PE MV exp P p2 p2',
  need_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r))) (m_iin z r)
    p2 p2'
  <= need_icw Ob pl fuel r R PL PE MV exp.

(** L_fclient at B's AX: the AX client laws' keep and frame halves (RtIcWAXJK.L_fclient_AXw at B) *)
Lemma L_fclient_BXw : forall c s s' (m m' : mem) sp X a n,
  frameR c s s' m m' sp X -> clientR c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ clientR c s' sp a n.
Proof.
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (L.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (L.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

Theorem ic_whole_BXJK :
  ic_whole_spec_genJK step nexit silent MR RTBA RMSA.reffA z RMS.gaddr envR frameR clientR dsrR isr dsownR isown icstk
    glkR need_icw ffrR ffheldR ipot nmw (fun _ => True).
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K cstk zstk icstk HIC cost_inflate cneed_inflate need_inflate cost_memcmp need_icw ipot nmw INFLATEK MEMCMPK CMZ NMW3 NTIE.
  exact (@IW.ic_wholeJK step nexit silent MR RTBA St RMS.gptr rcX
           (LX.JMEVT_X step nexit silent MR MR_mat)
           RMSA.reffA z RMS.gaddr envR frameR clientR cstk zstk dsrR isr dsownR isown
           (LX.LAWS_X rt_cstatic) RL.MON_RTBA (DSK.dsrA_keep RMS.gptr RMS.gaddr) ISR_K
           RL.L_cmono_RTBA (@L.AXL_cstate St) RL.L_csub_RTBA L_fclient_BXw
           (L.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ RLA.ART_live_place_RTBA RL.ART_live_disj_RTBA RSA.ART_flag_place_RTBA
              RLA.ART_live_ff_apart_RTBA RL.ART_user_write_RTBA)
           (LX.LSE_X rt_cstatic) RL.LSF_RTBA (L.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _ RL.af_acc_live_RTBA)
           (LX.LSP_X rt_cstatic) (LX.LSA_X rt_cstatic) (LX.CLAWS_X rt_cstatic) icstk HIC
           glkR ffrR ffheldR ffcellsAX RL.LFF_RTBA (LX.LF8_X rt_cstatic) (LX.LF9_X rt_cstatic) (LX.JLAWS_X rt_cstatic)
           (LX.GLK_MONO_X rt_cstatic)
           cost_inflate cneed_inflate need_inflate cost_memcmp need_icw ipot nmw INFLATEK
           (@CFH.cf_e2_home_BX St RMS.gptr RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
              (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA)
           MEMCMPK CMZ NMW3 NTIE).
Qed.
End IcWBX.
