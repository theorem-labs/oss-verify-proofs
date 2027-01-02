(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling
  Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaSlotsA AsanUbsan.W5E.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2ZDefsB AsanUbsan.ZL2W.RtM2CoreB
  AsanUbsan.ZL2W.RtM2KitB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtM2DefsJKB AsanUbsan.ZL2W.RtM2ZDefsJKB AsanUbsan.ZL2W.RtM2IcWDefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLaws
  AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtLawsRtbaB AsanUbsan.ZL2W.RtLawsRtbaXB AsanUbsan.ZL2W.RtM2IcWJKB
  AsanUbsan.ZL2W.RtM0DRepB AsanUbsan.ZL2W.RtDsrKeepB AsanUbsan.ZL2W.RtCfE2HomeBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (*
  slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

Section IcWBX.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.
(** the client statics, abstract (as RtM2MemBX / RtLawsRtbaXB) *)
Variable rt_cstatic : Z -> Prop.

(** the instance: RtLawsRtbaXB's (= RtM2MemBX's envR .. glkR) *)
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

Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
(** JInstS.MRS_mat at the instance (RtM2MemBX's MR_mat) *)
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RtMSpecA.rzc_specA cu u2win).
Local Notation dsrR := (RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr).
Local Notation dsownR := (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr).
(** the inflate rep, abstract, with its keep law (RtM2MemBX's ISR_K) *)
Variable isr : zIS z -> mem -> Z -> Prop.
Variable isown : zIS z -> list (Core.ZL2.RtMSpec.gptr * Z).
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (isown
  is)) m m' ->
  isr is m' S.
(** the stack table (W5E.RtStkA: HIC_A is this HIC at zstkA / cstkA / icstkA) *)
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 112 + zstk ZInflate <= icstk /\ 112 + cstk RCMemcmp <= icstk.
(** the callees in their K form at this instance *)
Variable cost_inflate : list (Core.ZL2.RtMSpec.gptr * Z) -> list (Core.ZL2.RtMSpec.gptr * Z) -> Core.ZL2.RtMSpec.gptr ->
  Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> (Z * zIS z * Z * list Z) -> Z.
Variable cneed_inflate : list (Core.ZL2.RtMSpec.gptr * Z) -> list (Core.ZL2.RtMSpec.gptr * Z) -> Core.ZL2.RtMSpec.gptr
  -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable need_inflate : list (Core.ZL2.RtMSpec.gptr * Z) -> list (Core.ZL2.RtMSpec.gptr * Z) -> Core.ZL2.RtMSpec.gptr ->
  Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable cost_memcmp : list (Core.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> list Z -> list Z -> Z.
Variable need_icw : list (Core.ZL2.RtMSpec.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> Z -> list Z -> Z.
(** the inflate state's potential and the walk's need *)
Variable ipot : zIS z -> Z.
Variable nmw : Z.
Hypothesis INFLATEK : rta_inflate_specJK step nexit silent MR RTBA z Core.ZL2.RtMSpec.gaddr envR frameR clientR zstk isr
  isown glkR
  cost_inflate cneed_inflate need_inflate ffrR ffheldR ipot.
Hypothesis MEMCMPK : rta_memcmp_specJK step nexit silent MR RTBA Core.ZL2.RtMSpec.gaddr envR frameR clientR cstk glkR
  cost_memcmp ffrR
  ffheldR.
(** the cost table's rows (RtM2IcWJKB's Section also states CNN, l.129, but its proof does not use it, so
    ic_wholeJK does not take it: the premise list is A's) *)
Hypothesis CMZ : forall O A B xs ys, cost_memcmp O A B xs ys <= 0.
Hypothesis NMW3 : forall Ob pl r R PE exp P p2 p2' rc is1 used outb off,
  cneed_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (Core.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r)))
      (m_iin z r)
    p2 p2' <= nmw
  /\ cost_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (Core.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r)))
      (m_iin z r)
    p2 p2'
       (rc, is1, used, outb)
     + cost_memcmp (((Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) ++ (m_obuf z r, RT_PIECE_MAX) :: [])
                      ++ isown is1) (Core.ZL2.RtMSpec.gaddr (m_obuf z r)) (PE + off) outb
                   (firstn (length outb) (skipn (Z.to_nat off) exp))
     <= nmw
  /\ cost_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (Core.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r)))
      (m_iin z r)
    p2 p2'
       (rc, is1, used, outb) <= nmw.
Hypothesis NTIE : forall Ob pl fuel r R PL PE MV exp P p2 p2',
  need_inflate (Ob ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r) RT_PIECE_MAX (m_is z r)
    (R + 120) P (Core.ZL2.RtMSpec.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r))) (st_flush (istep pl (m_ik z r)))
      (m_iin z r)
    p2 p2'
  <= need_icw Ob pl fuel r R PL PE MV exp.

(** L_fclient at B's AX: the AX client laws' keep and frame halves (RtIcWAXJK.L_fclient_AXw at B) *)
Lemma L_fclient_BXw : forall c s s' (m m' : mem) sp X a n,
  frameR c s s' m m' sp X -> clientR c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ clientR c s' sp a n.
Proof.
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (RtEnvBXLaws.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (RtEnvBXLaws.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

Theorem ic_whole_BXJK :
  ic_whole_spec_genJK step nexit silent MR RTBA RtMSpecA.reffA z Core.ZL2.RtMSpec.gaddr envR frameR clientR dsrR isr
    dsownR isown icstk
    glkR need_icw ffrR ffheldR ipot nmw (fun _ => True).
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K cstk zstk icstk HIC cost_inflate cneed_inflate need_inflate cost_memcmp need_icw ipot nmw INFLATEK MEMCMPK CMZ NMW3 NTIE.
  exact (@RtM2IcWJKB.ic_wholeJK step nexit silent MR RTBA St Core.ZL2.RtMSpec.gptr rcX
           (RtLawsRtbaXB.JMEVT_X step nexit silent MR MR_mat)
           RtMSpecA.reffA z Core.ZL2.RtMSpec.gaddr envR frameR clientR cstk zstk dsrR isr dsownR isown
           (RtLawsRtbaXB.LAWS_X rt_cstatic) RtLawsRtbaB.MON_RTBA (RtDsrKeepB.dsrA_keep Core.ZL2.RtMSpec.gptr
             Core.ZL2.RtMSpec.gaddr) ISR_K
           RtLawsRtbaB.L_cmono_RTBA (@RtEnvBXLaws.AXL_cstate St) RtLawsRtbaB.L_csub_RTBA L_fclient_BXw
           (RtEnvBXLaws.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ W5E.RtbaLawsA.ART_live_place_RTBA RtLawsRtbaB.ART_live_disj_RTBA
             W5E.RtbaSlotsA.ART_flag_place_RTBA
              W5E.RtbaLawsA.ART_live_ff_apart_RTBA RtLawsRtbaB.ART_user_write_RTBA)
           (RtLawsRtbaXB.LSE_X rt_cstatic) RtLawsRtbaB.LSF_RTBA (RtEnvBXLaws.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _
             RtLawsRtbaB.af_acc_live_RTBA)
           (RtLawsRtbaXB.LSP_X rt_cstatic) (RtLawsRtbaXB.LSA_X rt_cstatic) (RtLawsRtbaXB.CLAWS_X rt_cstatic) icstk HIC
           glkR ffrR ffheldR ffcellsAX RtLawsRtbaB.LFF_RTBA (RtLawsRtbaXB.LF8_X rt_cstatic) (RtLawsRtbaXB.LF9_X
             rt_cstatic) (RtLawsRtbaXB.JLAWS_X rt_cstatic)
           (RtLawsRtbaXB.GLK_MONO_X rt_cstatic)
           cost_inflate cneed_inflate need_inflate cost_memcmp need_icw ipot nmw INFLATEK
           (@RtCfE2HomeBX.cf_e2_home_BX St Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live
             RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
              (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA)
           MEMCMPK CMZ NMW3 NTIE).
Qed.
End IcWBX.
