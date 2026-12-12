(** * ZL2W.RtIcFBXJK —                    (                           s1): the B discharger of FileBX's ICKF, the B
      twin of RtIcFAXJK (               r5c, live         ).  NEW.
    [ic_file_BXJK]: RtM2ICGenDefsJKB.ic_gen_specJK at the file-mode compare (RtM2FileBX's ICKF, word for word) at the AX
    instance over RT := RTBA (W5E), env / frame / client / ffr / ffheld / ffcells := RtEnvBX's AX forms at (slot5_B, an
    ABSTRACT rt_cstatic, flag5_B, allowBA), glk := RtEnvBXLawsJK2.glk2, e := RtMSpecA.reffA,
    z := RtMSpecA.rzc_specA cu u2win, dsr / dsown := RtM0DRepB.dsrA / dsownA: RtM2IcFJKB.ic_fileJK applied there.
    Closed here: as RtIcWBXJK (no L_fclient: IcFJKB does not ask it); HCF (RtCfE2HomeBX.cf_e2_home_BX).
    Named hypotheses, as at A: MR_mat, ISR_K, HIC, INFLATEK, MEMCMPK, READK, CMZ, CRZ, NMWF, NTIE. *)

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
  RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX RtM2KitB RtM2DefsB RtM2MemDefsB RtM2ZDefsB RtM2CoreB RtM2KitB2
  RtM2FileDefs RtM2FileDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import GzCallJB RtM2DefsJKB RtM2ZDefsJKB RtM2FileDefsJKB
  RtM2ICGenDefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2 RtLawsRtbaB RtLawsRtbaXB RtM2IcFJKB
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
Module IF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2IcFJKB.
Module DRB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.
Module DSK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDsrKeepB.
Module CFH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCfE2HomeBX.

Section IcFBX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.
(** the client statics, abstract (as RtM2FileBX / RtLawsRtbaXB) *)
Variable rt_cstatic : Z -> Prop.

(** the instance: RtLawsRtbaXB's (= RtM2FileBX's envR .. glkR) *)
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
(** JInstS.MRS_mat at the instance *)
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RMSA.rzc_specA cu u2win).
Local Notation dsrR := (DRB.dsrA RMS.gptr RMS.gaddr).
Local Notation dsownR := (DRB.dsownA RMS.gptr).
(** the inflate rep, abstract, with its keep law *)
Variable isr : zIS z -> mem -> Z -> Prop.
Variable isown : zIS z -> list (RMS.gptr * Z).
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown is)) m m' ->
  isr is m' S.
(** the stack table (W5E.RtStkA) *)
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable fstk : rt_fcallee -> Z.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 0 <= fstk RFRead
  /\ 112 + zstk ZInflate <= icstk /\ 112 + cstk RCMemcmp <= icstk /\ 112 + fstk RFRead <= icstk.
(** the callees in their K form at this instance *)
Variable cost_inflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> (Z * zIS z * Z * list Z) -> Z.
Variable cneed_inflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable need_inflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zIS z -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable cost_memcmp : list (RMS.gptr * Z) -> Z -> Z -> list Z -> list Z -> Z.
Variable cost_read : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> Z -> Z -> Z.
Variable need_icf : list (RMS.gptr * Z) -> rt_plan -> nat -> mrun z -> Z -> Z -> Z -> Z.
(** the inflate state's potential and the walk's need *)
Variable ipot : zIS z -> Z.
Variable nmw : Z.
Hypothesis INFLATEK : rta_inflate_specJK step nexit silent MR RTBA z RMS.gaddr envR frameR clientR zstk isr isown glkR
  cost_inflate cneed_inflate need_inflate ffrR ffheldR ipot.
Hypothesis MEMCMPK : rta_memcmp_specJK step nexit silent MR RTBA RMS.gaddr envR frameR clientR cstk glkR cost_memcmp ffrR
  ffheldR.
Hypothesis READK : rta_read_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR fstk glkR cost_read.
(** the cost table's rows *)
Hypothesis CMZ : forall O A B xs ys, cost_memcmp O A B xs ys <= 0.
Hypothesis CRZ : forall O1 O2 b k fd want, cost_read O1 O2 b k fd want <= 0.
Hypothesis NMWF : forall (eb : RMS.gptr) Ok pl r R P p2 p2' rc is1 used outb,
  cneed_inflate (([(eb, RT_PIECE_MAX)] ++ Ok) ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r)
    RT_PIECE_MAX (m_is z r) (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r)))
    (st_flush (istep pl (m_ik z r))) (m_iin z r) p2 p2' <= nmw
  /\ cost_inflate (([(eb, RT_PIECE_MAX)] ++ Ok) ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r)
    RT_PIECE_MAX (m_is z r) (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r)))
    (st_flush (istep pl (m_ik z r))) (m_iin z r) p2 p2'
       (rc, is1, used, outb) <= nmw.
Hypothesis NTIE : forall (eb : RMS.gptr) Ok pl fuel r R PL MV P p2 p2',
  need_inflate (([(eb, RT_PIECE_MAX)] ++ Ok) ++ dsownR (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) [] (m_obuf z r)
    RT_PIECE_MAX (m_is z r) (R + 120) P (RMS.gaddr (m_obuf z r)) (st_out (istep pl (m_ik z r)))
    (st_flush (istep pl (m_ik z r))) (m_iin z r) p2 p2'
  <= need_icf Ok pl fuel r R PL MV.

Theorem ic_file_BXJK : forall (fd : Z) (eb : RMS.gptr),
  ic_gen_specJK step nexit silent MR RTBA RMSA.reffA z RMS.gaddr envR frameR clientR dsrR isr dsownR isown icstk glkR
    need_icf ffrR ffheldR ipot nmw
    (fun r s m R => es_relA RMS.gaddr (m_es z r) 0 m R /\ fcmpA z RMS.gaddr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win isr isown ISR_K cstk zstk fstk icstk HIC cost_inflate cneed_inflate need_inflate cost_memcmp cost_read need_icf ipot nmw INFLATEK MEMCMPK READK CMZ CRZ NMWF NTIE.
  exact (@IF.ic_fileJK step nexit silent MR RTBA St RMS.gptr rcX
           (LX.JMEVT_X step nexit silent MR MR_mat)
           RMSA.reffA z RMS.gaddr envR frameR clientR cstk zstk fstk dsrR isr dsownR isown
           (LX.LAWS_X rt_cstatic) RL.MON_RTBA (DSK.dsrA_keep RMS.gptr RMS.gaddr) ISR_K
           RL.L_cmono_RTBA (@L.AXL_cstate St) RL.L_csub_RTBA
           (L.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ RLA.ART_live_place_RTBA RL.ART_live_disj_RTBA RSA.ART_flag_place_RTBA
              RLA.ART_live_ff_apart_RTBA RL.ART_user_write_RTBA)
           (LX.LSE_X rt_cstatic) RL.LSF_RTBA (L.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _ RL.af_acc_live_RTBA)
           (LX.LSP_X rt_cstatic) (LX.LSA_X rt_cstatic) (LX.CLAWS_X rt_cstatic) icstk HIC
           glkR ffrR ffheldR ffcellsAX RL.LFF_RTBA (LX.LF8_X rt_cstatic) (LX.LF9_X rt_cstatic) (LX.JLAWS_X rt_cstatic)
           (LX.GLK_MONO_X rt_cstatic)
           cost_inflate cneed_inflate need_inflate cost_memcmp cost_read need_icf ipot nmw INFLATEK
           (@CFH.cf_e2_home_BX St RMS.gptr RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
              (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA)
           MEMCMPK READK CMZ CRZ NMWF NTIE).
Qed.
End IcFBX.
