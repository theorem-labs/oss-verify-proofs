(*                     the UBSan 1.4 port of the deflate_state layout (DEV draft;                FINDING):           's
   d7 stage copy (below) merged with plain's W5R/P/Z_dinit_piecesG 1.3.1 -> 1.4 delta, the 1.4 state size 5968
   (                    ,                       ). *)
(** * W5V.U.Z_dinit_piecesG - the U twin (UBSan round-trip image RtImageU) of plain live                         (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5V.U.Z_dinit_piecesG - Z_dinit_pieces' block lemmas at any block size (mmap-port,           ; geometry pin,
                       (b); beside Z_dinit_pieces, whose BK / buf_in / buf_disj fix the four buffers at 65536 bytes)

    [BKn o A n] is Z_dinit_pieces' [BK o A] over [n] bytes; [BKn_refl] / [BKn_hpres] / [BKn_munch] / [buf_inn] /
    [buf_disjn] are its lemmas with the size a parameter.  At n = 65536 each is the old one's statement.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Driver Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_lib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_stdio_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Driver_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_pieces.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dend.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dreset.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dendk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat ZPat FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Section DINIT_PIECESG.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Definition BKn (o : option bptr) (A n : Z) (mk mc : mem) : Prop := forall p, o = Some p -> agree_on A (A + n) mk mc.

  Lemma BKn_old : forall o A mk mc, BKn o A 65536 mk mc <-> BK o A mk mc.
  Proof. intros o A mk mc. split; intros H; exact H. Qed.

  Lemma BKn_refl : forall o A n mk, BKn o A n mk mk.
  Proof. intros o A n mk p _. apply agree_on_refl. Qed.

  Lemma BKn_hpres : forall o A n mk mc mc' LBc SP, BKn o A n mk mc -> rheap_pres LBc SP mc mc' ->
    (forall p, o = Some p -> In (p, A, n) LBc /\ 0 <= A /\ A + n <= 2^64) -> BKn o A n mk mc'.
  Proof.
    intros o A n mk mc mc' LBc SP H HPR HIN p E. destruct (HIN p E) as (IN & R0 & R1).
    eapply agree_on_trans; [exact (H p E)|]. eapply (agree_on_hpres _ _ _ _ _ _ HPR); [exact R0| exact R1|].
    intros a Ha. right; right. exists (p, A, n). split; [exact IN| cbn [blk_addr blk_size fst snd]; lia].
  Qed.

  Lemma BKn_munch : forall o A n mk mc mc' W, BKn o A n mk mc -> munch W mc mc' -> wmono usegs mc mc' ->
    (forall p, o = Some p -> disjoint_from W A n /\ 0 <= A /\ A + n <= 2^64) -> BKn o A n mk mc'.
  Proof.
    intros o A n mk mc mc' W H MU WM HD p E. destruct (HD p E) as (D & R0 & R1).
    eapply agree_on_trans; [exact (H p E)|]. apply (agree_on_of_munch W); [exact MU| exact WM| exact R0| exact R1| exact D].
  Qed.

  Lemma buf_inn : forall st OWb LB m p A n As ps, RHEAP st (OWb ++ (ps, As, 5968) :: LB) m -> In (p, A, n) OWb ->
    In (p, A, n) (OWb ++ (ps, As, 5968) :: LB) /\ 0 <= A /\ A + n <= 2^64.
  Proof.
    intros st OWb LB m p A n As ps HP IN. assert (IN' : In (p, A, n) (OWb ++ (ps, As, 5968) :: LB)) by (apply in_or_app; left; exact IN).
    pose proof (HBR _ _ _ _ HP IN') as (R1 & _ & _ & R2 & _). cbn [blk_addr blk_size fst snd] in R1, R2. split; [exact IN'| lia].
  Qed.

  Lemma buf_disjn : forall st OWb LB m p A n S As ps lo, RHEAP st (OWb ++ (ps, As, 5968) :: LB) m -> In (p, A, n) OWb ->
    lo <= S -> alloc_ceiling <= lo ->
    disjoint_from (WI S As) A n /\ 0 <= A /\ A + n <= 2^64.
  Proof.
    intros st OWb LB m p A n S As ps lo HP IN LS CEIL. destruct (buf_inn _ _ _ _ _ _ _ _ _ HP IN) as (IN' & R0 & R1).
    pose proof (HBR _ _ _ _ HP IN') as (_ & _ & _ & R2 & _). cbn [blk_addr blk_size fst snd] in R2.
    pose proof (heap_sep st OWb ((ps, As, 5968) :: LB) m (p, A, n) (ps, As, 5968) HND HBD HP IN (or_introl eq_refl)) as SEP.
    cbn [blk_addr blk_size fst snd] in SEP. split; [| lia]. unfold WI. cbn [disjoint_from]. lia.
  Qed.
End DINIT_PIECESG.
End WithCeiling0.
