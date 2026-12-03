(*                      (                     writer;                      (                   /        /       ; AU_A08 Section hypothesis ZdStmt2A.deflateSetHeader_stmtA)): D17b/DUAU/Tr2/Zd/ZdLiftKit2A.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                               md5                                   paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: REVIEW-VOCAB ArmStmtA (l.30): the text uses only ArmStmtA.ab3_addr / ab3_size, unfolded in one proof (`unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.`); Print of both by name, DUA vs DUAU ArmStmtA, is word for word the same (                    , round sh1); no frame-vocabulary LEMMA is used. Literal scans (                   , self-tested): no complement of an old image address, no LAYOUT literal (old symbol distance / segment size that moves on AU). This text walks no zlib code and names no deflateSetHeader address (deflateSetHeader is NOT byte-equal ASan vs AU: AddrA fz 396, AddrAU fz 428). *)
(*                      (claim                     ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/Zd/ZdLiftKit2A.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(*        (          ; NEW): ZdLiftKit2A, a further lift kit of the ASan deflate API: the general lemmas the deflateSetDictionary lift texts
   (here: ZdSetDictBrA) hold beside their own steps, copied word for word into a text that does not need
   deflateSetDictionary's fill_window walk. The other functions' lifts cite these (a munch as agreement, cells and
   fields across a munch, the representation kept or updated across a write set, the shadow windows' footprint,
   zd_retA_mono, def_blksA_deq, ..) and no longer wait behind that walk's closure. The setdict texts keep their
   copies. Each block names its source.                     wrote it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill FillWinMem SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a CalleeF6a DKBase6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA A_ckitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (*         the Ltac environment (load-time `Ltac X ::=` settings) *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation SL := AddrAU.d_static_l_desc.
#[local] Abbreviation SD := AddrAU.d_static_d_desc.
#[local] Abbreviation SB := AddrAU.d_static_bl_desc.

(* ---- from ZdSetDictBrA ---- (its shw_subA / rwin_of_winA are in ZdLiftKit4A: they need D6A/DeflKitA6a, which
   sets lia's div / mod flag for every text that loads it) *)

Definition ROMA (m : mem) : Prop := Mem.mem_inv Segs6a.s6a_segs m.

Lemma rom_localA : DKBase6a.rom_local6a ROMA.
Proof.
  split; [| intros m H; exact H].
  intros m m' MI E a b H. unfold ROMA, Mem.mem_inv in *.
  destruct (Z_lt_le_dec (bv_unsigned a) DKBase6a.IMG6A_LO) as [Lo|Lo];
    [| destruct (Z_lt_le_dec (bv_unsigned a) DKBase6a.IMG6A_HI) as [Hi|Hi]].
  - unfold Mem.ro_addr. change Segs6a.s6a_segs with psegs.
    rewrite ref_find_segment_none by (unfold DKBase6a.IMG6A_LO in Lo; lia). reflexivity.
  - rewrite (E a ltac:(lia)) in H. exact (MI a b H).
  - unfold Mem.ro_addr. change Segs6a.s6a_segs with psegs.
    rewrite ref_find_segment_none by (unfold DKBase6a.IMG6A_HI in Hi; lia). reflexivity.
Qed.

Lemma slice_subA : forall RNG (m : mem) A k A' k', ZdStmtA.slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
  ZdStmtA.slice_okA RNG m A' k'.
Proof. intros RNG m A k A' k' H H1 H2 P n HP Hn Hn0. apply H; lia. Qed.

Lemma slice_atA : forall RNG (m : mem) P n, ZdStmtA.slice_okA RNG m P n -> 0 < n ->
  shz psegs m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.
Proof. intros RNG m P n H Hn. apply H; lia. Qed.

Lemma grant_sliceA : forall RNG (m : mem) hdr L ids b ptr n, 0 <= hdr -> ZRepA.grant_atA hdr L b ptr n -> In b ids ->
  (forall b blk, In b ids -> L b = Some blk -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  ZdStmtA.slice_okA RNG m ptr n.
Proof.
  intros RNG m hdr L ids b ptr n Hh (blk & Eb & Ep & En) Hb H.
  apply (slice_subA RNG m (snd (fst blk)) (snd blk)); [exact (H b blk Hb Eb) | lia | lia].
Qed.

Lemma grant_stkA : forall hdr L pv ds lo sp b ptr n, 0 <= hdr ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA hdr L b ptr n -> ptr >= sp \/ ptr + n <= lo.
Proof.
  intros hdr L pv ds lo sp b ptr n Hh SAP Hb G.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ b ptr n Hh Hb G) as (lo' & hi' & HI & L1 & L2 & _).
  unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [_ SAP].
  rewrite Forall_forall in SAP. specialize (SAP _ HI). cbn [fst snd] in SAP. lia.
Qed.

Lemma grant_fpA : forall hdr L ids b ptr n a, 0 <= hdr -> In b ids -> ZRepA.grant_atA hdr L b ptr n ->
  ptr <= a < ptr + n -> LibRepA.fp_blksA L ids a.
Proof.
  intros hdr L ids b ptr n a Hh Hb (blk & Eb & Ep & En) Ha. exists b, blk. split; [exact Hb|]. split; [exact Eb|].
  unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
Qed.
