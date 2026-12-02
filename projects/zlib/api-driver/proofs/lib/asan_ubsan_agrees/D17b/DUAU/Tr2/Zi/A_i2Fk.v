(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2Fk.v (mmap-port (               ),           ; ZI-12, unit-d's twelve): the both
   RE-WALK of DUA/Zi/A_i2Fk.v, the kit of the walks of inflateInit2_ (Both/DUA/Zi/A_i2Stmt, laid         ) on the
   both image (       , B l.112663-      ). The both inflateInit2_ clears the WHOLE state with __asan_memset(S, 0,
   7176) (`jal` at + 0x14c, B l.112747) and then makes only two stores into it (state->strm at S, mode at S + 8)
   before it calls inflateReset2: so the kit holds the zeroed grant cut into the pieces of ai2_zstate (no store of
   the windowBits reading here: that is inflateReset2's), and nshz_al with its side conditions as premises. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the zeroed state as the pieces the two set-up stores replace: state->strm's 8 bytes, mode's 4, then ai2_zstate's
    zero pieces (every piece below 5000 bytes: a larger nat literal is opaque to lia, and the stepper needs each
    piece's size) *)
Definition ai2_zpiecesB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 40; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 4; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 96; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 640; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 576;
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 2888; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 2888; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_z 16].

Lemma i2_zpiecesB : forall (m : mem) S,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 7176 (repeat (Z_to_bv 8 0) 7176)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S ai2_zpiecesB.
Proof.
  intros m S H.
  eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold ai2_zpiecesB, ai2_z. cbn [cells_wf cell_wf].
    repeat (split; [apply repeat_length|]). exact I.
  - unfold ai2_zpiecesB, ai2_z. cbn [cells_bytes cbytes app]. rewrite ?app_nil_r. reflexivity.
  - reflexivity.
Qed.

(** nshz_al with its side conditions as premises, in the form the walks hold them (0 < P and P mod 8 = 0 from the
    geometry; the two conditions on the length by computation) *)
Lemma nshz_al8 : forall P len, 0 < P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len P0 P8 L8 L0. apply nshz_al; [exact P8 | apply Z.lt_le_incl; exact P0 | exact L8 | exact L0].
Qed.

(** the state's cells as its 168-byte head and its 7008-byte zero tail (lens, work, codes, sane ..). The two set-up
    stores touch the head only, and a large cell in a hypothesis the stepper carries costs each store tens of seconds
    (the ASan kit's note), so the walk carries the head, keeps the tail aside at the entry memory, and glues the two
    at the end (the ASan kit's lemmas, kept) *)
Definition ai2_tail : list cell := [ai2_z 640; ai2_z 576; ai2_z 2888; ai2_z 2888; ai2_z 16].

Lemma i2_tail_size : Z.of_nat (cells_size ai2_tail) = 7008.
Proof. reflexivity. Qed.

Lemma i2_tail_cut : forall (m : mem) S hd, rw_cells psegs m S (hd ++ ai2_tail) -> cells_size hd = 168%nat ->
  rw_cells psegs m S hd /\ rw_cells psegs m (S + 168) ai2_tail.
Proof.
  intros m S hd H E. apply Startup_kit.rw_cells_app in H. rewrite E in H. exact H.
Qed.

Lemma i2_tail_glue : forall (m : mem) S hd, rw_cells psegs m S hd -> rw_cells psegs m (S + 168) ai2_tail ->
  cells_size hd = 168%nat -> rw_cells psegs m S (hd ++ ai2_tail).
Proof.
  intros m S hd H1 H2 E. apply Startup_kit.rw_cells_app. rewrite E. split; [exact H1| exact H2].
Qed.

(** the tail at a later memory, across a store W that misses it *)
Lemma i2_tail_keep : forall (W : list ivl) (m m' : mem) S, rw_cells psegs m (S + 168) ai2_tail ->
  munch W m m' -> wmono psegs m m' -> disjoint_from W (S + 168) 7008 -> rw_cells psegs m' (S + 168) ai2_tail.
Proof.
  intros W m m' S H MU WM DJ. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  rewrite i2_tail_size. exact DJ.
Qed.
