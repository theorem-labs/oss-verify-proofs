(*                    ONE PART of DUA/Zi/A_i2F.v          (the walks of inflateInit2_ on the dsl ASan image), cut
   out by                    with no proof line changed, so that the parts build in parallel and none sits
   near the box's per-text cap (the whole text: 462 s in the twin, the cap's 1200 s on the box in round m68).
   THIS PART: the kit: the grant's splits and the zeroed state's pieces and tail. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dkitF.   (* amsR, shz0_transport, win_nshzG, .. (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_iinitStmt A_irStmt A_ir2Stmt A_ir2F A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.

(** the shared epilogue from [a1115]: mv a0,a4 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac i2_ret FR ST sp := zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done.

(** zlib 1.4: the grant before the memset: strm's 8 bytes and the 7168 bytes the memset clears *)
Lemma i2_grant_split : forall (m : mem) S body, length body = 7176%nat ->
  rw_cells psegs m S [CB 7176 body] ->
  rw_cells psegs m S [CB 8 (firstn 8 body)] /\ rw_cells psegs m (S + 8) [CB 7168 (skipn 8 body)].
Proof.
  intros m S body L H.
  assert (H2 : rw_cells psegs m S ([CB 8 (firstn 8 body)] ++ [CB 7168 (skipn 8 body)])).
  { eapply InitMem.rw_cells_recast; [exact H| | |].
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, L.
      split; [reflexivity|]. split; [reflexivity| exact I].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
    - reflexivity. }
  apply Startup_kit.rw_cells_app in H2. exact H2.
Qed.

(** the grant after the memset as the pieces the set-up stores replace: the first 8 bytes (state->strm's), then zeros
    cut at 12, 16, 20, 24, 64, 68, 72, 168, 808, 1384, 4272, 7160 (every piece below 5000 bytes: a larger nat
    literal is opaque to lia, and the stepper would drop the cells at the first store) *)
Definition ai2_pieces0 (b8 : list byte) : list cell :=
  [CB 8 b8; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40; ai2_z 4; ai2_z 4; ai2_z 96; ai2_z 640; ai2_z 576;
   ai2_z 2888; ai2_z 2888; ai2_z 16].

Lemma i2_zpieces : forall (m : mem) S (b8 : list byte), length b8 = 8%nat ->
  rw_cells psegs m S [CB 8 b8] -> rw_cells psegs m (S + 8) [CB 7168 (repeat (Z_to_bv 8 0) 7168)] ->
  rw_cells psegs m S (ai2_pieces0 b8).
Proof.
  intros m S b8 L H0 H1.
  assert (J : rw_cells psegs m S ([CB 8 b8] ++ [CB 7168 (repeat (Z_to_bv 8 0) 7168)])).
  { apply Startup_kit.rw_cells_app. split; [exact H0| exact H1]. }
  eapply InitMem.rw_cells_recast; [exact J| | |].
  - unfold ai2_pieces0, ai2_z. cbn [cells_wf cell_wf].
    repeat (split; [first [exact L | apply repeat_length]|]). exact I.
  - unfold ai2_pieces0, ai2_z. cbn [cells_bytes cbytes app]. rewrite !app_nil_r. f_equal.
  - reflexivity.
Qed.

(**                   (round m50: this text ran into the box's 1200 s limit; 650 s in the twin): the state's cells as
    its 168-byte head and its tail (lens, work, codes, sane ..: 7008 bytes of zeros from S + 168). The set-up stores
    touch the head only, and a large cell in a hypothesis the stepper carries costs each store tens of seconds
    (      's note in A_ibiF), so ai2_acc and ai2_sS2 walk with the head, keep the tail aside at the entry memory, and
    glue the two at the end. *)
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

(**                   (the fast edition; measured in build q79): nshz_al with its side conditions as premises, in the
    form the walks hold them (0 < P and P mod 8 = 0 from the geometry; the two conditions on the length by
    computation). `rewrite (nshz_al P len) by (Z.div_mod_to_equations; lia)` cost 27 to 30 s per use over a walk's
    whole context, and ai2_sS2 used it sixteen times. *)
Lemma nshz_al8 : forall P len, 0 < P -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len P0 P8 L8 L0. apply nshz_al; [exact P8 | apply Z.lt_le_incl; exact P0 | exact L8 | exact L0].
Qed.
