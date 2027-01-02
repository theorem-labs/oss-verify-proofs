(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (                ; seat S5 of             , lent to             's Both/ layer),             the
   serializer's KEPT KIT on the both image, a NEW text (no ASan template: on the ASan image dsl_ser_u32 takes no
   fake frame). On the both image every call of dsl_ser_u32 takes a class-0 fake frame, so a call's window holds the
   whole fake region and its shadow. Here: (1) what a call leaves alone: an address outside its window, or kept by
   the callee's fk_keep (`ser_keptA`), the one fact a whole function's run keeps from its entry memory
   (`ser_keepA`), and the read facts they carry; (2) a free slot of a class under a frame of another class; (3)
   the objects a serializer reads, in the image or inside ONE live heap block (`ser_inblkA`): their bytes are kept,
   their shadow comes from the image's place or from AI_block at the new heap (       's form of       ).
   Written by hand; the Require block is made by                                 from my raw twin of A_serEntA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ===================================================================== *)
(** ** 1. what a serializer call leaves alone                             *)
(* ===================================================================== *)
(** On the both image dsl_ser_u32 takes a fake frame, so its window holds the whole fake region and that region's
    shadow. A caller's cell inside a LIVE block (its own fake frame) is inside that window and is kept by the
    callee's FrameA.fk_keep instead. [ser_keptA LB W x]: x is outside W, or kept by fk_keep (inside a live block of
    LB, or the shadow of an address inside a live fake frame of LB) *)
Definition ser_keptA (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z)) (x : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB x
      \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a' /\ x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a').

Lemma ser_kept_out : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z)) (x : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x -> ser_keptA LB W x.
Proof. intros LB W x O. left. exact O. Qed.

Lemma ser_kept_sub : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W W' : list (Z * Z)) (x : Z),
  (forall y, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W' y) -> ser_keptA LB W x -> ser_keptA LB W' x.
Proof. intros LB W W' x SUB [O|KB]; [left; apply SUB; exact O| right; exact KB]. Qed.

(** a byte of a live block *)
Lemma ser_kept_blk : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (x : Z),
  In b LB ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= x
    < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
  ser_keptA LB W x.
Proof. intros LB W b x Hb Hx. right. left. exists b. split; [exact Hb| exact Hx]. Qed.

(** a shadow byte of a range [p, p + len) inside a live fake frame *)
Lemma ser_kept_fsh : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (cls FA fn p len : Z) (i : nat),
  In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) FA fn) LB ->
  0 <= p -> FA <= p -> 0 < len -> p + len <= FA + fn ->
  (i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz p len)%nat ->
  ser_keptA LB W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of p + Z.of_nat i).
Proof.
  intros LB W cls FA fn p len i Hb P0 PA LEN PE Hi.
  unfold nshz in Hi. rewrite !Z.shiftr_div_pow2 in Hi by lia. change (2 ^ 3) with 8 in Hi.
  right. right. destruct (Nat.eq_dec i 0) as [I0|IN].
  - subst i. exists p. split; [exists cls, FA, fn; split; [exact Hb| lia]|]. cbn [Z.of_nat]. lia.
  - exists (8 * (p / 8 + Z.of_nat i)). split.
    + exists cls, FA, fn. split; [exact Hb|]. Z.div_mod_to_equations. lia.
    + rewrite !A_minvA.shadow_of_div. Z.div_mod_to_equations. lia.
Qed.

(** a byte of a live fake frame's shadow, by its address *)
Lemma ser_kept_fshr : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (cls FA fn k x : Z),
  In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) FA fn) LB ->
  FA mod 8 = 0 -> fn = 8 * k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of FA <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of FA + k ->
  ser_keptA LB W x.
Proof.
  intros LB W cls FA fn k x Hb F8 FN Hx. right. right.
  exists (8 * (x - SHB)). split.
  - exists cls, FA, fn. split; [exact Hb|]. rewrite A_minvA.shadow_of_div in Hx. Z.div_mod_to_equations. lia.
  - rewrite A_minvA.shadow_of_div. Z.div_mod_to_equations. lia.
Qed.

(** a kept byte is the same after the call *)
Lemma ser_kept_eq : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m m' : word -> option byte) (x : Z),
  0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
  ser_keptA LB W x ->
  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x).
Proof.
  intros LB W m m' x Hx HM FK [O|KB].
  - apply HM. rewrite wa_unsigned by exact Hx. exact O.
  - exact (FK x Hx KB).
Qed.

(** read facts survive a call when every byte they cover is kept (ShadowKitA.bytes_at_munch's twin) *)
Lemma ser_kept_bytes : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m m' : word -> option byte) (A : Z) (bs : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
  (forall i, (i < length bs)%nat -> ser_keptA LB W (A + Z.of_nat i)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A bs.
Proof.
  intros LB W m m' A bs (H0 & H1 & H) HM FK HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  rewrite (ser_kept_eq LB W m m' (A + Z.of_nat i) ltac:(lia) HM FK (HO i Hi)). reflexivity.
Qed.

(** cells survive a call when every byte they cover is kept (ShadowKitA.rw_cells_munch's twin) *)
Lemma ser_kept_cells : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m m' : word -> option byte) (A : Z) (cs : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> ser_keptA LB W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros LB W m m' A cs ((WF & BA) & WR) HM FK HO. split; [split; [exact WF|]|].
  - eapply ser_kept_bytes; [exact BA| exact HM| exact FK|]. intros i Hi.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in Hi. apply HO.
    pose proof (proj1 (proj2 BA)) as BL.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in BL. lia.
  - destruct WR as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *.
    rewrite (ser_kept_eq LB W m m' (A + i) ltac:(lia) HM FK (HO (A + i) ltac:(lia))). exact W2.
Qed.

(** every kept byte of the memory m is as at m0: ONE fact for a whole function's run (from its entry memory m0).
    It gives the run's munch over W, its fk_keep for LB, and every read fact that covers kept bytes only *)
Definition ser_keepA (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m0 m : word -> option byte) : Prop :=
  forall x, 0 <= x < 2^64 -> ser_keptA LB W x -> m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x).

Lemma ser_keep_refl : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m : word -> option byte), ser_keepA LB W m m.
Proof. intros LB W m x _ _. reflexivity. Qed.

Lemma ser_keep_munchA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m0 m : word -> option byte), ser_keepA LB W m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m0 m.
Proof.
  intros LB W m0 m KP x O. pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
  specialize (KP (bv_unsigned x) XR (or_introl O)). unfold wa in KP. rewrite (Z_to_bv_bv_unsigned x) in KP. exact KP.
Qed.

Lemma ser_keep_fkA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m0 m : word -> option byte), ser_keepA LB W m0 m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m0 m.
Proof. intros LB W m0 m KP a Ha HB. exact (KP a Ha (or_intror HB)). Qed.

(** a run of the function's own steps: their writes miss every kept byte *)
Lemma ser_keep_stepA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W Wc : list (Z * Z))
    (m0 m m' : word -> option byte),
  ser_keepA LB W m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch Wc m m' ->
  (forall x, 0 <= x < 2^64 -> ser_keptA LB W x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside Wc x) ->
  ser_keepA LB W m0 m'.
Proof.
  intros LB W Wc m0 m m' KP MU O x Hx KX. rewrite <- (KP x Hx KX).
  apply MU. rewrite wa_unsigned by exact Hx. exact (O x Hx KX).
Qed.

(** a call: its window Wc is inside W, and it keeps the blocks of a list LB1 that holds LB's *)
Lemma ser_keep_callA : forall (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W Wc : list (Z * Z))
    (m0 m m' : word -> option byte),
  ser_keepA LB W m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch Wc m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB1 m m' ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside Wc x) -> (forall b, In b LB -> In b LB1) ->
  ser_keepA LB W m0 m'.
Proof.
  intros LB LB1 W Wc m0 m m' KP MU FK SUB INC x Hx KX. rewrite <- (KP x Hx KX).
  destruct KX as [O|[(b & Hb & Hin)|(a' & (cls & FA & fn & Hb & Hin) & E)]].
  - apply MU. rewrite wa_unsigned by exact Hx. exact (SUB x O).
  - apply (FK x Hx). left. exists b. split; [exact (INC b Hb)| exact Hin].
  - apply (FK x Hx). right. exists a'. split; [| exact E]. exists cls, FA, fn. split; [exact (INC _ Hb)| exact Hin].
Qed.

(** read facts and cells over kept bytes, from the memory m0 *)
Lemma ser_keep_bytesA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m0 m : word -> option byte) (A : Z) (bs : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 A bs -> ser_keepA LB W m0 m ->
  (forall i, (i < length bs)%nat -> ser_keptA LB W (A + Z.of_nat i)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A bs.
Proof.
  intros LB W m0 m A bs (H0 & H1 & H) KP HO. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  rewrite (KP (A + Z.of_nat i) ltac:(lia) (HO i Hi)). reflexivity.
Qed.

Lemma ser_keep_cellsA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (W : list (Z * Z))
    (m0 m : word -> option byte) (A : Z) (cs : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 A cs -> ser_keepA LB W m0 m ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> ser_keptA LB W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs.
Proof.
  intros LB W m0 m A cs ((WF & BA) & WR) KP HO. split; [split; [exact WF|]|].
  - eapply ser_keep_bytesA; [exact BA| exact KP|]. intros i Hi.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in Hi. apply HO.
    pose proof (proj1 (proj2 BA)) as BL.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs WF) in BL. lia.
  - destruct WR as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *.
    rewrite (KP (A + i) ltac:(lia) (HO (A + i) ltac:(lia))). exact W2.
Qed.

(* ===================================================================== *)
(** ** 2. a free slot of a class stays free when a frame of ANOTHER class  *)
(**       joins the list                                                   *)
(* ===================================================================== *)
Lemma sm_free_consA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
    (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (c c' FA fn : Z),
  c <> c' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c') FA fn :: LB) c.
Proof.
  intros L LB c c' FA fn NE (pos & Hp & NI). exists pos. split; [exact Hp|].
  intros [E|IN]; [congruence| exact (NI IN)].
Qed.


(* ===================================================================== *)
(** ** 3. the objects a serializer reads: in the image, or inside ONE live *)
(**       heap block of the callers' list                                  *)
(* ===================================================================== *)
(** [ser_inblkA LB p n]: the object [p, p + n) lies in the image, or inside one live heap block of LB. Its bytes
    are kept by every call (outside the call's window, or by the callee's fk_keep); its shadow after a call comes
    from the image's place, or from AI_block at the new heap *)
Definition ser_inblkA (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (p n : Z) : Prop :=
  p + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI
  \/ (exists q A k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A k) LB
                    /\ A <= p /\ p + n <= A + k).

Lemma ser_inblk_subA : forall (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (p n p' n' : Z),
  ser_inblkA LB p n -> p <= p' -> p' + n' <= p + n -> ser_inblkA LB p' n'.
Proof.
  intros LB p n p' n' [I|(q & A & k & Hb & PA & PE)] P1 P2.
  - left. lia.
  - right. exists q, A, k. split; [exact Hb|]. lia.
Qed.

Lemma ser_inblk_inclA : forall (LB LBx : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (p n : Z),
  ser_inblkA LB p n -> (forall b, In b LB -> In b LBx) -> ser_inblkA LBx p n.
Proof.
  intros LB LBx p n [I|(q & A & k & Hb & PA & PE)] INC.
  - left. exact I.
  - right. exists q, A, k. split; [exact (INC _ Hb)|]. lia.
Qed.

Section KeptObjA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** an address of the image, or of the image's shadow [ShadowA.SHB, ShadowA.shadow_of AddrAU.img_hi), is outside a
      call's window (             r2 AU: the 11-15 decimal shadow bound            = SHB + 11-15 img_hi / 8 is named,    ) *)
  Lemma ser_img_outA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (S lo sp x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo <= sp -> sp <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    (0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi)
    \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) x.
  Proof.
    intros L S lo sp x SH LOI LOA LOS SPH FKR Hx.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold HIGHMEM_LO in SH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    unfold vnv_entW. cbn [app outside]. rewrite ?A_minvA.shadow_of_div in *. unfold SHB in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
    repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  (** the bytes of such an object are kept by a call *)
  Lemma ser_inblk_keptA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S lo sp p n x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo <= sp -> sp <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    0 <= p -> ser_inblkA LB p n -> p <= x < p + n ->
    ser_keptA LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) x.
  Proof.
    intros L LB S lo sp p n x SH LOI LOA LOS SPH FKR P0 [I|(q & A & k & Hb & PA & PE)] Hx.
    - left. apply (ser_img_outA L S lo sp x SH LOI LOA LOS SPH FKR). left.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I. lia.
    - right. left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A k).
      split; [exact Hb|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      lia.
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the shadow of a range inside a live heap block, at any memory where the heap stands with that block *)
  Lemma ser_heap_shzA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LBx : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m : word -> option byte)
      q (A k p n : Z),
    AHEAPa L RNG st LBx m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A k) LBx ->
    A <= p -> p + n <= A + k -> 0 < n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p n.
  Proof.
    intros L RNG st LBx m q A k p n HA Hb PA PE N0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI L RNG st LBx m q A k HA Hb)
      as (_ & AR & _ & _ & SB & _).
    destruct AR as (ABK & K0 & KT & A16).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m A k p n SB);
      [lia| lia| Z.div_mod_to_equations; lia| exact PA| exact PE| exact N0].
  Qed.

  (** the shadow of an object (image, or inside a live heap block) at a memory a call can leave: the image's shadow
      is outside the call's window; a heap block's comes from the heap at the new memory *)
  Lemma ser_inblk_shzA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBx : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S lo sp p n : Z)
      (m m' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> lo <= sp -> sp <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    0 <= p -> 0 < n -> ser_inblkA LB p n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' ->
    (forall b, In b LB -> In b LBx) -> AHEAPa L RNG st LBx m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' p n.
  Proof.
    intros L RNG st LB LBx S lo sp p n m m' SH LOI LOA LOS SPH FKR P0 N0 [I|(q & A & k & Hb & PA & PE)] SHZ MU INC HA.
    - destruct SHZ as (r & LR & U). exists r. split; [exact LR|]. unfold u8ro in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact U| exact MU|].
      intros j Hj. unfold shz_bytes in Hj. rewrite length_app, repeat_length in Hj. cbn [length] in Hj.
      apply (ser_img_outA L S lo sp _ SH LOI LOA LOS SPH FKR). right.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I.
      rewrite !A_minvA.shadow_of_div. unfold SHB, nshz in *. rewrite ?Z.shiftr_div_pow2 in * by lia.
      change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
    - exact (ser_heap_shzA L RNG st LBx m' q A k p n HA (INC _ Hb) PA PE N0).
  Qed.
End KeptObjA.
