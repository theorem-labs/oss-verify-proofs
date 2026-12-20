(*         TWIN-ONLY (P2-C, 2026-10-30, for        's P2-D re-cut): the plain-image (P) twin of J6U/InflGzLib.v with P's
   frame. inflate stores the 2 or 4 header bytes at sp + 116 .. sp + 119 (sp = the frame's base, cv_sp v - 224), a hole of
   inflate's frame that no LMEM cell covers (the flush cell ends at + 112, the saved registers start at + 120), and calls
   crc32(check, sp + 116, 2 or 4). The model part is        's port (J6U's text); the Hole section is P's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p InflArmLib6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP.Zi Require Import IS6P.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** two / four single-byte cells make one read *)
Lemma rdn2_cells : forall mem a x0 x1, 0 <= a -> a + 2 <= 2 ^ 64 ->
  cell DPImg.psegs mem a 1 x0 -> cell DPImg.psegs mem (a + 1) 1 x1 ->
  rdn DPImg.psegs mem (zw a) 2 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1).
Proof.
  intros mem a x0 x1 Ha Hn H0 H1. unfold cell in *.
  change 2%nat with (1 + 1)%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. exact H1.
Qed.

Lemma rdn4_cells : forall mem a x0 x1 x2 x3, 0 <= a -> a + 4 <= 2 ^ 64 ->
  cell DPImg.psegs mem a 1 x0 -> cell DPImg.psegs mem (a + 1) 1 x1 -> cell DPImg.psegs mem (a + 2) 1 x2 -> cell DPImg.psegs mem (a + 3) 1 x3 ->
  rdn DPImg.psegs mem (zw a) 4 = Some (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1 ++ Z_to_le_bytes 1 x2 ++ Z_to_le_bytes 1 x3).
Proof.
  intros mem a x0 x1 x2 x3 Ha Hn H0 H1 H2 H3. unfold cell in *.
  change 4%nat with (1 + (1 + (1 + 1)))%nat. apply rdn_app; [exact H0|].
  rewrite <- zw_add_nat. apply rdn_app; [exact H1|].
  rewrite <- zw_add_nat, <- Z.add_assoc. apply rdn_app; [exact H2|].
  rewrite <- zw_add_nat, <- Z.add_assoc. exact H3.
Qed.

Lemma bytes2_val : forall x0 x1,
  map bv_unsigned (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1) = [x0 mod 256; x1 mod 256].
Proof.
  intros x0 x1. cbn [Z_to_le_bytes app map]. rewrite !Z_to_bv_unsigned. reflexivity.
Qed.

Lemma bytes4_val : forall x0 x1 x2 x3,
  map bv_unsigned (Z_to_le_bytes 1 x0 ++ Z_to_le_bytes 1 x1 ++ Z_to_le_bytes 1 x2 ++ Z_to_le_bytes 1 x3)
  = [x0 mod 256; x1 mod 256; x2 mod 256; x3 mod 256].
Proof.
  intros x0 x1 x2 x3. cbn [Z_to_le_bytes app map]. rewrite !Z_to_bv_unsigned. reflexivity.
Qed.

Section Hole.
  Variable v : icv.
  Hypothesis C : ictx v.

  Definition HOLE : franges := [(cv_sp v - 224 + 112, 8)].

  Lemma hole_wbytes : forall M M' (a : Z) bs,
    agree_out HOLE M M' -> cv_sp v - 224 + 112 <= a -> a + Z.of_nat (length bs) <= cv_sp v - 224 + 120 ->
    agree_out HOLE M (wbytes M' (zw a) bs).
  Proof.
    intros M M' a bs Hag Ha Hb. pose proof (ic_sp _ C) as Csp. unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp.
    apply agree_out_wbytes; [exact Hag | lia | lia |].
    intros x Hx. left. lia.
  Qed.

  Lemma LMEM_agree_hole : forall s c r M M',
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    agree_out HOLE M M' -> (forall x, M x <> None -> M' x <> None) ->
    LMEM v (mkW s c r) M'.
  Proof.
    intros s c r M M' HM Hput Hag Hg.
    open_ictx C. open_lmem HM. unfold HOLE in Hag.
    assert (DJ : forall a n, (cv_sp v - 224 + 120 <= a \/ a + n <= cv_sp v - 224 + 112) -> disj_franges [(cv_sp v - 224 + 112, 8)] a n).
    { intros a n Ha x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin]. }
    constructor; cbn [w_s w_c w_r].
    - intros x Hx. rewrite (Hag x); [exact (Mrod x Hx)|]. intros [Hin|Hin]; [| exact Hin]. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx Hin Csp. lia.
    - unfold is6_scalars in *. eapply (fields_agree_out DPImg.psegs _ M M' _ is6_layout _ is6_SIZE Msc is6_layout_within Hag); [| lia | unfold is6_SIZE; lia].
      apply DJ. unfold sep in CfS. unfold is6_SIZE. clear - CfS CS. lia.
    - eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mlens].
    - eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mwork].
    - eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mcodes].
    - intros Hwn. eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; unfold sep in CfW; clear - CfW CWB Hwn; lia | cbn; lia | lia | lia | exact (Mwin Hwn)].
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells4_nil|].
      eapply (cells4_agree_out _ M M'); [exact Hag | apply DJ; specialize (CfI ltac:(lia)); unfold sep in CfI; clear - CfI CI0; lia | cbn; lia | lia | lia | exact Minp].
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      eapply (cells_agree_out _ _ M M'); [exact Hag | apply DJ; specialize (CfP ltac:(lia)); unfold sep in CfP; clear - CfP CP0 Hput; lia | cbn; lia | lia | lia | exact Mout].
    - eapply (izs6p_agree v C); [exact Mzs | exact Hag | apply DJ; unfold sep in CfZ; clear - CfZ CZP; lia].
    - unfold iframe6p in *. unfold INF_FRAME in *.
      destruct Mfr as (Fsv & F104 & F96 & F88 & F72 & F56 & F48 & F40 & F32 & F24 & F16 & F8 & Fd0).
      split.
      { intros rg o Hro. pose proof (Fsv rg o Hro) as X. cbn in Hro.
        assert (Ho : 120 <= o /\ o + 8 <= 224)
          by (clear -Hro; destruct Hro as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]; injection E as <- <-; lia). clear Hro.
        eapply (cell_agree_out _ _ M M'); [exact Hag | apply DJ; lia | lia | cbn; lia | exact X]. }
      repeat match goal with |- _ /\ _ => split end;
        (eapply (cell_agree_out _ _ M M'); [exact Hag | apply DJ; lia | lia | cbn; lia | assumption]).
    - unfold INF_FRAME in *. eapply (cell_agree_out _ _ M M'); [exact Hag | apply DJ; lia | lia | cbn; lia | exact Moutc].
    - intros x Hx. apply Hg. apply Mmap_f. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_Z. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_S. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_P. exact Hx.
    - intros Hwn x Hx. apply Hg. apply (Mmap_W Hwn). exact Hx.
  Qed.

  Lemma RETC_agree_hole : forall w M M', RETC v w M -> agree_out HOLE M M' -> RETC v w M'.
  Proof.
    intros w M M' H Hag. pose proof (ic_sp _ C) as Csp. unfold RETC, HOLE, INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    eapply (cell_agree_out _ _ M M'); [exact Hag | | lia | cbn; lia | exact H].
    intros x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin].
  Qed.

  (** the hole is inside inflate's frame, so MFRAME allows it *)
  Lemma MFRAME_of_hole : forall put M M', agree_out HOLE M M' -> (forall x, M x <> None -> M' x <> None) ->
    MFRAME v put put M M'.
  Proof.
    intros put M M' Hag Hg. pose proof (ic_sp _ C) as Csp. unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp.
    split; [lia|]. split; [exact Hg|].
    intros x N1 N2 N3 N4. apply (Hag x). unfold HOLE, in_franges, INF_FRAME, INF_SCRATCH in *. intros [Hin|Hin]; [| exact Hin]. lia.
  Qed.
End Hole.
End FXG.
