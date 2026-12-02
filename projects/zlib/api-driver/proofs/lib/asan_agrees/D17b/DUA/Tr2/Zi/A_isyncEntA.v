(*            (shared C5               , rules               ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (replay row            ,                    and                ): r2 ASan edition. The         text
   holds replay lines, so the source is the unreplayed donor                                                                
   (md5                                 , 0 replay lines;                 ,                                ; the same text
   as the row's PORT candidate in                   ): its 9 statement heads are EQUAL to        's (                   
   drop replay lines, strip comments, cut at := / Proof); its imports are       modules only. Every proof rebuilt on r2.
   RETARGET (retarget_r5,          , ASan AddrA pair; decscan): (1) STATEMENT value: the entry piece's image footprint
   premise `rng RNG <11-15 image start> <11-15 image size>` is `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (the
   spelling of the placed r2 ASan texts); (2) proof only: the vacuous assertion of AddrA.img_hi against the 11-15 image top
   (decimal) is dropped with its uses (four `clear -` lists, one `rewrite ?`), and the same decimal in two proof asserts
   (DJ, FAB) is AddrA.img_hi. *)
(*           SPEED EDITION (   , proof only, statements unchanged): the side proofs that ran Z.div_mod_to_equations or an
   `in *` rewrite over the whole context first drop the hypotheses that are not arithmetic (Local Ltac clear_nonarith). *)
(* reloc14 a0bdb22227b2d77117dac80a147c672d *)
(* pc-inflate (ASan arm 22's inflateSync,           ): the entry of inflateSync on the dsl ASan image, A_INFLATESYNC
   + 0x0 .. + 0x1f0 (or the Z_BUF_ERROR exit to + 0x61c; zlib 1.4, + 0x878 at 1.3.1): the 224-byte save area (sd zero, the 13 saves), s0 = sp,
   sp := (sp - 224) & -32 = SB (the spill base s1), the use-after-return flag (1) and the shadow base, then
   __asan_stack_malloc_0(64) through FrameOccA's contract (a free class-0 slot gives a fresh frame F), the frame's
   header (magic, descriptor, pc) and its shadow (f1 f1 f1 f1 04 f3 f3 f3), then inflateStateCheck on the live stream
   (every check passes) and the Z_BUF_ERROR test (avail_in = 0 and bits < 8). The same shape as A_entryA (dsl_step)
   and           's IbEntA4a (inflateBack, class 0), walked here with the zstep kit. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iendF.   (* shb_off, mode_chk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiSyncLemP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation FKB0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0) F
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Local Ltac showc := lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => idtac "COND:" c
  | |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC:" pc end.
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
(*               (speed edition, proof only): before a whole-context Z.div_mod_to_equations or an `in *` rewrite inside a
   side proof, drop every hypothesis that is not arithmetic (they generalized / rewrote the memory and cell facts too,
   conversions the kernel redid at the Qed) *)
Local Ltac clear_nonarith :=
  repeat match goal with H : ?T |- _ =>
    lazymatch T with
    | _ <= _ => fail | _ < _ => fail | _ >= _ => fail | _ > _ => fail | (_ <= _)%nat => fail | (_ < _)%nat => fail
    | @eq Z _ _ => fail | @eq nat _ _ => fail | _ /\ _ => fail | _ \/ _ => fail | _ <> _ => fail | ~ _ => fail
    | _ => lazymatch type of T with Prop => clear H end
    end
  end.

(** a cell group's bytes are the memory's own, above the image *)
Lemma rw_cells_someE : forall (m : mem) A cs, rw_cells psegs m A cs -> AddrA.img_hi <= A ->
  A + Z.of_nat (cells_size cs) <= 2 ^ 63 ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (B0 & B1 & B)] _] HA HT x Hx.
  rewrite cells_bytes_length in B by exact Hwf.
  specialize (B (Z.to_nat (bv_unsigned x - A)) ltac:(lia)).
  rewrite Z2Nat.id in B by lia. replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in B by lia.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; lia).
  unfold wa in B. rewrite Z_to_bv_bv_unsigned in B. rewrite B.
  apply nth_error_Some. rewrite cells_bytes_length by exact Hwf. lia.
Qed.

(** the spill area [SB, SB + 120) inside the prologue's lower 152 bytes, for either realignment (SB = SP - 224 or
    SP - 240): the zero word and the rest as one junk cell *)
Lemma g256_sbE : forall (m : mem) SP SB j0 j1,
  rw_cells psegs m (SP + -256) [CB 32 j0; C8 (Z_to_bv 64 0); CB 112 j1] -> (SB = SP - 224 \/ SB = SP - 240) ->
  exists J, rw_cells psegs m SB [CB 120 J].
Proof.
  intros m SP SB j0 j1 H [E|E].
  - apply (proj1 (Startup_kit.rw_cells_app psegs m (SP + -256) [CB 32 j0] [C8 (Z_to_bv 64 0); CB 112 j1])) in H.
    destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (SP + -256 + Z.of_nat 32) with SB in H by lia.
    apply (rw_cells_merge psegs m SB [] [C8 (Z_to_bv 64 0); CB 112 j1] []) in H.
    cbn [app cells_size csize Nat.add cells_bytes] in H. eexists. exact H.
  - apply (rw_cells_split_CB psegs m (SP + -256) [] 32 j0 [C8 (Z_to_bv 64 0); CB 112 j1] [16%nat; 16%nat]) in H;
      [| reflexivity].
    cbn [app mk_CB_cells] in H.
    apply (proj1 (Startup_kit.rw_cells_app psegs m (SP + -256) [CB 16 (firstn 16 j0)] _)) in H.
    destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (SP + -256 + Z.of_nat 16) with SB in H by lia.
    apply (rw_cells_split_CB psegs m SB [CB 16 (firstn 16 (skipn 16 j0)); C8 (Z_to_bv 64 0)] 112 j1 [] [96%nat; 16%nat])
      in H; [| reflexivity].
    cbn [app mk_CB_cells] in H.
    apply (proj1 (Startup_kit.rw_cells_app psegs m SB
                    [CB 16 (firstn 16 (skipn 16 j0)); C8 (Z_to_bv 64 0); CB 96 (firstn 96 j1)] _)) in H.
    destruct H as [H _].
    apply (rw_cells_merge psegs m SB [] [CB 16 (firstn 16 (skipn 16 j0)); C8 (Z_to_bv 64 0); CB 96 (firstn 96 j1)] [])
      in H.
    cbn [app cells_size csize Nat.add cells_bytes] in H. eexists. exact H.
Qed.

(** the stack's facts reach over a cell group right above it *)
Lemma stk_extE : forall (m : mem) lo mid hi cs, stk psegs m lo mid -> rw_cells psegs m mid cs ->
  mid <= hi <= mid + Z.of_nat (cells_size cs) -> stk psegs m lo hi.
Proof.
  intros m lo mid hi cs (S0 & S1 & S2) [[Hwf (B0 & B1 & B)] (W0 & W1 & W)] Hh.
  rewrite cells_bytes_length in B1, B by exact Hwf.
  split; [exact S0|]. split; [lia|]. intros a Ha.
  destruct (Z_lt_le_dec a mid) as [Hl|Hl]; [apply S2; lia|].
  split.
  - specialize (W (a - mid) ltac:(lia)). replace (mid + (a - mid)) with a in W by lia. exact W.
  - specialize (B (Z.to_nat (a - mid)) ltac:(lia)). rewrite Z2Nat.id in B by lia.
    replace (mid + (a - mid)) with a in B by lia. rewrite B.
    destruct (nth_error (cells_bytes cs) (Z.to_nat (a - mid))) eqn:E; [eauto|].
    apply nth_error_None in E. rewrite cells_bytes_length in E by exact Hwf. lia.
Qed.

Section EntA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.

  (** objects inside live blocks across a call that keeps them (          's ZIBA/IbE3dA, image-free here) *)
  Lemma bytes_keepE : forall LB (m M : mem) A bs, bytes_at psegs m A bs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m M ->
    (forall i, (i < length bs)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LB (A + Z.of_nat i)) ->
    bytes_at psegs M A bs.
  Proof.
    intros LB m M A bs (H0 & H1 & H) FK IN. split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (H i Hi). unfold mrd.
    assert (E : M (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) by (apply FK; [lia| left; exact (IN i Hi)]).
    rewrite E. reflexivity.
  Qed.

  Lemma rw_cells_keepE : forall LB (m M : mem) A cs, rw_cells psegs m A cs ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m M -> (forall x, m x <> None -> M x <> None) ->
    (forall i, (i < cells_size cs)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LB (A + Z.of_nat i)) ->
    rw_cells psegs M A cs.
  Proof.
    intros LB m M A cs [[Hwf HB] HW] FK G IN. split; [split; [exact Hwf|]|].
    - eapply bytes_keepE; [exact HB | exact FK |]. intros i Hi. apply IN. rewrite <- (cells_bytes_length cs Hwf). exact Hi.
    - exact (wr_at_transport psegs m M A _ HW (ShadowKitA.wmono_grow _ m M G)).
  Qed.

  Lemma bytes_keep_shE : forall LB (m M : mem) P len bs, bytes_at psegs m (shadow_of P) bs ->
    length bs = nshz P len -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
    (forall x, P <= x < P + len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_fake LB x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m M -> bytes_at psegs M (shadow_of P) bs.
  Proof.
    intros LB m M P len bs (H0 & H1 & H) EL HP Hl HPl IF FK. split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (H i Hi). unfold mrd.
    rewrite EL in Hi. unfold nshz in Hi. rewrite Z.shiftr_div_pow2 in Hi by lia. rewrite Z.shiftr_div_pow2 in Hi by lia.
    change (2 ^ 3) with 8 in Hi.
    set (a' := Z.max P (8 * (P / 8 + Z.of_nat i))).
    assert (A1 : P <= a' < P + len) by (unfold a'; Z.div_mod_to_equations; lia).
    assert (A2 : shadow_of a' = shadow_of P + Z.of_nat i).
    { unfold a', shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      destruct (Nat.eq_dec i 0) as [->|Ni].
      - rewrite Z.max_l by (Z.div_mod_to_equations; lia). lia.
      - rewrite Z.max_r by (Z.div_mod_to_equations; lia).
        rewrite Z.mul_comm, Z.div_mul by lia. lia. }
    assert (E : M (wa (shadow_of P + Z.of_nat i)) = m (wa (shadow_of P + Z.of_nat i))).
    { rewrite <- A2. unfold wa. apply FK.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right. exists a'. split; [exact (IF a' A1) | reflexivity]. }
    rewrite E. reflexivity.
  Qed.

  (** an object's shz0 at M from its block: a heap block's shadow (AI_block), a fake frame's kept *)
  Lemma shz0_blkE : forall L RNG st (LBk : list ablock) (m M : mem) F P len b,
    AHEAPa L RNG st (FKB0 F :: LBk) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LBk m M -> In b LBk ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= P ->
    P + len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b ->
    0 < len -> 0 <= P -> P + len <= 2 ^ 47 -> P mod 8 = 0 -> len mod 8 = 0 ->
    shz0 psegs m P len -> shz0 psegs M P len.
  Proof.
    intros L RNG st LBk m M F P len [[p | c] A n] HM FK Hb B1 B2 Hl HP HPl P8 L8 H; cbn in B1, B2.
    - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.shz0_of_shz8A M P len HP P8 L8 Hl).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI L RNG st _ M p A n HM
                    (or_intror Hb)) as (_ & (AB1 & AB2 & AB3 & AB4) & _ & _ & SB & _).
      pose proof (@ATOP_hi rc) as AHi.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB1.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs M A n P len SB);
        [lia | lia | Z.div_mod_to_equations; lia | lia | lia | lia].
    - unfold shz0, u8ro in *. eapply bytes_keep_shE; [exact H | | exact HP | exact Hl | exact HPl | | exact FK].
      + rewrite repeat_length. reflexivity.
      + intros x Hx. exists c, A, n. split; [exact Hb | lia].
  Qed.

  (** what the entry hands on at its memory m' (the call's memory m): the fresh frame F and its block in the heap, the
      machine, the stack below the prologue's bytes and the stack_malloc window's zero shadow under SB, the frame rule
      (fk_keep; agree_out off the fake stack, the window and the prologue's 256 bytes), and the cells the entry wrote:
      the frame's header, its shadow, the spill area (with F at + 112), the 13 saves *)
  Definition isync_ent_postA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ablock) (m m' : mem) (SP lo SB F : Z)
      (J jk : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    (SB = SP - 224 \/ SB = SP - 240) /\ SB mod 32 = 0
    /\ 0 < F /\ F mod 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F (F + 64)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L <= F
    /\ F + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ
    /\ AHEAPa L RNG st (FKB0 F :: LB) m'
    /\ mem_inv psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' /\ stk psegs m' lo (SP - 256)
    /\ stk_shz0 psegs m' SB 4096
    /\ (forall x : word, m x <> None -> m' x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m m'
    /\ rw_cells psegs m' F [C8 (wz 1102416563); C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk;
                            C8 (wz (fflag L 0 F))]
    /\ rw_cells psegs m' (Z.shiftr F 3 + 2147450880)
         [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4);
          C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))]
    /\ rw_cells psegs m' SB [CB 112 J; C8 (wz F)]
    /\ rw_cells psegs m' (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                    C8 s0; C8 ra].

  (*               (speed edition): the Qed cut. isync_entryA_ok's proof after the call's post (from the final
     memory mF on) is these two lemmas, each over the proof context at its cut (the old proof text unchanged inside),
     so each Qed checks its own part *)
  Lemma isync_ent_tlB : forall (L : ABase.alayout)
      (RNG : footprint)
      (st : AsanCtrl.astate)
      (LB : list ablock)
      (m : mem)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (Q : machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP lo pv S len bits zah zfh mode : Z)
      (bp bs : ablock)
      (HA : AHEAPa L RNG st LB m)
      (LKB : lb_ablk LB)
      (SMF : FrameOccA.sm_free L LB 0)
      (m1 : mem)
      (RT : RtCellsA.rt_cellsA m)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4352 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SPH : SP <= 2 ^ 47)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 4352)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (RFK : AFake_iface.afake_rng L RNG)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (PVA : id (pv + 112 <= lo \/ SP <= pv))
      (S0 : 0 < S)
      (S16 : S mod 16 = 0)
      (SM : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (SST : id (S + 7176 <= lo \/ SP <= S))
      (APS : id (pv + 112 <= S \/ S + 7176 <= pv))
      (BPI : In bp LB)
      (BP1 : ABase.ab_addr bp <= pv)
      (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp)
      (BSI : In bs LB)
      (BS1 : ABase.ab_addr bs <= S)
      (BS2 : S + 7176 <= ABase.ab_addr bs + ABase.ab_size bs)
      (ZA : 0 < zah < 2 ^ 64)
      (ZF : 0 < zfh < 2 ^ 64)
      (MR : 16180 <= mode <= 16211)
      (LR : 0 <= len < 2 ^ 32)
      (BR : 0 <= bits < 64)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 7176)
      (SVS : Z)
      (RSS : rng RNG SVS 897)
      (K1 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len <> 0 \/ 8 <= bits -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (pv + 8)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m' (seg_rom psegs))))
      (K2 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len = 0 -> bits < 8 -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (-5)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x61c))) fc None m' (seg_rom psegs))))
      (RT0 : RtCellsA.rt_cellsA m)
      (ALo : 140735332483072 <= ATOP)
      (SHB0 : shbase_ok Segs6a.s6a_segs m)
      (UAR0 : uar_on Segs6a.s6a_segs m)
      (ST0 : stk psegs m lo SP)
      (SZ0 : stk_shz0 psegs m SP 4352)
      (LO0 : 0 <= lo)
      (junk junk0 : list byte)
      (MU : munch [(SP + -256, SP)] m m1)
      (WM : wmono psegs m m1)
      (SB : Z)
      (SBc : SB = SP - 224 \/ SB = SP - 240)
      (SB32 : SB mod 32 = 0)
      (HA1 : AHEAPa L RNG st LB m1)
      (FK1 : FrameA.fk_keep LB m m1)
      (G1 : forall x : word, m x <> None -> m1 x <> None)
      (J : list byte)
      (F : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (m' : mem)
      (AGO : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) m1 m')
      (FKK : FrameA.fk_keep LB m1 m')
      (GR : forall x : word, m1 x <> None -> m' x <> None)
      (SZ' : stk_shz0 psegs m' SB FrameA.SM_STK)
      (SVF : Z)
      (mF : mem)
      (MI : mem_inv psegs mF)
      (FP : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ABase.ablk F (F + 64))
      (FIN1 : ABase.al_fake L <= F)
      (FIN2 : F + 64 <= ABase.al_fake L + 11571200)
      (HA' : AHEAPa L RNG st (FKB0 F :: LB) m')
      (j0 j1 j2 : word)
      (jk : list byte)
      (AF1 : ABase.AIMG_HI <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (DJ : forall x : Z, 0 <= x < AddrA.img_hi \/ SB <= x < SP -> ~ MemRel.in_franges (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) x)
      (ST : stk psegs mF lo (SP - 256))
      (FKA : FrameA.fk_keep LB m m')
      (GRA : forall x : word, m x <> None -> m' x <> None)
      (DFB : forall b : ablock, In b LB -> ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
      (DPF : id (F + 64 <= pv \/ pv + 112 <= F))
      (DSF : id (F + 64 <= S \/ S + 7176 <= F))
      (FB : AddrA.img_hi <= F /\ 0 <= 64 /\ F + 64 <= ATOP)
      (N8 : nshz F 64 = 8%nat)
      (RFR : rng RNG F 64)
      (ESVF : SVF = (Z.shiftr F 3) + SHB)
      (SVB' : 2147450880 <= SVF /\ SVF + 8 <= 17594333495296)
      (RFS' : rng RNG SVF 8)
      (SVSB : SVF + 8 <= SB)
      (FSB : F + 64 <= SB)
      (FSV : F + 64 <= SVF \/ SVF + 8 <= F)
      (N14 : nshz pv 112 = 14%nat)
      (N897 : nshz S 7176 = 897%nat)
      (SVPb : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SVSb : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296)
      (DSP : id (SVF + 8 <= SVP \/ SVP + 14 <= SVF))
      (DSS : id (SVF + 8 <= SVS \/ SVS + 897 <= SVF))
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897)
      (ESVP : id (SVP = (Z.shiftr pv 3) + 2147450880))
      (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880))
      (FAB : AddrA.img_hi <= F /\ F + 64 <= 2147446784 \/ 17594333495296 <= F /\ F + 64 <= ATOP)
      (MU2 : munch [(SB, SB + 120); (F, F + 64); (SVF, SVF + 8)] m' mF)
      (WM2 : wmono psegs m' mF)
      (SBL : SP - 240 <= SB <= SP - 224)
      (FRS : rw_cells psegs mF SB [CB 112 (firstn 112 J); C8 (wz F)])
      (FRC : rw_cells psegs mF F [C8 (wz 1102416563); C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk; C8 (wz (fflag L 0 F))])
      (SHC : rw_cells psegs mF ((Z.shiftr F 3) + 2147450880) [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))])
      (CAI : rw_cells psegs mF (pv + 8) [C4 (wz len)])
      (CPV : rw_cells psegs mF (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)])
      (CS0 : rw_cells psegs mF S [C8 (wz pv); C4 (wz mode)])
      (CBT : rw_cells psegs mF (S + 104) [C4 (wz bits)])
      (GOT : rw_cells psegs mF AddrA.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (wz AddrA.d___asan_shadow_memory_dynamic_address)])
      (SHV : rw_cells psegs mF AddrA.d___asan_shadow_memory_dynamic_address [C8 (wz SHB)])
      (UAR : rw_cells psegs mF AddrA.d___asan_option_detect_stack_use_after_return [C4 (wz 1)])
      (UGOT : rw_cells psegs mF AddrA.a__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_9 [C8 (wz AddrA.d___asan_option_detect_stack_use_after_return)])
      (CSV : rw_cells psegs mF (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (SZP : u8ro psegs mF SVP (repeat (Z_to_bv 8 0) 14))
      (SZS : u8ro psegs mF SVS (repeat (Z_to_bv 8 0) 897))
      (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
      (SR : 0 < S /\ S + 7176 <= 2 ^ 47)
      (RD : ov_read_bytes psegs mF (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0])
      (RD0 : ov_read_bytes psegs mF (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0])
      (RD1 : ov_read_bytes psegs mF (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0])
      (RD2 : ov_read_bytes psegs mF (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0])
      (RD3 : ov_read_bytes psegs mF (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0])
      (RD4 : ov_read_bytes psegs mF (wa (SVP + 1)) 1 = Some [Z_to_bv 8 0])
      (AGM2 : forall x : word, ~ SB <= bv_unsigned x < SB + 120 -> ~ F <= bv_unsigned x < F + 64 -> ~ SVF <= bv_unsigned x < SVF + 8 -> mF x = m' x)
      (GR2 : forall x : word, m' x <> None -> mF x <> None)
      (ESF : SVF = F / 8 + 2147450880)
      (AGT : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mF)
      (FKT : FrameA.fk_keep LB m mF)
      (HAf : AHEAPa L RNG st (FKB0 F :: LB) mF)
      (RTf : RtCellsA.rt_cellsA mF)
      (SZf : stk_shz0 psegs mF SB 4096)
      (GRT : forall x : word, m x <> None -> mF x <> None)
      (J0 : list byte)
      (POST : isync_ent_postA L RNG st LB m mF SP lo SB F J0 jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (wz 31)) TEmpty) (Some y7) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (wz (pv + 72))) TEmpty) (Some (wz (pv + 8))) (TNode TEmpty (Some (wz (SVP + 9))) TEmpty))) (Some (wz (addr! (AddrA.f_inflateSync + 0x70)))) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (wz SB)) (TNode TEmpty (Some (wz SVF)) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (mode - 16180))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVP + 1))) TEmpty) (Some (wz SP)) (TNode TEmpty (Some (wz F)) TEmpty)) (Some (wz RATP_A)) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (sx32 (wz len))) (TNode TEmpty (Some y28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some (wz pv)) TEmpty) (Some (wz F)) (TNode TEmpty (Some (wz 2147450880)) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (wz (SVP + 7))) (TNode TEmpty (Some y30) TEmpty))))) FR (if negb (bv_eqb (sx32 (wz len)) (wz 0)) then wz (addr! (AddrA.f_inflateSync + 0x1f0)) else wz (addr! (AddrA.f_inflateSync + 0x1c8))) fc None mF (seg_rom psegs)).
  Proof.
    intros L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV SVP RPVS RS SVS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' SVF mF MI FP F64 ABK FIN1 FIN2 HA' j0 j1 j2 jk AF1 AF2 DJ ST FKA GRA DFB DPF DSF FB N8 RFR ESVF SVB' RFS' SVSB FSB FSV N14 N897 SVPb SVSb DSP DSS HN14 HN897 ESVP ESVS FAB MU2 WM2 SBL FRS FRC SHC CAI CPV CS0 CBT GOT SHV UAR UGOT CSV SZP SZS PVR SR RD RD0 RD1 RD2 RD3 RD4 AGM2 GR2 ESF AGT FKT HAf RTf SZf GRT J0 POST.
    (* the registers K's state names, in its forms *)
    replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - PV0 PV8; Z.div_mod_to_equations; lia).
    replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - PV0 PV8; Z.div_mod_to_equations; lia).
    replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
      by (unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - PV0 PV8; Z.div_mod_to_equations; lia).
    replace SVF with (Z.shiftr F 3 + 2147450880) by (rewrite ESVF; reflexivity).
    replace (wz (-16180)) with (wz 18446744073709535436) by (apply bv_eq; reflexivity).
    unhide K1. unhide K2.
    (* bnez a3 (avail_in) *)
    if_cases KA; zify_cond KA.
    - (* avail_in <> 0: + 0x1f0 *)
      assert (LN : len <> 0) by (intros E; apply KA; apply (proj2 (ZiSyncLemP.sx32_u0 len LR)); exact E).
      apply evtF_done. eapply K1; [exact POST| left; exact LN].
    - assert (L0 : len = 0) by exact (proj1 (ZiSyncLemP.sx32_u0 len LR) KA).
      (* add a2,s5,104 ; srl a3 ; add a3 ; lb (shadow(S + 104)) ; bnez ; lw a2,0(a2) bits ; li a3,8 ; bgeu a2,a3 *)
      zstep. zstep. zstep.
      assert (E88 : Z.shiftr (S + 104) 3 + 2147450880 = SVS + 13).
      { unfold id in ESVS. rewrite ESVS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        clear - S0 S16. Z.div_mod_to_equations. lia. }
      rewrite E88. clear E88.
      sh_rd SZS 13. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
      zstep. rewrite (Stdio_pure.sx32_small bits) by lia. zstep. zstep.
      if_cases KB; zify_cond KB.
      + (* bits >= 8: + 0x1f0 *)
        apply evtF_done. eapply K1; [exact POST| right; lia].
      + (* li a1,-5 ; j + 0x61c *)
        zstep. zstep. apply evtF_done. eapply K2; [exact POST| exact L0| lia].
  Qed.

  Lemma isync_ent_tlA : forall (L : ABase.alayout)
      (RNG : footprint)
      (st : AsanCtrl.astate)
      (LB : list ablock)
      (m : mem)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (Q : machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP lo pv S len bits zah zfh mode : Z)
      (bp bs : ablock)
      (HA : AHEAPa L RNG st LB m)
      (LKB : lb_ablk LB)
      (SMF : FrameOccA.sm_free L LB 0)
      (m1 : mem)
      (RT : RtCellsA.rt_cellsA m)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4352 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SPH : SP <= 2 ^ 47)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 4352)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (RFK : AFake_iface.afake_rng L RNG)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (PVA : id (pv + 112 <= lo \/ SP <= pv))
      (S0 : 0 < S)
      (S16 : S mod 16 = 0)
      (SM : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (SST : id (S + 7176 <= lo \/ SP <= S))
      (APS : id (pv + 112 <= S \/ S + 7176 <= pv))
      (BPI : In bp LB)
      (BP1 : ABase.ab_addr bp <= pv)
      (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp)
      (BSI : In bs LB)
      (BS1 : ABase.ab_addr bs <= S)
      (BS2 : S + 7176 <= ABase.ab_addr bs + ABase.ab_size bs)
      (ZA : 0 < zah < 2 ^ 64)
      (ZF : 0 < zfh < 2 ^ 64)
      (MR : 16180 <= mode <= 16211)
      (LR : 0 <= len < 2 ^ 32)
      (BR : 0 <= bits < 64)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 7176)
      (SVS : Z)
      (RSS : rng RNG SVS 897)
      (K1 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len <> 0 \/ 8 <= bits -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (pv + 8)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m' (seg_rom psegs))))
      (K2 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len = 0 -> bits < 8 -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (-5)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x61c))) fc None m' (seg_rom psegs))))
      (RT0 : id (RtCellsA.rt_cellsA m))
      (ALo : 140735332483072 <= ATOP)
      (SHB0 : shbase_ok Segs6a.s6a_segs m)
      (UAR0 : uar_on Segs6a.s6a_segs m)
      (ST0 : stk psegs m lo SP)
      (SZ0 : stk_shz0 psegs m SP 4352)
      (LO0 : 0 <= lo)
      (junk junk0 : list byte)
      (MU : munch [(SP + -256, SP)] m m1)
      (WM : wmono psegs m m1)
      (SB : Z)
      (SBc : id (SB = SP - 224 \/ SB = SP - 240))
      (SB32 : SB mod 32 = 0)
      (HA1 : AHEAPa L RNG st LB m1)
      (FK1 : FrameA.fk_keep LB m m1)
      (G1 : forall x : word, m x <> None -> m1 x <> None)
      (J : list byte)
      (F : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (m' : mem)
      (AGO : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) m1 m')
      (FKK : FrameA.fk_keep LB m1 m')
      (GR : forall x : word, m1 x <> None -> m' x <> None)
      (SZ' : stk_shz0 psegs m' SB FrameA.SM_STK)
      (SVF : Z)
      (mF : mem)
      (MI : mem_inv psegs mF)
      (FP : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ABase.ablk F (F + 64))
      (FIN1 : ABase.al_fake L <= F)
      (FIN2 : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ)
      (HA' : AHEAPa L RNG st (FKB0 F :: LB) m')
      (j0 j1 j2 : word)
      (jk : list byte)
      (AF1 : ABase.AIMG_HI <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (DJ : forall x : Z, 0 <= x < AddrA.img_hi \/ SB <= x < SP -> ~ MemRel.in_franges (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) x)
      (ST : stk psegs mF lo (SP + -256))
      (FKA : FrameA.fk_keep LB m m')
      (GRA : forall x : word, m x <> None -> m' x <> None)
      (DFB : forall b : ablock, In b LB -> ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
      (DPF : id (F + 64 <= pv \/ pv + 112 <= F))
      (DSF : id (F + 64 <= S \/ S + 7176 <= F))
      (FB : AddrA.img_hi <= F /\ 0 <= 64 /\ F + 64 <= ATOP)
      (N8 : nshz F 64 = 8%nat)
      (RFR : rng RNG F 64)
      (ESVF : id (SVF = (Z.shiftr F 3) + SHB))
      (SVB' : 2147450880 <= SVF /\ SVF + 8 <= 17594333495296)
      (RFS' : rng RNG SVF 8)
      (SVSB : SVF + 8 <= SB)
      (FSB : F + 64 <= SB)
      (FSV : F + 64 <= SVF \/ SVF + 8 <= F)
      (N14 : nshz pv 112 = 14%nat)
      (N897 : nshz S 7176 = 897%nat)
      (SVPb : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SVSb : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296)
      (DSP : id (SVF + 8 <= SVP \/ SVP + 14 <= SVF))
      (DSS : id (SVF + 8 <= SVS \/ SVS + 897 <= SVF))
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897)
      (ESVP : id (SVP = (Z.shiftr pv 3) + 2147450880))
      (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880))
      (FAB : id (AddrA.img_hi <= F /\ F + 64 <= 2147446784 \/ 17594333495296 <= F /\ F + 64 <= ATOP))
      (MU2 : munch [(SB, SB + 120); (F, F + 64); (SVF, SVF + 8)] m' mF)
      (WM2 : wmono psegs m' mF)
      (SBL : SP - 240 <= SB <= SP - 224)
      (FRS : rw_cells psegs mF SB [CB 112 (firstn 112 J); C8 (wz F)])
      (FRC : rw_cells psegs mF F [C8 (wz 1102416563); C8 (wz AddrA.a_inflateSync_3); C8 (wz AddrA.f_inflateSync); CB 32 jk; C8 (wz (fflag L 0 F))])
      (SHC : rw_cells psegs mF SVF [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))])
      (CAI : rw_cells psegs mF (pv + 8) [C4 (wz len)])
      (CPV : rw_cells psegs mF (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)])
      (CS0 : rw_cells psegs mF S [C8 (wz pv); C4 (wz mode)])
      (CBT : rw_cells psegs mF (S + 104) [C4 (wz bits)])
      (GOT : rw_cells psegs mF AddrA.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (wz AddrA.d___asan_shadow_memory_dynamic_address)])
      (SHV : rw_cells psegs mF AddrA.d___asan_shadow_memory_dynamic_address [C8 (wz SHB)])
      (UAR : rw_cells psegs mF AddrA.d___asan_option_detect_stack_use_after_return [C4 (wz 1)])
      (UGOT : rw_cells psegs mF AddrA.a__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_9 [C8 (wz AddrA.d___asan_option_detect_stack_use_after_return)])
      (CSV : rw_cells psegs mF (SP + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (SZP : u8ro psegs mF SVP (repeat (Z_to_bv 8 0) 14))
      (SZS : u8ro psegs mF SVS (repeat (Z_to_bv 8 0) 897))
      (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
      (SR : 0 < S /\ S + 7176 <= 2 ^ 47)
      (RD : ov_read_bytes psegs mF (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0])
      (RD0 : ov_read_bytes psegs mF (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0])
      (RD1 : ov_read_bytes psegs mF (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0])
      (RD2 : ov_read_bytes psegs mF (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0])
      (RD3 : ov_read_bytes psegs mF (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0])
      (RD4 : ov_read_bytes psegs mF (wa (SVP + 1)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (wz 31)) TEmpty) (Some y7) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (wz (pv + 72))) TEmpty) (Some (wz (pv + 8))) (TNode TEmpty (Some (wz (SVP + 9))) TEmpty))) (Some (wz (addr! (AddrA.f_inflateSync + 0x70)))) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (wz SB)) (TNode TEmpty (Some (wz SVF)) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some (wz S)) TEmpty) (Some (wz (mode - 16180))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (wz (SVP + 1))) TEmpty) (Some (wz SP)) (TNode TEmpty (Some (wz F)) TEmpty)) (Some (wz RATP_A)) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (sx32 (wz len))) (TNode TEmpty (Some y28) TEmpty))) (Some (wz SB)) (TNode (TNode (TNode TEmpty (Some (wz pv)) TEmpty) (Some (wz F)) (TNode TEmpty (Some (wz 2147450880)) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (wz (SVP + 7))) (TNode TEmpty (Some y30) TEmpty))))) FR (if negb (bv_eqb (sx32 (wz len)) (wz 0)) then wz (addr! (AddrA.f_inflateSync + 0x1f0)) else wz (addr! (AddrA.f_inflateSync + 0x1c8))) fc None mF (seg_rom psegs)).
  Proof.
    intros L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV SVP RPVS RS SVS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' SVF mF MI FP F64 ABK FIN1 FIN2 HA' j0 j1 j2 jk AF1 AF2 DJ ST FKA GRA DFB DPF DSF FB N8 RFR ESVF SVB' RFS' SVSB FSB FSV N14 N897 SVPb SVSb DSP DSS HN14 HN897 ESVP ESVS FAB MU2 WM2 SBL FRS FRC SHC CAI CPV CS0 CBT GOT SHV UAR UGOT CSV SZP SZS PVR SR RD RD0 RD1 RD2 RD3 RD4.
    unhide SBc. unhide FAB. unhide RT0.
    assert (AGM2 : forall x : word, ~ (SB <= bv_unsigned x < SB + 120) -> ~ (F <= bv_unsigned x < F + 64) ->
              ~ (SVF <= bv_unsigned x < SVF + 8) -> mF x = m' x)
      by (intros x X1 X2 X3; apply MU2; cbn [outside]; repeat split; try exact I; assumption).
    (* the memory grew: off the three ranges it is m''s, on them the cells hold bytes *)
    assert (GR2 : forall x : word, m' x <> None -> mF x <> None).
    { intros x Hx. pose proof (bv_unsigned_in_range 64 x) as Hu. unfold bv_modulus in Hu.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in Hu.
      destruct (Z_le_gt_dec SB (bv_unsigned x)) as [A1|A1]; [destruct (Z_lt_le_dec (bv_unsigned x) (SB + 120)) as [A2|A2]|].
      { apply (rw_cells_someE _ SB _ FRS); [lia| cbn; lia| cbn; lia]. }
      all: destruct (Z_le_gt_dec F (bv_unsigned x)) as [B1|B1]; [destruct (Z_lt_le_dec (bv_unsigned x) (F + 64)) as [B2|B2]|].
      all: try (apply (rw_cells_someE _ F _ FRC); [lia| cbn; lia| cbn; lia]).
      all: destruct (Z_le_gt_dec SVF (bv_unsigned x)) as [C1|C1]; [destruct (Z_lt_le_dec (bv_unsigned x) (SVF + 8)) as [C2|C2]|].
      all: try (apply (rw_cells_someE _ SVF _ SHC); [lia| cbn; lia| cbn; lia]).
      all: rewrite AGM2; [exact Hx| lia| lia| lia]. }
    assert (ESF : SVF = F / 8 + 2147450880)
      by (unfold id in ESVF; rewrite ESVF; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in FIN2.
    (* the frame rule against the call's memory m *)
    assert (AGT : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++ stk_out SB 4096 ++ [(SP - 256, 256)]) m mF).
    { intros x Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges]
        in Hx.
      pose proof (bv_unsigned_in_range 64 x) as Hu. unfold bv_modulus in Hu. change (2 ^ Z.of_N 64) with (2 ^ 64) in Hu.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, shadow_of, SHB, nshz in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite AGM2; [| clear - Hx SBc; lia| clear - Hx FIN1 FIN2; lia| clear - Hx ESF FIN1 FIN2 FP; Z.div_mod_to_equations; lia].
      rewrite (AGO x).
      - rewrite (MU x); [reflexivity| cbn [outside]; split; [clear - Hx; lia| exact I]].
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, shadow_of, SHB, nshz,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Hx. lia. }
    (* every live block and fake shadow of LB kept *)
    assert (FKT : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m mF).
    { intros a Ha Hk. change (Z_to_bv 64 a) with (wa a). rewrite <- (FKA a Ha Hk). unfold wa.
      apply AGM2; rewrite unsigned_lit by lia.
      all: destruct Hk as [(b & Hb & Hb1) | (a' & (cls & A & n & Hin & Ha') & ->)].
      all: try (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m b HA Hb)
                  as (Bb1 & _ & Bb2); pose proof (DFB b Hb) as Db; pose proof (LKB b Hb) as Lb;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in Lb;
                clear - Hb1 Bb1 Bb2 Db Lb SVB' LOA LOS SBc; lia).
      all: pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m _ HA Hin)
             as (Bb1 & _ & Bb2); pose proof (DFB _ Hin) as Db;
           cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
             in Bb1, Bb2, Db;
           unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in Bb1;
           unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
           clear - Ha' Bb1 Bb2 Db ESF F64 LOA LOS SBc LOH FAB SPH; Z.div_mod_to_equations; lia. }
    (* the heap: the three ranges are client stack, the fresh frame and its shadow *)
    assert (HAf : AHEAPa L RNG st (FKB0 F :: LB) mF).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st _ m' mF
                [(SB, SB + 120); (F, F + 64); (SVF, SVF + 8)] HA' MU2 WM2 _).
      constructor; [|constructor; [|constructor; [|constructor]]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      - left; left; split; lia.
      - left; right; right. exists 0, F, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0).
        split; [left; reflexivity|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize.
        change (2 ^ (6 + 0)) with 64. lia.
      - right; right; right; right. exists 0, F, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0).
        split; [left; reflexivity|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
        change (2 ^ (6 + 0)) with 64. rewrite ESF. clear - F64 FP. Z.div_mod_to_equations. lia. }
    (* the runtime's image cells, off every range the entry wrote *)
    assert (RTf : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mF).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_updwinF.rt_cellsA_eq_on m mF RT0). intros x Hx. apply AGT.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, shadow_of, SHB, nshz.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - Hx AF1 SBc LOS LOH. Z.div_mod_to_equations. lia. }
    (* the stack_malloc window's zero shadow under SB, off the three ranges *)
    assert (SZf : stk_shz0 psegs mF SB 4096).
    { unfold stk_shz0, shz0, u8ro in SZ' |- *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK in SZ'.
      eapply bytes_at_munch; [exact SZ'| exact MU2|]. intros i Hi. rewrite repeat_length in Hi.
      cbn [outside]. clear_nonarith. unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
      repeat split; try exact I; clear - Hi ESF FAB LOA LOS LOH SBc FSB SPH; Z.div_mod_to_equations; lia. }
    assert (GRT : forall x : word, m x <> None -> mF x <> None) by (intros x Hx; apply GR2, GRA, Hx).
    unfold id in ESVF. rewrite ESVF in SHC. unfold SHB in SHC.
    replace (SP + -104) with (SP - 104) in CSV by lia.
    replace (SP + -256) with (SP - 256) in ST by lia.
    assert (POST : exists J0, isync_ent_postA L RNG st LB m mF SP lo SB F J0 jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
    { eexists. unfold isync_ent_postA. repeat (apply conj; [eassumption|]). eassumption. }
    destruct POST as (J0 & POST).
    exact (isync_ent_tlB L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV SVP RPVS RS SVS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' SVF mF MI FP F64 ABK FIN1 FIN2 HA' j0 j1 j2 jk AF1 AF2 DJ ST FKA GRA DFB DPF DSF FB N8 RFR ESVF SVB' RFS' SVSB FSB FSV N14 N897 SVPb SVSb DSP DSS HN14 HN897 ESVP ESVS FAB MU2 WM2 SBL FRS FRC SHC CAI CPV CS0 CBT GOT SHV UAR UGOT CSV SZP SZS PVR SR RD RD0 RD1 RD2 RD3 RD4 AGM2 GR2 ESF AGT FKT HAf RTf SZf GRT J0 POST).
  Qed.

  (*               (speed edition): the second Qed cut. The frame / shadow set-up after the call (isync_ent_mdC) and
     the post-call stores up to the final memory (isync_ent_mdD) are lemmas over the proof context at their cuts
     (the old proof text unchanged inside) *)
  Lemma isync_ent_mdD : forall (L : ABase.alayout)
      (RNG : footprint)
      (st : AsanCtrl.astate)
      (LB : list ablock)
      (m : mem)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (Q : machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP lo pv S len bits zah zfh mode : Z)
      (bp bs : ablock)
      (HA : AHEAPa L RNG st LB m)
      (LKB : lb_ablk LB)
      (SMF : FrameOccA.sm_free L LB 0)
      (m1 : mem)
      (RT : RtCellsA.rt_cellsA m)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4352 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SPH : SP <= 2 ^ 47)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 4352)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (RFK : AFake_iface.afake_rng L RNG)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : id (0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47))
      (PVA : id (id (pv + 112 <= lo \/ SP <= pv)))
      (S0 : 0 < S)
      (S16 : S mod 16 = 0)
      (SM : id (0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      (SST : id (id (S + 7176 <= lo \/ SP <= S)))
      (APS : id (id (pv + 112 <= S \/ S + 7176 <= pv)))
      (BPI : In bp LB)
      (BP1 : ABase.ab_addr bp <= pv)
      (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp)
      (BSI : In bs LB)
      (BS1 : ABase.ab_addr bs <= S)
      (BS2 : S + 7176 <= ABase.ab_addr bs + ABase.ab_size bs)
      (ZA : 0 < zah < 2 ^ 64)
      (ZF : 0 < zfh < 2 ^ 64)
      (MR : 16180 <= mode <= 16211)
      (LR : 0 <= len < 2 ^ 32)
      (BR : 0 <= bits < 64)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 7176)
      (SVS : Z)
      (RSS : rng RNG SVS 897)
      (K1 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len <> 0 \/ 8 <= bits -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (pv + 8)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m' (seg_rom psegs))))
      (K2 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len = 0 -> bits < 8 -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (-5)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x61c))) fc None m' (seg_rom psegs))))
      (RT0 : id (RtCellsA.rt_cellsA m))
      (ALo : 140735332483072 <= ATOP)
      (SHB0 : shbase_ok Segs6a.s6a_segs m)
      (UAR0 : uar_on Segs6a.s6a_segs m)
      (ST0 : stk psegs m lo SP)
      (SZ0 : stk_shz0 psegs m SP 4352)
      (LO0 : 0 <= lo)
      (junk junk0 : list byte)
      (MU : munch [(SP + -256, SP)] m m1)
      (WM : wmono psegs m m1)
      (SB : Z)
      (SBc : id (id (SB = SP - 224 \/ SB = SP - 240)))
      (SB32 : SB mod 32 = 0)
      (HA1 : AHEAPa L RNG st LB m1)
      (FK1 : FrameA.fk_keep LB m m1)
      (G1 : forall x : word, m x <> None -> m1 x <> None)
      (J : list byte)
      (F : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (m' : mem)
      (AGO : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) m1 m')
      (FKK : FrameA.fk_keep LB m1 m')
      (GR : forall x : word, m1 x <> None -> m' x <> None)
      (SZ' : stk_shz0 psegs m' SB FrameA.SM_STK)
      (MI : mem_inv psegs m')
      (FP : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ABase.ablk F (F + 64))
      (FIN1 : ABase.al_fake L <= F)
      (FIN2 : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ)
      (HA' : AHEAPa L RNG st (FKB0 F :: LB) m')
      (j0 j1 j2 : word)
      (jk : list byte)
      (FRC : rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz (fflag L 0 F))])
      (AF1 : ABase.AIMG_HI <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (DJ : forall x : Z, 0 <= x < AddrA.img_hi \/ SB <= x < SP -> ~ MemRel.in_franges (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) x)
      (GOT : id (rw_cells psegs m' AddrA.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (wz AddrA.d___asan_shadow_memory_dynamic_address)]))
      (SHV : id (rw_cells psegs m' AddrA.d___asan_shadow_memory_dynamic_address [C8 (wz SHB)]))
      (UAR : id (rw_cells psegs m' AddrA.d___asan_option_detect_stack_use_after_return [C4 (wz 1)]))
      (UGOT : id (rw_cells psegs m' AddrA.a__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_9 [C8 (wz AddrA.d___asan_option_detect_stack_use_after_return)]))
      (FRS : rw_cells psegs m' SB [CB 120 J])
      (CSV : id (rw_cells psegs m' (SP + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]))
      (ST : stk psegs m' lo (SP + -256))
      (FKA : FrameA.fk_keep LB m m')
      (GRA : forall x : word, m x <> None -> m' x <> None)
      (CAI : id (rw_cells psegs m' (pv + 8) [C4 (wz len)]))
      (CPV : id (rw_cells psegs m' (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)]))
      (CS0 : id (rw_cells psegs m' S [C8 (wz pv); C4 (wz mode)]))
      (CBT : id (rw_cells psegs m' (S + 104) [C4 (wz bits)]))
      (SZP : id (u8ro psegs m' SVP (repeat (Z_to_bv 8 0) 14)))
      (SZS : id (u8ro psegs m' SVS (repeat (Z_to_bv 8 0) 897)))
      (DFB : forall b : ablock, In b LB -> ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
      (DPF : id (id (F + 64 <= pv \/ pv + 112 <= F)))
      (DSF : id (id (F + 64 <= S \/ S + 7176 <= F)))
      (FB : AddrA.img_hi <= F /\ 0 <= 64 /\ F + 64 <= ATOP)
      (N8 : nshz F 64 = 8%nat)
      (SVF : Z)
      (SHC : rw_cells psegs m' SVF [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)])
      (RFR : rng RNG F 64)
      (ESVF : id (SVF = (Z.shiftr F 3) + SHB))
      (SVB' : 2147450880 <= SVF /\ SVF + 8 <= 17594333495296)
      (RFS' : rng RNG SVF 8)
      (SVSB : SVF + 8 <= SB)
      (FSB : F + 64 <= SB)
      (FSV : F + 64 <= SVF \/ SVF + 8 <= F)
      (N14 : nshz pv 112 = 14%nat)
      (N897 : nshz S 7176 = 897%nat)
      (SVPb : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SVSb : 2147450880 <= SVS /\ SVS + 897 <= 17594333495296)
      (DSP : id (SVF + 8 <= SVP \/ SVP + 14 <= SVF))
      (DSS : id (SVF + 8 <= SVS \/ SVS + 897 <= SVF))
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897)
      (ESVP : id (SVP = (Z.shiftr pv 3) + 2147450880))
      (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880))
      (FAB : id (AddrA.img_hi <= F /\ F + 64 <= 2147446784 \/ 17594333495296 <= F /\ F + 64 <= ATOP))
      (MU2 : munch [(SB, SB + 120); (F, F + 64); (SVF, SVF + 8)] m' m')
      (WM2 : wmono psegs m' m')
      (SBL : SP - 240 <= SB <= SP - 224),
    evtF psegs RNG Q (MS (mkR (wz (addr! (AddrA.f_inflateSync + 0x70))) (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) y11 y12 y13 y14 y15 y16 y17 (wz pv) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x70))) fc None m' (seg_rom psegs)).
  Proof.
    intros L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV SVP RPVS RS SVS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' MI FP F64 ABK FIN1 FIN2 HA' j0 j1 j2 jk FRC AF1 AF2 DJ GOT SHV UAR UGOT FRS CSV ST FKA GRA CAI CPV CS0 CBT SZP SZS DFB DPF DSF FB N8 SVF SHC RFR ESVF SVB' RFS' SVSB FSB FSV N14 N897 SVPb SVSb DSP DSS HN14 HN897 ESVP ESVS FAB MU2 WM2 SBL.
    (* mv s10,a0 ; bnez a0 (taken: a fresh frame) *)
    zstep. zstep. brF_t K0. clear K0.
    (* sd s10,112(s1) (the frame's address, spilled) ; lui ; auipc ; auipc ; srl s11,s10,3 ; li a4,-13 ; addw ; add ;
       add ; sd a1,0(s10) ; sd a2,8(s10) ; sd a3,16(s10) (the frame's header) ; li a1,4 ; add s11,s11,s7 *)
    zstep. do 8 zstep. do 3 zstep. zstep. zstep.
    replace (Z.shiftr F 3 + SHB) with SVF by (unfold id in ESVF; exact ESVF).
    (* sb a1,4(s11) (04) ; sb a4,5..7(s11) (f3) ; li a1,-15 ; sb a1,0..3(s11) (f1): the frame's shadow *)
    do 4 (zstep; try (rewrite ShadowKitA.le1_Z; mem_after_store)). zstep.
    do 4 (zstep; try (rewrite ShadowKitA.le1_Z; mem_after_store)).
    (* the hidden facts, carried across the three ranges *)
    unhide CAI. unhide CPV. unhide CS0. unhide CBT. unhide SZP. unhide SZS. unhide GOT. unhide SHV. unhide UAR.
    unhide UGOT. unhide CSV.
    unhide PVM. unhide SM. unhide PVA. unhide SST. unhide APS. unhide DPF. unhide DSF. unhide DSP. unhide DSS. unhide SBc.
    unhide FAB.
    Local Ltac outW := intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
                       cbn [outside]; repeat split; try exact I.
    eapply rw_cells_munch in CAI; [| exact MU2| outW; clear - Hx PVM PVA DPF SVB' LOS SBc; lia].
    eapply rw_cells_munch in CPV; [| exact MU2| outW; clear - Hx PVM PVA DPF SVB' LOS SBc; lia].
    eapply rw_cells_munch in CS0; [| exact MU2| outW; clear - Hx SM SST DSF SVB' LOS SBc; lia].
    eapply rw_cells_munch in CBT; [| exact MU2| outW; clear - Hx SM SST DSF SVB' LOS SBc; lia].
    eapply rw_cells_munch in GOT; [| exact MU2| outW; clear - Hx FAB SVB' LOH LOS SBc; lia].
    eapply rw_cells_munch in SHV; [| exact MU2| outW; clear - Hx FAB SVB' LOH LOS SBc; lia].
    eapply rw_cells_munch in UAR; [| exact MU2| outW; clear - Hx FAB SVB' LOH LOS SBc; lia].
    eapply rw_cells_munch in UGOT; [| exact MU2| outW; clear - Hx FAB SVB' LOH LOS SBc; lia].
    eapply rw_cells_munch in CSV; [| exact MU2| outW; clear - Hx FAB SVB' LOH LOS LOA SBc; lia].
    unfold u8ro in SZP, SZS.
    eapply bytes_at_munch in SZP; [| exact MU2|]; [|
      intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
      clear - Hi SVPb LOH LOS SBc FAB DSP; lia].
    eapply bytes_at_munch in SZS; [| exact MU2|]; [|
      intros i Hi; rewrite repeat_length in Hi; cbn [outside]; repeat split; try exact I;
      clear - Hi SVSb LOH LOS SBc FAB DSS; lia].
    lazymatch type of SZP with bytes_at ?sg ?mm ?A ?l => change (u8ro sg mm A l) in SZP end.
    lazymatch type of SZS with bytes_at ?sg ?mm ?A ?l => change (u8ro sg mm A l) in SZS end.
    hide PVM. hide SM. hide PVA. hide SST. hide APS. hide DPF. hide DSF. hide DSP. hide DSS. hide SBc. hide FAB.
    assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unfold id in PVM; clear - PV0 PVM; lia).
    assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (unfold id in SM; clear - S0 SM; lia).
    unfold SHB.
    (* li a2,-2 ; beqz s2 (the stream is not NULL) *)
    zstep. zstep. brF_f KZ. clear KZ.
    (* add a1,s2,64 ; srl a7,a1,3 ; add a7,a7,s7 ; lbu a3,0(a7) (shadow(pv + 64)) ; bnez ; ld a3,0(a1) zalloc ; beqz *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep.
    brF_f KZ. clear KZ.
    (* add s3,s2,72 ; srl s4 ; add s4 ; lbu (shadow(pv + 72)) ; bnez ; ld a3,0(s3) zfree ; beqz *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep.
    brF_f KZ. clear KZ.
    (* add a3,s2,56 ; srl a5 ; add a5 ; lbu a4 (shadow(pv + 56)) ; bnez ; ld a4,0(a3) state ; beqz *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep.
    brF_f KZ. clear KZ.
    (* srl a6,a4,3 ; add a6 ; lbu a6 (shadow(S)) ; bnez ; ld a6,0(a4) state->strm ; bne a6,s2 *)
    zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
    sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f KZ. clear KZ.
    (* add a4,a4,8 ; srl ; add ; lb (shadow(S + 8)) ; bnez ; lw a4,0(a4) mode ; lui ; add t0 ; addw ; li a6,31 ; bltu *)
    zstep. zstep. zstep.
    assert (E8 : Z.shiftr (S + 8) 3 + 2147450880 = SVS + 1).
    { unfold id in ESVS. rewrite ESVS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - S0 S16. Z.div_mod_to_equations. lia. }
    rewrite E8. clear E8.
    sh_rd SZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite (mode_chk mode) by lia. brF_f KZ. clear KZ.
    (* lbu a2,0(a5) (shadow(pv + 56) again) ; bnez ; add a2,s2,8 ; srl t1 ; add t1 ; lb a3,0(t1) (shadow(pv + 8)) ;
       ld s5,56(s2) ; bnez ; lw a3,0(a2) avail_in ; bnez a3 *)
    zstep. zstep. if_false. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep.
    rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false. zstep. zstep.
    (* no store from here on: the post, at the final memory mF *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) => rename mf into mF end.
    exact (isync_ent_tlA L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV SVP RPVS RS SVS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' SVF mF MI FP F64 ABK FIN1 FIN2 HA' j0 j1 j2 jk AF1 AF2 DJ ST FKA GRA DFB DPF DSF FB N8 RFR ESVF SVB' RFS' SVSB FSB FSV N14 N897 SVPb SVSb DSP DSS HN14 HN897 ESVP ESVS FAB MU2 WM2 SBL FRS FRC SHC CAI CPV CS0 CBT GOT SHV UAR UGOT CSV SZP SZS PVR SR RD RD0 RD1 RD2 RD3 RD4).
  Qed.

  Lemma isync_ent_mdC : forall (L : ABase.alayout)
      (RNG : footprint)
      (st : AsanCtrl.astate)
      (LB : list ablock)
      (m : mem)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (Q : machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SP lo pv S len bits zah zfh mode : Z)
      (bp bs : ablock)
      (HA : AHEAPa L RNG st LB m)
      (LKB : lb_ablk LB)
      (SMF : FrameOccA.sm_free L LB 0)
      (m1 : mem)
      (RT : RtCellsA.rt_cellsA m)
      (LOA : ATOP + 4096 <= lo)
      (LOH : 17594333495296 <= lo)
      (LOS : lo + 4352 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SPH : SP <= 2 ^ 47)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 4352)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo))
      (RFK : AFake_iface.afake_rng L RNG)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47)
      (PVA : pv + 112 <= lo \/ SP <= pv)
      (S0 : 0 < S)
      (S16 : S mod 16 = 0)
      (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47)
      (SST : S + 7176 <= lo \/ SP <= S)
      (APS : pv + 112 <= S \/ S + 7176 <= pv)
      (BPI : In bp LB)
      (BP1 : ABase.ab_addr bp <= pv)
      (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp)
      (BSI : In bs LB)
      (BS1 : ABase.ab_addr bs <= S)
      (BS2 : S + 7176 <= ABase.ab_addr bs + ABase.ab_size bs)
      (ZA : 0 < zah < 2 ^ 64)
      (ZF : 0 < zfh < 2 ^ 64)
      (MR : 16180 <= mode <= 16211)
      (LR : 0 <= len < 2 ^ 32)
      (BR : 0 <= bits < 64)
      (RPV : rng RNG pv 112)
      (RPVS : rng RNG (shadow_of pv) 14)
      (RS : rng RNG S 7176)
      (RSS : rng RNG (shadow_of S) 897)
      (K1 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len <> 0 \/ 8 <= bits -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (pv + 8)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m' (seg_rom psegs))))
      (K2 : id (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word), isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> len = 0 -> bits < 8 -> Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (-5)) y12 y13 y14 y15 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F) (wz ((Z.shiftr F 3) + 2147450880)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x61c))) fc None m' (seg_rom psegs))))
      (RT0 : id (RtCellsA.rt_cellsA m))
      (ALo : 140735332483072 <= ATOP)
      (SHB0 : shbase_ok Segs6a.s6a_segs m)
      (UAR0 : uar_on Segs6a.s6a_segs m)
      (ST0 : stk psegs m lo SP)
      (SZ0 : stk_shz0 psegs m SP 4352)
      (LO0 : 0 <= lo)
      (junk junk0 : list byte)
      (MU : munch [(SP + -256, SP)] m m1)
      (WM : wmono psegs m m1)
      (SB : Z)
      (SBc : SB = SP - 224 \/ SB = SP - 240)
      (SB32 : SB mod 32 = 0)
      (HA1 : AHEAPa L RNG st LB m1)
      (FK1 : FrameA.fk_keep LB m m1)
      (G1 : forall x : word, m x <> None -> m1 x <> None)
      (J : list byte)
      (F : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (m' : mem)
      (AGO : MemRel.agree_out (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) m1 m')
      (FKK : FrameA.fk_keep LB m1 m')
      (GR : forall x : word, m1 x <> None -> m' x <> None)
      (SZ' : stk_shz0 psegs m' SB FrameA.SM_STK)
      (MI : mem_inv psegs m')
      (FP : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ABase.ablk F (F + AFake_iface.fk_fsize 0))
      (FIN1 : ABase.al_fake L <= F)
      (FIN2 : F + AFake_iface.fk_fsize 0 <= ABase.al_fake L + AFake_iface.FAKESZ)
      (HA' : AHEAPa L RNG st (FKB0 F :: LB) m')
      (SZF : shz0 psegs m' F (AFake_iface.fk_fsize 0))
      (SWF : shw psegs m' F (AFake_iface.fk_fsize 0))
      (j0 j1 j2 : word)
      (jk : list byte)
      (FRC : rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (AFake_iface.fk_fsize 0 - 32)) jk; C8 (wz (fflag L 0 F))])
      (AF1 : ABase.AIMG_HI <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (DJ : forall x : Z, 0 <= x < AddrA.img_hi \/ SB <= x < SP -> ~ MemRel.in_franges (FrameA.fake_out L ++ stk_out SB FrameA.SM_STK) x)
      (GOT : rw_cells psegs m' AddrA.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (wz AddrA.d___asan_shadow_memory_dynamic_address)])
      (SHV : rw_cells psegs m' AddrA.d___asan_shadow_memory_dynamic_address [C8 (wz SHB)])
      (UAR : rw_cells psegs m' AddrA.d___asan_option_detect_stack_use_after_return [C4 (wz 1)])
      (UGOT : rw_cells psegs m' AddrA.a__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_9 [C8 (wz AddrA.d___asan_option_detect_stack_use_after_return)])
      (FRS : rw_cells psegs m' SB [CB 120 J])
      (FR0 : rw_cells psegs m' (SP + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      (ST : stk psegs m' lo (SP + -256))
      (FKA : FrameA.fk_keep LB m m')
      (GRA : forall x : word, m x <> None -> m' x <> None)
      (CAI : rw_cells psegs m' (pv + 8) [C4 (wz len)])
      (CPV : rw_cells psegs m' (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)])
      (CS0 : rw_cells psegs m' S [C8 (wz pv); C4 (wz mode)])
      (CBT : rw_cells psegs m' (S + 104) [C4 (wz bits)])
      (SZP : shz0 psegs m' pv 112)
      (SZS : shz0 psegs m' S 7176)
      (DFB : forall b : ablock, In b LB -> ABase.ab_addr b + ABase.ab_size b <= F \/ F + 64 <= ABase.ab_addr b)
      (DPF : F + 64 <= pv \/ pv + 112 <= F)
      (DSF : F + 64 <= S \/ S + 7176 <= F),
    evtF psegs RNG Q (MS (mkR (wz (addr! (AddrA.f_inflateSync + 0x70))) (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) y11 y12 y13 y14 y15 y16 y17 (wz pv) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 y28 y29 y30 y31) FR (wz (addr! (AddrA.f_inflateSync + 0x70))) fc None m' (seg_rom psegs)).
  Proof.
    intros L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV RPVS RS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' MI FP F64 ABK FIN1 FIN2 HA' SZF SWF j0 j1 j2 jk FRC AF1 AF2 DJ GOT SHV UAR UGOT FRS FR0 ST FKA GRA CAI CPV CS0 CBT SZP SZS DFB DPF DSF.
    (* the fresh frame F (64 bytes, class 0) and its 8 shadow bytes, as writable cells *)
    (*     (r2): the disjunctions are hidden from the arithmetic below; an assert that needs one unhides it locally *)
    hide PVA. hide SST. hide APS. hide DPF. hide DSF. hide SBc.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in SZF, SWF, FRC, FIN2, ABK.
    change (2 ^ (6 + 0)) with 64 in SZF, SWF, FRC, FIN2, ABK. change (Z.to_nat (64 - 32)) with 32%nat in FRC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m' _ HA' (or_introl eq_refl))
      as FB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FB. change (2 ^ (6 + 0)) with 64 in FB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FB.
    assert (N8 : nshz F 64 = 8%nat)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    assert (SHC : rw_cells psegs m' (Z.shiftr F 3 + SHB) (repeat (C1 (Z_to_bv 8 0)) 8)).
    { unfold shz0, u8ro in SZF. unfold shw in SWF. rewrite N8 in SZF, SWF. unfold shadow_of in SZF, SWF.
      split; [split|].
      - cbn. repeat split.
      - exact SZF.
      - exact SWF. }
    cbn [repeat] in SHC. clear SZF SWF.
    (* the frame lies above the image and below the stack; its shadow below HighMem *)
    assert (SVB : 2147450880 <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + 8 <= 17594333495296)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK;
          rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    (* the frame and its shadow in the footprint, inside the fake region's (afake_rng) *)
    assert (RFR : rng RNG F 64).
    { destruct RFK as (RF1 & _ & _). eapply rng_sub; [exact RF1| lia| lia]. }
    assert (RFS : rng RNG (Z.shiftr F 3 + 2147450880) 8).
    { destruct RFK as (_ & RF2 & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RF2.
      eapply rng_sub; [exact RF2| |];
        clear_nonarith; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* the frame's shadow address as an atom SVF (the cells' base, then s11's value), with its bounds for the kit *)
    set (SVF := Z.shiftr F 3 + SHB) in *.
    assert (ESVF : id (SVF = Z.shiftr F 3 + SHB)) by reflexivity. clearbody SVF.
    assert (SVB' : 2147450880 <= SVF /\ SVF + 8 <= 17594333495296) by (unfold id in ESVF; rewrite ESVF; unfold SHB; exact SVB).
    assert (RFS' : rng RNG SVF 8) by (unfold id in ESVF; rewrite ESVF; unfold SHB; exact RFS).
    clear SVB RFS.
    assert (SVSB : SVF + 8 <= SB) by (unhide SBc; lia).
    assert (FSB : F + 64 <= SB) by (unhide SBc; lia).
    assert (FSV : F + 64 <= SVF \/ SVF + 8 <= F)
      by (unfold id in ESVF; rewrite ESVF; unfold SHB;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK;
          rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    (* the stream's shadows as atoms SVP / SVS (u8ro, so the kit carries them), apart from the frame's shadow *)
    assert (N14 : nshz pv 112 = 14%nat)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    assert (N897 : nshz S 7176 = 897%nat)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    unfold shz0 in SZP, SZS. rewrite N14 in SZP. rewrite N897 in SZS.
    unfold shadow_of, SHB in SZP, SZS, RPVS, RSS.
    change (Z.of_nat (nshz pv 112)) with (Z.of_nat 14) in RPVS.
    assert (SVPb : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    assert (SVSb : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia).
    assert (DSP : SVF + 8 <= Z.shiftr pv 3 + 2147450880 \/ Z.shiftr pv 3 + 2147450880 + 14 <= SVF)
      by (unhide DPF; unfold id in ESVF; rewrite ESVF; unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear_nonarith; Z.div_mod_to_equations; lia).
    assert (DSS : SVF + 8 <= Z.shiftr S 3 + 2147450880 \/ Z.shiftr S 3 + 2147450880 + 897 <= SVF)
      by (unhide DSF; unfold id in ESVF; rewrite ESVF; unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear_nonarith; Z.div_mod_to_equations; lia).
    assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    assert (FAB : (AddrA.img_hi <= F /\ F + 64 <= 2147446784) \/ (17594333495296 <= F /\ F + 64 <= ATOP))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK; exact ABK).
    (* the post-call stores (the spill, the header, the shadow) touch only these three ranges: every other fact is
       hidden from the kit (its disjointness checks were 10 minutes) and carried after them by one munch *)
    pose proof (munch_refl [(SB, SB + 120); (F, F + 64); (SVF, SVF + 8)] m') as MU2.
    pose proof (wmono_refl psegs m') as WM2.
    hide CAI. hide CPV. hide CS0. hide CBT. hide SZP. hide SZS. hide GOT. hide SHV. hide UAR. hide UGOT.
    lazymatch goal with H : rw_cells _ _ (SP + -104) _ |- _ => rename H into CSV end. hide CSV.
    assert (SBL : SP - 240 <= SB <= SP - 224) by (unhide SBc; clear - SBc; lia).
    hide PVM. hide SM. hide PVA. hide SST. hide APS. hide DPF. hide DSF. hide DSP. hide DSS. hide SBc. hide FAB.
    exact (isync_ent_mdD L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV SVP RPVS RS SVS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' MI FP F64 ABK FIN1 FIN2 HA' j0 j1 j2 jk FRC AF1 AF2 DJ GOT SHV UAR UGOT FRS CSV ST FKA GRA CAI CPV CS0 CBT SZP SZS DFB DPF DSF FB N8 SVF SHC RFR ESVF SVB' RFS' SVSB FSB FSV N14 N897 SVPb SVSb DSP DSS HN14 HN897 ESVP ESVS FAB MU2 WM2 SBL).
  Qed.

  Lemma isync_entryA_ok : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ablock) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (SP lo pv : Z)
      (S len bits zah zfh mode : Z) (bp bs : ablock),
    AHEAPa L RNG st LB m -> EntryKitA.lb_ablk LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
    stk psegs m lo SP -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 4352 <= SP ->
    SP <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    stk_shz0 psegs m SP 4352 ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    (* the stream: the z_stream and the state inside live blocks, apart from the stack *)
    0 < pv -> pv mod 8 = 0 -> amem_rng pv 112 -> (pv + 112 <= lo \/ SP <= pv) ->
    0 < S -> S mod 16 = 0 -> amem_rng S 7176 -> (S + 7176 <= lo \/ SP <= S) -> (pv + 112 <= S \/ S + 7176 <= pv) ->
    In bp LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bp <= pv ->
    pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bp + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bp ->
    In bs LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bs <= S ->
    S + 7176 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bs + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bs ->
    rw_cells psegs m (pv + 8) [C4 (wz len)] -> rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)] ->
    rw_cells psegs m S [C8 (wz pv); C4 (wz mode)] -> rw_cells psegs m (S + 104) [C4 (wz bits)] ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> 16180 <= mode <= 16211 -> 0 <= len < 2 ^ 32 -> 0 <= bits < 64 ->
    shz0 psegs m pv 112 -> shz0 psegs m S 7176 ->
    rng RNG pv 112 -> rng RNG (shadow_of pv) 14 -> rng RNG S 7176 -> rng RNG (shadow_of S) 897 ->
    (* the continuations: + 0x1f0 (avail_in <> 0 or bits >= 8), + 0x61c with a1 = Z_BUF_ERROR. zlib 1.4 (mmap-port
                 , a14.dis        ): s1 = sp = SB, s2 = strm, s3 / s11 = &strm->zfree and its shadow address, s5 = S,
       s8 / s9 = the fake frame F and its shadow address, s10 = the shadow base, a0 = F, a1 = &avail_in, a6 = its shadow
       address; the rest is scratch here (1.3.1: s7 = the shadow base, s10 / s11 = F / its shadow, a2 = the result) *)
    (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word),
       isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
       (len <> 0 \/ 8 <= bits) ->
       Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (pv + 8)) y12 y13 y14 y15
                  (wz (Z.shiftr (pv + 8) 3 + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F)
                  (wz (Z.shiftr F 3 + 2147450880)) (wz 2147450880) (wz (Z.shiftr (pv + 72) 3 + 2147450880)) y28 y29 y30 y31)
             FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x1f0))) fc None m' (seg_rom psegs))) ->
    (forall (m' : mem) (SB F : Z) (J jk : list byte) (y1 y5 y6 y7 y12 y13 y14 y15 y17 y20 y22 y23 y28 y29 y30 y31 : word),
       isync_ent_postA L RNG st LB m m' SP lo SB F J jk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
       len = 0 -> bits < 8 ->
       Q (MS (mkR y1 (wz SB) gp (wz RATP_A) y5 y6 y7 (wz SP) (wz SB) (wz F) (wz (-5)) y12 y13 y14 y15
                  (wz (Z.shiftr (pv + 8) 3 + 2147450880)) y17 (wz pv) (wz (pv + 72)) y20 (wz S) y22 y23 (wz F)
                  (wz (Z.shiftr F 3 + 2147450880)) (wz 2147450880) (wz (Z.shiftr (pv + 72) 3 + 2147450880)) y28 y29 y30 y31)
             FR (Z_to_bv 64 (addr! (AddrA.f_inflateSync + 0x61c))) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR ra (wz SP) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrA.f_inflateSync) fc None m (seg_rom psegs)).
  Proof.
    intros L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SP lo pv S len bits zah zfh mode bp bs HA LKB SMF MI RT ST LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK
      PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 CAI CPV CS0 CBT ZA ZF MR LR BR SZP SZS RPV RPVS RS RSS
      K1 K2.
    hide K1. hide K2. pose proof RT as RT0. hide RT0.
    unfold HIGHMEM_LO in LOH. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
    (* the stream's facts at m, kept from the walk kit until the call is past (then carried by fk_keep) *)
    hide CAI. hide CPV. hide CS0. hide CBT. hide SZP. hide SZS.
    pose proof (@ATOP_lo rc) as ALo.
    pose proof RT as (SHB0 & UAR0 & UGOT & _).
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT, A_UAR in UGOT, UAR.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV, UAR, UGOT.
    (* the stack and its shadow as the call found them, kept from the walk kit (the prologue's stores hit them) *)
    pose proof ST as ST0. change (id (stk psegs m lo SP)) in ST0.
    pose proof SZ as SZ0. change (id (stk_shz0 psegs m SP 4352)) in SZ0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the save area (104 bytes under SP) and the rest of the 256 bytes the prologue may touch below it *)
    carve_frame 104%nat ST. carve_frame 152%nat ST.
    pose proof (munch_refl [(SP + -256, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,sp,-224 ; sd zero,0(sp) ; the 13 saves (ra .. s11 at 216 .. 120) ; add s0,sp,224 ; and sp,sp,-32 ;
       mv s1,sp ; auipc ; auipc ; ld a2 (.got: the flag's address) ; ld a1 (.got: the shadow base's) ; lw a2 (the flag) ;
       ld s7 (SHB) ; mv s2,a0 ; beqz a2 (not taken: the flag is 1) ; li a0,64 ; jal __asan_stack_malloc_0 *)
    (*     (r2): the 13 saves one sentence each (`do 13 zstep` was 12.6 s u) *)
    zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    if_false. zstep. zstep.
    (* SB = (SP - 224) & -32, the call's sp and the spill base s1 *)
    assert (ESB : Z.land ((SP + -224) mod 18446744073709551616) 18446744073709551584 = (SP + -224) / 32 * 32)
      by (rewrite Z.mod_small by lia; apply land_m32; lia).
    assert (ESB' : Z.land (SP + -224) 18446744073709551584 = (SP + -224) / 32 * 32) by (apply land_m32; lia).
    rewrite ?ESB, ?ESB'. clear ESB ESB'.
    assert (SBc : (SP + -224) / 32 * 32 = SP - 224 \/ (SP + -224) / 32 * 32 = SP - 240) by (clear_nonarith; Z.div_mod_to_equations; lia).
    assert (SB32 : ((SP + -224) / 32 * 32) mod 32 = 0) by (clear_nonarith; Z.div_mod_to_equations; lia).
    set (SB := (SP + -224) / 32 * 32) in *. clearbody SB.
    (* the heap after the prologue's stores: they hit the thread stack, a client range (AI_frame) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (HA1 : AHEAPa L RNG st LB mc)
        by (refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m mc [(SP + -256, SP)] HA
                      MU WM _);
            constructor; [|constructor]; cbn [fst snd]; left; left; split; lia) end.
    unfold id in ST0, SZ0.
    (* the prologue's stores hit the stack only: every live block and fake shadow kept, and the memory only grew *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (FK1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m mc);
      [ intros a Ha Hk; change (Z_to_bv 64 a) with (wa a); apply MU; rewrite wa_unsigned by lia; cbn [outside];
        split; [| exact I];
        destruct Hk as [(b & Hb & Hb1) | (a' & (cls & A & n & Hin & Ha') & ->)];
        [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m b HA Hb)
            as (Bb1 & _ & Bb2); lia
        | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m _ HA Hin)
            as (Bb1 & _ & Bb2);
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
            in Bb1, Bb2;
          unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear_nonarith; Z.div_mod_to_equations; lia ]
      | ];
      assert (G1 : forall x : word, m x <> None -> mc x <> None);
      [ intros x Hx; pose proof (bv_unsigned_in_range 64 x) as Hu; unfold bv_modulus in Hu;
        change (2 ^ Z.of_N 64) with (2 ^ 64) in Hu;
        destruct (Z_lt_le_dec (bv_unsigned x) (SP + -256)) as [Hl|Hl];
        [ rewrite (MU x); [exact Hx| cbn [outside]; split; [lia| exact I]] |];
        destruct (Z_lt_le_dec (bv_unsigned x) SP) as [Hl2|Hl2];
        [| rewrite (MU x); [exact Hx| cbn [outside]; split; [lia| exact I]] ];
        destruct (Z_lt_le_dec (bv_unsigned x) (SP + -104)) as [Hl3|Hl3];
        [ lazymatch goal with H : rw_cells _ _ (SP + -256) _ |- _ =>
            apply (rw_cells_someE _ (SP + -256) _ H); [lia| cbn; lia| cbn; lia] end
        | lazymatch goal with H : rw_cells _ _ (SP + -104) _ |- _ =>
            apply (rw_cells_someE _ (SP + -104) _ H); [lia| cbn; lia| cbn; lia] end ]
      | ]
    end.
    (* the spill area [SB, SB + 120), cut out of the prologue's lower bytes (the call's window may reach below SB) *)
    lazymatch goal with H : rw_cells _ _ (SP + -256) _ |- _ => destruct (g256_sbE _ SP SB _ _ H SBc) as (J & FRS) end.
    (* __asan_stack_malloc_0(64) through FrameOccA's contract: the class has a free slot, so a fresh frame *)
    eapply evtF_cut.
    { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      eapply (HSM0 L RNG st LB mc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc 64 lo) end;
        rewrite ?unsigned_lit by lia.
      - left; reflexivity.
      - exact HA1.
      - unfold uar_on, A_UAR. change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. exact UAR.
      - unfold shbase_ok, A_SHGOT, A_SHVAR. change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
        split; [exact GOT| exact SHV].
      - change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. exact MI.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK. lia.
      - lia.
      - (* the window's shadow: a sub-window of the statement's, off the prologue's stores *)
        unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK.
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
        assert (W0 : shz0 psegs m (SB - 4096) 4096).
        { apply (shz0_sub psegs m (SP - 4352) 4352); [lia| lia| lia| lia| lia| exact SZ0]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W0| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        clear_nonarith. unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        Z.div_mod_to_equations. lia.
      - (* the window is mapped: off the prologue's 256 bytes it is m's (stk), on them the cells hold bytes *)
        intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK in Hx.
        destruct (Z_lt_le_dec (bv_unsigned x) (SP + -256)) as [Hl|Hl].
        + rewrite (MU x) by (cbn [outside]; split; [lia| exact I]).
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.mapped_of_stkA m lo SP (SB - 4096) 4096 ST0
                   ltac:(lia) ltac:(lia) ltac:(lia) x ltac:(lia)).
        + lazymatch goal with H : rw_cells _ _ (SP + -256) _ |- _ =>
            apply (rw_cells_someE _ (SP + -256) _ H); [lia| cbn; lia| cbn; lia] end.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - reflexivity.
      - reflexivity.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK. lia.
      - exact RLO.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)
      with (seg_rom psegs).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ', MI', SZF, SWF, FRC.
    (* what the call left alone: the image cells and the prologue's 256 bytes, outside its footprint *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB _ HA1)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    lazymatch goal with H : rw_cells _ _ (SP + -256) _ |- _ => clear H end.
    assert (DJ : forall x, (0 <= x < AddrA.img_hi \/ SB <= x < SP) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
                   stk_out SB OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) x).
    { intros x Hx. clear_nonarith.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in FRS; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    lazymatch goal with H : rw_cells _ _ (SP + -104) _ |- _ =>
      eapply rw_cells_agree in H; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia] end.
    (* the stack below the spill area: still mapped, it only grew *)
    assert (ST' : stk psegs m' lo (SP + -256)).
    { destruct ST as (S0' & S1' & S2'). split; [exact S0'|]. split; [exact S1'|]. intros a Ha.
      destruct (S2' a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    clear ST. rename ST' into ST. clear MI. rename MI' into MI.
    (* the stream's facts at m', through the live blocks they lie in (fk_keep; a heap block's shadow from AI_block) *)
    assert (FKA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m')
      by (intros a Ha Hk; rewrite (FKK a Ha Hk); apply FK1; assumption).
    assert (GRA : forall x : word, m x <> None -> m' x <> None) by (intros x Hx; apply GR, G1, Hx).
    unhide CAI. unhide CPV. unhide CS0. unhide CBT. unhide SZP. unhide SZS.
    assert (CAI' : rw_cells psegs m' (pv + 8) [C4 (wz len)])
      by (apply (rw_cells_keepE LB m m' _ _ CAI FKA GRA); intros i Hi; cbn in Hi; exists bp; split; [exact BPI| lia]).
    assert (CPV' : rw_cells psegs m' (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)])
      by (apply (rw_cells_keepE LB m m' _ _ CPV FKA GRA); intros i Hi; cbn in Hi; exists bp; split; [exact BPI| lia]).
    assert (CS0' : rw_cells psegs m' S [C8 (wz pv); C4 (wz mode)])
      by (apply (rw_cells_keepE LB m m' _ _ CS0 FKA GRA); intros i Hi; cbn in Hi; exists bs; split; [exact BSI| lia]).
    assert (CBT' : rw_cells psegs m' (S + 104) [C4 (wz bits)])
      by (apply (rw_cells_keepE LB m m' _ _ CBT FKA GRA); intros i Hi; cbn in Hi; exists bs; split; [exact BSI| lia]).
    assert (SZP' : shz0 psegs m' pv 112)
      by (apply (shz0_blkE L RNG st LB m m' F pv 112 bp HA' FKA BPI BP1 BP2);
          [lia| lia| lia| exact PV8| reflexivity| exact SZP]).
    assert (SZS' : shz0 psegs m' S 7176)
      by (apply (shz0_blkE L RNG st LB m m' F S 7176 bs HA' FKA BSI BS1 BS2);
          [lia| lia| lia| clear_nonarith; Z.div_mod_to_equations; lia| reflexivity| exact SZS]).
    clear CAI CPV CS0 CBT SZP SZS.
    rename CAI' into CAI, CPV' into CPV, CS0' into CS0, CBT' into CBT, SZP' into SZP, SZS' into SZS.
    (* the fresh frame lies apart from the stream's two blocks *)
    assert (DFB : forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                       + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= F
                                    \/ F + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b).
    { intros b Hb. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA') as ND.
      apply NoDup_cons_iff in ND. destruct ND as [NI _].
      assert (NE : FKB0 F <> b) by (intro E; subst b; contradiction).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA'
                  (or_introl eq_refl) (or_intror Hb) NE) as [D|D];
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in D; change (2 ^ (6 + 0)) with 64 in D; lia. }
    pose proof (DFB bp BPI) as DFP. pose proof (DFB bs BSI) as DFS.
    assert (DPF : F + 64 <= pv \/ pv + 112 <= F) by lia.
    assert (DSF : F + 64 <= S \/ S + 7176 <= F) by lia.
    clear DFP DFS.
    exact (isync_ent_mdC L RNG st LB m FR fc Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SP lo pv S len bits zah zfh mode bp bs HA LKB SMF m1 RT LOA LOH LOS SPT SPH SP16 SZ RLO RIMG RFK PV0 PV8 PVM PVA S0 S16 SM SST APS BPI BP1 BP2 BSI BS1 BS2 ZA ZF MR LR BR RPV RPVS RS RSS K1 K2 RT0 ALo SHB0 UAR0 ST0 SZ0 LO0 junk junk0 MU WM SB SBc SB32 HA1 FK1 G1 J F y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' AGO FKK GR SZ' MI FP F64 ABK FIN1 FIN2 HA' SZF SWF j0 j1 j2 jk FRC AF1 AF2 DJ GOT SHV UAR UGOT FRS FR0 ST FKA GRA CAI CPV CS0 CBT SZP SZS DFB DPF DSF).
  Qed.
End EntA.
