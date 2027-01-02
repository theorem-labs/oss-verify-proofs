(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    ,                                      ;            's route       ; tool bundle
                            TOOLS           port_r4 +            , retarget_r5 +            ): no AUTO / FIXED rewrite;
   the two REVIEW-STR names decided BY CONTENT (PenvA rows) and checked against the r2 AU code: the version string
   "1.4" = AddrAU.d___str__43 (want_inf+0x100 .. +0x104 load it; 11-15 numbered it .str.44), the note format
   "want_inf wb=%d rc=%d\n" = AddrAU.d___str__114 (want_inf+0x11c .. +0x120; 11-15 .str.115). The 11-15 comments' raw
   addresses are rewritten as symbol + offset (want_inf's r2 layout equals 11-15's: BYTECMP l.2173 CARRIES). Nothing
   else changed; the walk builds on r2 as is. *)
(*                             (      ): over                                                                  1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                      (template md5         ), RE-WALKED on the both listing (want_inf, 404 bytes, 101 instructions, B l.92238-     ): ten walks, cut at want_inf's calls, for A_wisiteA's site proof. THE BOTH CODE against ASan's (764 bytes): the fresh z_stream comes from ONE call of new_stream (ASan: dsl_zalloc(V, 112) and three inlined hook stores); the two choice bytes come from TWO CALLS of dsl_u8 (ASan read them inline behind V's shadow checks); the store `*hn = n` is behind a UBSan alignment test of hn as well as its shadow check *)
(* pc-inflate (           the want_inf site, WI_TAIL; r0           ): the walk of want_inf in the footprint form, cut at
   its calls, for A_wisiteA's site proof (A_wisiteS.want_inf_siteA_stmt). want_inf keeps a 64-byte frame at sp - 64:
   [+0 n; +8 s5; +16 s4; +24 s3; +32 s2; +40 s1; +48 s0; +56 ra]; s0 = hn, s2 = V, s5 = the shadow base, s1 = the
   result, s3 = n or wb, s4 = rc (the frame and the register roles are ASan's).
   [wi_enterA]: the prologue, at dsl_hget's entry (V, K_INF, &n);
   [wi_hit0A] / [wi_hitNA]: dsl_hget found the slot: return its pointer, after *hn = n when hn != NULL;
   [wi_missA]: not found: at new_stream's entry (V);
   [wi_nullA]: new_stream refused: return 0;
   [wi_choiceA]: new_stream gave q: the two dsl_u8 calls (base 8 + byte & 7, mode byte mod 5), at inflateInit2_'s
   entry with (q, wb, the version string, 112); dsl_u8's contract (Both/DUA/Sp/dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof, seat s5's walk) is
   applied HERE, at sp - 64, so the lemma's window is V's pc and dsl_u8's 16-byte frame below want_inf's;
   [wi_noteA]: inflateInit2_ returned rc: at dsl_note's entry (V, fmt, wb, rc);
   [wi_rcbadA] / [wi_putA]: rc != Z_OK: return 0; rc = Z_OK: at dsl_hput's entry (V, K_INF, q, wb + 64);
   [wi_put0A] / [wi_putNA]: dsl_hput returned: return q, after *hn = n when hn != NULL.
   ASan's [wi_hooksA] has no twin (new_stream's contract gives the fresh stream's three hook cells). Every lemma that
   starts at a callee's return takes ANY ra (y1): the both contracts do not all promise it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
   (* dsl_u8_specA: the callee's statement (seat s5's walk) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_WI : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_inf.
Definition A_WI_RET_HGET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_inf + 0x48)).     (** ra of want_inf's [jal dsl_hget], want_inf+0x48 *)
Definition A_WI_RET_NEW : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_inf + 0x80)).      (** ra of want_inf's [jal new_stream], want_inf+0x80 *)
Definition A_WI_RET_I2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_inf + 0x118)).      (** ra of want_inf's [jal inflateInit2_], want_inf+0x118 *)
Definition A_WI_RET_NOTE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_inf + 0x134)).    (** ra of want_inf's [jal dsl_note], want_inf+0x134 *)
Definition A_WI_RET_HPUT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_inf + 0x17c)).    (** ra of want_inf's [jal dsl_hput], want_inf+0x17c *)
Definition A_WI_HGET : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hget.
Definition A_WI_NEW : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_new_stream.
Definition A_WI_I2 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateInit2_.
Definition A_WI_NOTE : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note.
Definition A_WI_HPUT : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput.
Definition A_WI_VERSION : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__43.    (** the version string "1.4" (by content: PenvA row; the r2 AU code loads it at want_inf+0x100 .. +0x104) *)
Definition A_WI_FMT : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__114.       (** "want_inf wb=%d rc=%d\n" (by content: PenvA row ZF_want_inf_wb; loaded at want_inf+0x11c .. +0x120) *)
Definition K_INFA : Z := 4.

(** an 8-aligned word has one shadow byte *)
Lemma wi_nshz8 : forall x, 0 <= x -> x mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz x 8 = 1%nat.
Proof.
  intros x H0 H8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((x + 8 - 1) / 8 - x / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

(** want_inf's window-bits choice: base = 8 + (b1 % 8), mode = b2 % 5 (ZArmsGen.iwb_of; U_tr_W.wi_wb's text) *)
Definition wiA_wb (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (P : list byte) : Z :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of (8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val v P mod 8) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v)) P mod 5)).
(** V after the two reads *)
Definition wiA_v2 (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v))).

Lemma wi_land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma wi_lts_small : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2^63)); destruct (Z.ltb_spec0 b (2^63)); lia.
Qed.

Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply IH; [exact H2| lia].
Qed.

Section WantInfA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 vA.
  Hypothesis Hhn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 hn.
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis LOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis FSTK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo).

  (** want_inf's frame at sp - 64, the local n first *)
  Definition wi_frameA (m : word -> option byte) (nloc : word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp + -64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nloc; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

  (** the return to want_inf's caller with a0 = res, every callee-saved register restored from the frame *)
  Definition wi_retA (Q : machine_state -> Prop) (m : word -> option byte) (res : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
      Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz res) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** the epilogue from the common exit want_inf+0x13c: mv a0,s1 ; 7 loads ; add sp,64 ; ret *)
  Local Ltac wi_epi FR ST := do 9 zstep; release_frame FR ST sp; zstep.

  (** [wi_enterA]: the prologue; at dsl_hget's entry with (V, K_INF, &n), the local n zeroed *)
  Lemma wi_enterA : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    (forall (m' : word -> option byte),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 64, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp + -64) ->
       wi_frameA m' (wz 0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A_WI_RET_HGET) (wz (sp + -64)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz K_INFA) (wz (sp + -64))
                  x13 x14 x15 x16 x17 (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz A_WI_HGET) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_WI) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI [GOT SHV] FIMG K.
    unfold zu64 in HvA, Hhn. unfold A_WI, A_WI_RET_HGET, A_WI_HGET, K_INFA, A_SHGOT, A_SHVAR in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* add sp,-64 ; sd ra,s0..s5 ; mv s0,a1 ; mv s2,a0 ; auipc ; ld GOT ; ld shadow base ; sd zero,0(sp) ; li ; mv ; mv ; jal *)
    zstep. carve_frame 64%nat ST. do 7 zstep.
    zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR| split; assumption].
  Qed.

  (** [wi_hit0A]: dsl_hget found the slot (a0 = its pointer pv), hn = NULL: return pv *)
  Lemma wi_hit0A : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv : Z) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn = 0 -> 0 < pv < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> wi_frameA m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    wi_retA Q m pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m pv nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 H0 PV ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, wi_frameA, wi_retA in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz a0 (not taken) ; mv s1,a0 ; beqz s0 (taken) *)
    zstep. brF_f B0. clear B0. zstep. zstep. brF_t B1. clear B1.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_hitNA]: dsl_hget found the slot, hn != NULL: *hn = n (behind UBSan's alignment test of hn and its shadow
      check); return pv *)
  Lemma wi_hitNA : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv : Z) (nloc hv : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn <> 0 -> 0 < pv < 2^64 -> hn mod 8 = 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hv] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> wi_frameA m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (forall (m' : word -> option byte),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hn, hn + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nloc] ->
       wi_retA Q m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m pv nloc hv y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HN PV H8 HS H47 HC HSH RH RHS ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, wi_frameA, wi_retA in *.
    unfold shz0 in HSH. rewrite (wi_nshz8 hn) in HSH by lia.
    unfold shadow_of in HSH, RHS. A_u16.shz_rd HSH 0. rewrite Z.add_0_r in RD.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (land7_mod8 hn ltac:(lia) H8) as L7.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (SHH : Z.shiftr hn 3 + SHB + 1 <= lo)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SHL : 0 <= Z.shiftr hn 3 + SHB)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (not taken) ; mv s1,a0 ; beqz s0 (not taken) ; and a0,s0,7 ; bnez a0 (not taken: hn is 8-aligned) *)
    zstep. brF_f B0. clear B0. zstep. zstep. brF_f B1. clear B1.
    zstep. zstep. brF_f B2. clear B2.
    (* ld s3,0(sp) ; srl ; add ; lbu shadow(hn) ; bnez ; sd s3 ; j *)
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep.
    wi_epi FR ST.
    apply evtF_done. eapply K; [exact MU| exact WM| assumption| assumption| exact ST].
  Qed.

  (** [wi_missA]: dsl_hget found nothing (a0 = 0): at new_stream's entry with (V) *)
  Lemma wi_missA : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A_WI_RET_NEW) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz vA) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_NEW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, A_WI_RET_NEW, A_WI_NEW in *.
    (* beqz a0 (taken) ; mv a0,s2 ; jal new_stream *)
    zstep. brF_t B0. clear B0. zstep. zstep. exact K.
  Qed.

  (** [wi_nullA]: new_stream refused (a0 = 0): return 0 *)
  Lemma wi_nullA : forall (Q : machine_state -> Prop) (m : word -> option byte) (nloc : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> wi_frameA m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    wi_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NEW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m nloc y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_NEW, wi_frameA, wi_retA in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz a0 (taken) ; li s1,0 *)
    zstep. brF_t B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_choiceA]: new_stream gave q: the two dsl_u8 CALLS (the callee's contract, at sp - 64), base = 8 + b1 % 8,
      mode = b2 % 5, wb = iwb_of base mode; at inflateInit2_'s entry with (q, wb, the version string, 112) *)
  Lemma wi_choiceA : forall (Q : machine_state -> Prop) (m : word -> option byte) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (P : list byte) (q : Z)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    0 < q < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v P -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> lo + 80 <= sp ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 80) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    (forall (m' : word -> option byte) (z14 z15 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 16, vA + 24); (sp + -64 - 16, sp + -64)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (wiA_v2 v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp + -64) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A_WI_RET_I2) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz q) (wz (wiA_wb v P)) (wz A_WI_VERSION)
                  (wz 112) z14 z15 y16 y17 (wz vA) (wz (wiA_wb v P)) x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (wz A_WI_I2) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz q) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NEW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m v P q y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           QR V PB MI PRE PLP ST LO80 SEPV SEPP SHB0 SZV SZP RV RP VIM FIMG FV FVS FP FPS K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_NEW, A_WI_RET_I2, A_WI_I2, A_WI_VERSION in *.
    assert (LO' : lo + 16 <= sp + -64) by lia.
    assert (SEPV' : sp + -64 <= vA \/ vA + VSIZE <= sp + -64 - 16) by (unfold VSIZE in SEPV |- *; lia).
    assert (FSTK' : rng RNG lo (sp + -64 - lo)) by (eapply ExecF.rng_sub'; [exact FSTK| lia]).
    pose proof (u8_pre_next vA v P PRE) as PRE1.
    pose proof (u8_val_range v P) as R1. pose proof (u8_val_range (set_pc v (u8_pc v)) P) as R2.
    (* ==== the join at want_inf+0x100: auipc ; add a2 (the version string) ; li a3,112 ; mv a0,s1 ; mv a1,s3 ; jal inflateInit2_ ==== *)
    assert (KK : forall (m3 : word -> option byte) (w1 w10 w11 w12 w13 w14 w15 w19 : word), w19 = wz (wiA_wb v P) ->
      munch [(vA + 16, vA + 24); (sp + -64 - 16, sp + -64)] m m3 -> wmono psegs m m3 -> mem_inv psegs m3 ->
      VAT psegs m3 vA (wiA_v2 v) -> u8ro psegs m3 (mv_prog v) P -> stk psegs m3 lo (sp + -64) ->
      shbase_ok psegs m3 -> shz0 psegs m3 vA VSIZE -> shz psegs m3 (mv_prog v) (mv_prog_len v) ->
      evtF psegs RNG Q
        (MS (mkR w1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) w10 w11 w12 w13 w14 w15 y16 y17
                 (wz vA) w19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (wz (addr! (AddrAU.f_want_inf + 0x100))) fc None m3 (seg_rom psegs))).
    { intros m3 w1 w10 w11 w12 w13 w14 w15 w19 -> MU3 WM3 MI3 V3 PB3 ST3 SHB3 SZV3 SZP3. do 6 zstep. eapply K; eassumption. }
    pose proof (munch_refl [(vA + 16, vA + 24); (sp + -64 - 16, sp + -64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (not taken) ; mv s1,a0 ; mv a0,s2 ; jal dsl_u8 *)
    zstep. brF_f B0. clear B0. zstep. zstep. zstep.
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -64) vA v P lo);
      [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP| exact SHB0
      | exact SZV| exact SZP| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI2.
    (* and s3,a0,7 ; mv a0,s2 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -64) vA (set_pc v (u8_pc v)) P lo);
      [exact V2| exact PB2| exact MI2| exact PRE1| exact ST2| exact LO'| exact LOA| exact SEPV'| exact SEPP| exact PLP| exact SHB2
      | exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
    match goal with H : mem_inv psegs ?mm |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into MI3 end.
    remember (u8_val (set_pc v (u8_pc v)) P) as b2 eqn:EB2.
    (* zext.b a1,a0 ; li a2,205 ; mul ; srl 10 ; sll 2 ; subw ; subw ; zext.b a0: clang's b2 % 5 *)
    do 8 zstep.
    assert (B2R : 0 <= b2 < 256) by exact R2.
    lazymatch goal with |- context [wz (Z.land ?e 255)] =>
      let f := eval pattern b2 in (Z.land e 255) in
      lazymatch f with ?g _ =>
        assert (MD5 : g b2 = b2 mod 5)
          by (apply Z.eqb_eq; apply (checkNA_sound 256 (fun x => g x =? x mod 5)); [vm_compute; reflexivity| lia])
      end
    end.
    cbv beta in MD5. rewrite MD5. clear MD5.
    pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as MR.
    (* s3 = b1 & 7 = b1 mod 8 *)
    rewrite (wi_land7 (u8_val v P)) by lia.
    assert (EWB : wiA_wb v P
                  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (b2 mod 5)))
      by (unfold wiA_wb; rewrite <- EB2; reflexivity).
    pose proof (Z.mod_pos_bound (u8_val v P) 8 ltac:(lia)) as B1R.
    set (md := b2 mod 5) in *. set (b1m := u8_val v P mod 8) in *. clearbody md b1m.
    (* li a1,1 ; blt a1,a0 *)
    zstep. zstep. rewrite (wi_lts_small 1 md) by lia.
    destruct (Z.lt_ge_cases 1 md) as [GT|LE].
    - brF_t B3. clear B3.
      (* li a1,2 ; beq a0,a1 *)
      zstep. zstep.
      destruct (Z.eq_dec md 2) as [E2|N2].
      + brF_t B4. clear B4. (* add s3,s3,24 *) zstep.
        eapply KK; [| exact MU| exact WM| exact MI3| exact V3| exact PB3| exact ST3| exact SHB3| exact SZV3| exact SZP3].
        rewrite EWB, E2. apply f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of. simpl. lia.
      + brF_f B4. clear B4. (* li a1,3 ; bne a0,a1 *) zstep. zstep.
        destruct (Z.eq_dec md 3) as [E3|N3].
        * brF_f B5. clear B5. (* add s3,s3,40 ; j *) zstep. zstep.
          eapply KK; [| exact MU| exact WM| exact MI3| exact V3| exact PB3| exact ST3| exact SHB3| exact SZV3| exact SZP3].
          rewrite EWB, E3. apply f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of. simpl. lia.
        * brF_t B5. clear B5. (* mode 4: li s3,0 ; j *) zstep. zstep.
          assert (E4 : md = 4) by lia.
          eapply KK; [| exact MU| exact WM| exact MI3| exact V3| exact PB3| exact ST3| exact SHB3| exact SZV3| exact SZP3].
          rewrite EWB, E4. reflexivity.
    - brF_f B3. clear B3.
      (* add s3,s3,8 ; beqz a0 *)
      zstep. zstep.
      destruct (Z.eq_dec md 0) as [E0|N0].
      + brF_t B4. clear B4.
        eapply KK; [| exact MU| exact WM| exact MI3| exact V3| exact PB3| exact ST3| exact SHB3| exact SZV3| exact SZP3].
        rewrite EWB, E0. apply f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of. simpl. lia.
      + brF_f B4. clear B4. assert (E1 : md = 1) by lia.
        (* li a1,1 ; bne a0,a1 (not taken) ; neg s3,s3 ; j *)
        zstep. zstep. brF_f B5. clear B5. zstep. zstep.
        eapply KK; [| exact MU| exact WM| exact MI3| exact V3| exact PB3| exact ST3| exact SHB3| exact SZV3| exact SZP3].
        rewrite EWB, E1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.iwb_of. simpl.
        apply Z_to_bv_eqm. Z.div_mod_to_equations. lia.
  Qed.

  (** [wi_noteA]: inflateInit2_ returned r: s4 = r; at dsl_note's entry with (V, fmt, wb, r) *)
  Lemma wi_noteA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z) (r : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A_WI_RET_NOTE) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz A_WI_FMT) (wz wb) r
               y14 y15 y16 y17 (wz vA) (wz wb) r (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_NOTE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) r y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) x20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_I2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q wb r y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold A_WI_RET_I2, A_WI_RET_NOTE, A_WI_NOTE, A_WI_FMT in *.
    (* mv s4,a0 ; auipc ; add a1 ; mv a0,s2 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
    do 7 zstep. exact K.
  Qed.

  (** [wi_rcbadA]: rc != Z_OK: return 0 *)
  Lemma wi_rcbadA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z) (r nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    bv_unsigned r <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> wi_frameA m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    wi_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) r (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NOTE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q wb r nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RN ST FR MI K.
    unfold A_WI_RET_NOTE, wi_frameA, wi_retA in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz s4 (not taken) ; li s1,0 *)
    zstep. brF_f B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_putA]: rc = Z_OK: n = wb + 64; at dsl_hput's entry with (V, K_INF, q, n) *)
  Lemma wi_putA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A_WI_RET_HPUT) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz K_INFA) (wz q) (wz (wb + 64))
               y14 y15 y16 y17 (wz vA) (wz (wb + 64)) (wz 0) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_HPUT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) (wz 0) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NOTE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q wb y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold A_WI_RET_NOTE, A_WI_RET_HPUT, A_WI_HPUT, K_INFA in *.
    (* beqz s4 (taken) ; add s3,64 ; li a1,4 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal dsl_hput *)
    zstep. brF_t B0. clear B0. do 6 zstep. exact K.
  Qed.

  (** [wi_put0A]: dsl_hput returned, hn = NULL: return q *)
  Lemma wi_put0A : forall (Q : machine_state -> Prop) (m : word -> option byte) (q n : Z) (nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word),
    hn = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> wi_frameA m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    wi_retA Q m q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HPUT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q n nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 H0 ST FR MI K.
    unfold A_WI_RET_HPUT, wi_frameA, wi_retA in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz s0 (taken): to the common exit *)
    zstep. brF_t B0. clear B0.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_putNA]: dsl_hput returned, hn != NULL: *hn = n (behind UBSan's alignment test of hn and its shadow check);
      return q *)
  Lemma wi_putNA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q n : Z) (nloc hv : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word),
    hn <> 0 -> hn mod 8 = 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 hv] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m hn 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp + -64) -> wi_frameA m nloc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (forall (m' : word -> option byte),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(hn, hn + 8)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' hn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] ->
       wi_retA Q m' q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HPUT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m q n nloc hv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 HN H8 HS H47 HC HSH RH RHS ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HPUT, wi_frameA, wi_retA in *.
    unfold shz0 in HSH. rewrite (wi_nshz8 hn) in HSH by lia.
    unfold shadow_of in HSH, RHS. A_u16.shz_rd HSH 0. rewrite Z.add_0_r in RD.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (land7_mod8 hn ltac:(lia) H8) as L7.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (SHH : Z.shiftr hn 3 + SHB + 1 <= lo)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SHL : 0 <= Z.shiftr hn 3 + SHB)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz s0 (not taken) ; and a0,s0,7 ; beqz a0 (taken: hn is 8-aligned) ; srl ; add ; lbu shadow(hn) ; bnez ; sd s3 ; j *)
    zstep. brF_f B0. clear B0. zstep. zstep. brF_t B1. clear B1.
    zstep. zstep. zstep. zstep. if_false. zstep. zstep.
    wi_epi FR ST.
    apply evtF_done. eapply K; [exact MU| exact WM| assumption| assumption| exact ST].
  Qed.
End WantInfA.
