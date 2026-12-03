(*                      (api r2         , ASan pin         , lps         ;                         ,              v3 row
   A_wantinfWA):                               = the r2 twin (            same base name, same lemma names) of        
   D17b/DUA/Sp/A_wantinfWA.v (replay-free by grep -c), the walk of the ASan want_inf. Text:           's relabelled base
   relabel/e7 (symbol + offset, the r2 ASan vocabulary) and                              the header, the import of A_u16 at
   its r2 home D17b/DUA/Tr2/A_u16, and the version string's comment. r2 code check (                     , the r2 ASan pin;
                  row asan want_inf RELOC-UB, 764 bytes as 11-15): the five calls return at want_inf+0x48 (dsl_hget),
   +0x7c (dsl_zalloc), +0x218 (inflateInit2_), +0x234 (dsl_note), +0x27c (dsl_hput), as the base names them; the version
   argument (auipc at want_inf+0x200, - 1760) lands on AddrA.d___str__42, whose r2 bytes are "1.4" (11-15: "1.3.1"); the
   note format (auipc at want_inf+0x21c, + 1316) lands on AddrA.d___str__113 = "want_inf wb=%d rc=%d\
" (read in the pin):
   both names are right for r2 as the base has them. 2147450880 is the ASan shadow offset SHB (0x7fff8000), not an image
   address. No proof line changed. *)
(* reloc14 a8e7a2ee311d95b2b7c97ae1bdb66853 *)
(* pc-inflate (           the want_inf site, WI_TAIL; r0           ): the walk of want_inf ([a1115], 764 bytes,
   asanB/A-want_inf.s) on the dsl ASan image in the footprint form, cut at its five calls, for A_wisiteA's site proof
   (A_wisiteS.want_inf_siteA_stmt). want_inf keeps a 64-byte frame at sp - 64: [+0 n; +8 s5; +16 s4; +24 s3; +32 s2;
   +40 s1; +48 s0; +56 ra]; s0 = hn, s2 = V, s5 = the shadow base, s1 = the result, s3 = n or wb, s4 = rc.
   [wi_enterA]: the prologue, at dsl_hget's entry (V, K_INF, &n);
   [wi_hit0A] / [wi_hitNA]: dsl_hget found the slot: return its pointer, after *hn = n when hn != NULL;
   [wi_missA]: not found: at dsl_zalloc's entry (V, 112);
   [wi_nullA]: dsl_zalloc refused: return 0;
   [wi_hooksA]: the fresh z_stream's zalloc / zfree / opaque stores (the hooks masked by fa_ready);
   [wi_choiceA]: the two inlined dsl_u8 choices (base 8 + byte & 7, mode byte mod 5), at inflateInit2_'s entry with
   (q, wb, "1.4", 112);
   [wi_noteA]: inflateInit2_ returned rc: at dsl_note's entry (V, fmt, wb, rc);
   [wi_rcbadA] / [wi_putA]: rc != Z_OK: return 0; rc = Z_OK: at dsl_hput's entry (V, K_INF, q, wb + 64);
   [wi_put0A] / [wi_putNA]: dsl_hput returned: return q, after *hn = n when hn != NULL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.   (* r2: A_u16's home (            ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_WI : Z := AddrA.f_want_inf.
Definition A_WI_RET_HGET : Z := (addr! (AddrA.f_want_inf + 0x48)).     (** ra of want_inf's [jal dsl_hget] *)
Definition A_WI_RET_ZALLOC : Z := (addr! (AddrA.f_want_inf + 0x7c)).   (** ra of want_inf's [jal dsl_zalloc] *)
Definition A_WI_CHOICE : Z := (addr! (AddrA.f_want_inf + 0xf4)).       (** the first inlined dsl_u8, [a1115] *)
Definition A_WI_RET_I2 : Z := (addr! (AddrA.f_want_inf + 0x218)).      (** ra of want_inf's [jal inflateInit2_] *)
Definition A_WI_RET_NOTE : Z := (addr! (AddrA.f_want_inf + 0x234)).    (** ra of want_inf's [jal dsl_note] *)
Definition A_WI_RET_HPUT : Z := (addr! (AddrA.f_want_inf + 0x27c)).    (** ra of want_inf's [jal dsl_hput] *)
Definition A_WI_HGET : Z := AddrA.f_dsl_hget.
Definition A_WI_ZALLOC : Z := AddrA.f_dsl_zalloc.
Definition A_WI_I2 : Z := AddrA.f_inflateInit2_.
Definition A_WI_NOTE : Z := AddrA.f_dsl_note.
Definition A_WI_HPUT : Z := AddrA.f_dsl_hput.
Definition A_WI_VERSION : Z := AddrA.d___str__42.    (** "1.4" (the r2 bytes; 11-15 "1.3.1") *)
Definition A_WI_FMT : Z := AddrA.d___str__113.       (** "want_inf wb=%d rc=%d\n" *)
Definition K_INFA : Z := 4.

(** an 8-aligned word has one shadow byte *)
Lemma wi_nshz8 : forall x, 0 <= x -> x mod 8 = 0 -> nshz x 8 = 1%nat.
Proof.
  intros x H0 H8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((x + 8 - 1) / 8 - x / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

(** want_inf's window-bits choice: base = 8 + (b1 % 8), mode = b2 % 5 (ZArmsGen.iwb_of; U_tr_W.wi_wb's text) *)
Definition wiA_wb (v : vmc) (P : list byte) : Z :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).
(** V after the two reads *)
Definition wiA_v2 (v : vmc) : vmc := set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))).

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
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis FSTK : rng RNG lo (sp - lo).

  (** want_inf's frame at sp - 64, the local n first *)
  Definition wi_frameA (m : word -> option byte) (nloc : word) : Prop :=
    rw_cells psegs m (sp + -64) [C8 nloc; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

  (** the return to want_inf's caller with a0 = res, every callee-saved register restored from the frame *)
  Definition wi_retA (Q : machine_state -> Prop) (m : word -> option byte) (res : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : Prop :=
    stk psegs m lo sp ->
      Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz res) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (ret_pc x1) fc None m (seg_rom psegs)).

  (** the epilogue from the common exit [a1115]: mv a0,s1 ; 7 loads ; add sp,64 ; ret *)
  Local Ltac wi_epi FR ST := do 9 zstep; release_frame FR ST sp; zstep.

  (** [wi_enterA]: the prologue; at dsl_hget's entry with (V, K_INF, &n), the local n zeroed *)
  Lemma wi_enterA : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m -> shbase_ok psegs m ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : word -> option byte),
       munch [(sp - 64, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -64) ->
       wi_frameA m' (wz 0) -> shbase_ok psegs m' ->
       evtF psegs RNG Q
         (MS (mkR (wz A_WI_RET_HGET) (wz (sp + -64)) x3 x4 x5 x6 x7 (wz hn) x9 (wz vA) (wz K_INFA) (wz (sp + -64))
                  x13 x14 x15 x16 x17 (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz A_WI_HGET) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_WI) fc None m (seg_rom psegs)).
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
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn = 0 -> 0 < pv < 2^64 ->
    stk psegs m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegs m ->
    wi_retA Q m pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_HGET) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros Q m pv nloc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 H0 PV ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, wi_frameA, wi_retA in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz a0 (not taken) ; mv s1,a0 ; beqz s0 (taken) *)
    zstep. brF_f B0. clear B0. zstep. zstep. brF_t B1. clear B1.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_hitNA]: dsl_hget found the slot, hn != NULL: *hn = n (behind its shadow check); return pv *)
  Lemma wi_hitNA : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv : Z) (nloc hv : word)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    hn <> 0 -> 0 < pv < 2^64 -> hn mod 8 = 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    rw_cells psegs m hn [C8 hv] -> shz0 psegs m hn 8 ->
    rng RNG hn 8 -> rng RNG (shadow_of hn) 1 ->
    stk psegs m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegs m ->
    (forall (m' : word -> option byte),
       munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' hn [C8 nloc] ->
       wi_retA Q m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_HGET) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz pv) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros Q m pv nloc hv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HN PV H8 HS H47 HC HSH RH RHS ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, wi_frameA, wi_retA in *.
    unfold shz0 in HSH. rewrite (wi_nshz8 hn) in HSH by lia.
    unfold shadow_of in HSH, RHS. A_u16.shz_rd HSH 0. rewrite Z.add_0_r in RD.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (@ATOP_lo rc) as ALO.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (SHH : Z.shiftr hn 3 + SHB + 1 <= lo)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SHL : 0 <= Z.shiftr hn 3 + SHB)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (not taken) ; mv s1,a0 ; beqz s0 (not taken) ; ld s3,0(sp) ; srl ; add ; lbu shadow(hn) ; bnez ; sd s3 ; j *)
    zstep. brF_f B0. clear B0. zstep. zstep. brF_f B1. clear B1.
    zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep.
    wi_epi FR ST.
    apply evtF_done. eapply K; [exact MU| exact WM| assumption| assumption| exact ST].
  Qed.

  (** [wi_missA]: dsl_hget found nothing (a0 = 0): at dsl_zalloc's entry with (V, 112) *)
  Lemma wi_missA : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_ZALLOC) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz vA) (wz 112) y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_ZALLOC) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_HGET) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros Q m y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HGET, A_WI_RET_ZALLOC, A_WI_ZALLOC in *.
    (* beqz a0 (taken) ; li a1,112 ; mv a0,s2 ; jal dsl_zalloc *)
    zstep. brF_t B0. clear B0. zstep. zstep. zstep. exact K.
  Qed.

  (** [wi_nullA]: dsl_zalloc refused (a0 = 0): return 0 *)
  Lemma wi_nullA : forall (Q : machine_state -> Prop) (m : word -> option byte) (nloc : word)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegs m ->
    wi_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_ZALLOC) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros Q m nloc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_ZALLOC, wi_frameA, wi_retA in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz a0 (taken) ; li s1,0 *)
    zstep. brF_t B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_hooksA]: dsl_zalloc gave q: zalloc := fa_ready ? fa_zalloc_hook : 0, zfree likewise, opaque := 0 (each store
      behind its shadow check); at the first inlined dsl_u8 *)
  Lemma wi_hooksA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q : Z) (z64 z24 j64 j72 j80 : list byte)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    0 < q -> q mod 8 = 0 ->
    (AddrA.img_hi <= q /\ q + 112 <= 0x7fff7000) \/ (0x10007fff8000 <= q /\ q + 112 <= ATOP) ->
    rw_cells psegs m q [CB 64 z64; CB 8 j64; CB 8 j72; CB 8 j80; CB 24 z24] -> shz0 psegs m q 112 ->
    rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] -> mem_inv psegs m ->
    rng RNG q 112 -> rng RNG (shadow_of q) 14 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : word -> option byte) (z10 z11 z12 : word),
       munch [(q + 64, q + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' q [CB 64 z64; C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 z24] ->
       evtF psegs RNG Q
         (MS (mkR (wz A_WI_RET_ZALLOC) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) z10 z11 z12 y13 y14 y15 y16 y17
                  (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (wz A_WI_CHOICE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_ZALLOC) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) x9 (wz q) y11 y12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q z64 z24 j64 j72 j80 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           Q0 Q8 QI BLK SZQ FAR MI RQ RQS FIMG K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_ZALLOC, A_WI_CHOICE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (N14 : nshz q 112 = 14%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((q + 112 - 1) / 8 - q / 8 + 1) with 14 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZQ. rewrite N14 in SZQ. unfold shadow_of in SZQ, RQS.
    assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
    (* q's shadow lies in the shadow band, apart from q's 112 bytes *)
    assert (SQB : 0 <= Z.shiftr q 3 + SHB /\ (Z.shiftr q 3 + SHB + 14 <= q \/ q + 112 <= Z.shiftr q 3 + SHB)).
    { rewrite ESHB, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    set (SQ := Z.shiftr q 3 + SHB) in *; assert (ESQ : id (SQ = Z.shiftr q 3 + SHB)) by reflexivity; clearbody SQ.
    pose proof (munch_refl [(q + 64, q + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* beqz a0 (not taken) ; mv s1,a0 ; add a0,64 ; srl ; add ; lbu shadow(q+64) ; bnez *)
    zstep. brF_f B0. clear B0. zstep. zstep. zstep. zstep. vsh q 64 SQ ESQ. A_u16.shz_rd SZQ 8. zstep. zstep. if_false.
    (* auipc ; lbu fa_ready ; auipc ; add ; neg ; and ; add a0,s1,72 ; sd zalloc *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* srl ; add ; lbu shadow(q+72) ; bnez *)
    zstep. zstep. vsh q 72 SQ ESQ. A_u16.shz_rd SZQ 9. zstep. zstep. if_false.
    (* neg ; auipc ; add ; and ; add a0,s1,80 ; sd zfree *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* srl ; add ; lbu shadow(q+80) ; bnez ; sd zero opaque *)
    zstep. zstep. vsh q 80 SQ ESQ. A_u16.shz_rd SZQ 10. zstep. zstep. if_false. zstep.
    eapply K; [exact MU| exact WM| assumption|].
    exact BLK.
  Qed.

  (** [wi_noteA]: inflateInit2_ returned r: s4 = r; at dsl_note's entry with (V, fmt, wb, r) *)
  Lemma wi_noteA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z) (r : word)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_NOTE) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz A_WI_FMT) (wz wb) r
               y14 y15 y16 y17 (wz vA) (wz wb) r (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_NOTE) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_I2) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) r y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_I2) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q wb r y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold A_WI_RET_I2, A_WI_RET_NOTE, A_WI_NOTE, A_WI_FMT in *.
    (* mv s4,a0 ; auipc ; add a1 ; mv a0,s2 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
    do 7 zstep. exact K.
  Qed.

  (** [wi_rcbadA]: rc != Z_OK: return 0 *)
  Lemma wi_rcbadA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z) (r nloc : word)
      (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    bv_unsigned r <> 0 ->
    stk psegs m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegs m ->
    wi_retA Q m 0 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_NOTE) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) r (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q wb r nloc y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RN ST FR MI K.
    unfold A_WI_RET_NOTE, wi_frameA, wi_retA in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* beqz s4 (not taken) ; li s1,0 *)
    zstep. brF_f B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_putA]: rc = Z_OK: n = wb + 64; at dsl_hput's entry with (V, K_INF, q, n) *)
  Lemma wi_putA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q wb : Z)
      (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_HPUT) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz vA) (wz K_INFA) (wz q) (wz (wb + 64))
               y14 y15 y16 y17 (wz vA) (wz (wb + 64)) (wz 0) (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_HPUT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_WI_RET_NOTE) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz wb) (wz 0) (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q wb y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
    unfold A_WI_RET_NOTE, A_WI_RET_HPUT, A_WI_HPUT, K_INFA in *.
    (* beqz s4 (taken) ; add s3,64 ; li a1,4 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal dsl_hput *)
    zstep. brF_t B0. clear B0. do 6 zstep. exact K.
  Qed.

  (** [wi_put0A]: dsl_hput returned, hn = NULL: return q *)
  Lemma wi_put0A : forall (Q : machine_state -> Prop) (m : word -> option byte) (q n : Z) (nloc : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word),
    hn = 0 ->
    stk psegs m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegs m ->
    wi_retA Q m q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q n nloc y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 H0 ST FR MI K.
    unfold A_WI_RET_HPUT, wi_frameA, wi_retA in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* bnez s0 (not taken) ; j *)
    zstep. brF_f B0. clear B0. zstep.
    wi_epi FR ST.
    apply evtF_done. apply K. exact ST.
  Qed.

  (** [wi_putNA]: dsl_hput returned, hn != NULL: *hn = n (behind its shadow check); return q *)
  Lemma wi_putNA : forall (Q : machine_state -> Prop) (m : word -> option byte) (q n : Z) (nloc hv : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word),
    hn <> 0 -> hn mod 8 = 0 -> sp <= hn -> hn + 8 <= 2 ^ 47 ->
    rw_cells psegs m hn [C8 hv] -> shz0 psegs m hn 8 ->
    rng RNG hn 8 -> rng RNG (shadow_of hn) 1 ->
    stk psegs m lo (sp + -64) -> wi_frameA m nloc -> mem_inv psegs m ->
    (forall (m' : word -> option byte),
       munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' hn [C8 (wz n)] ->
       wi_retA Q m' q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) y10 y11 y12 y13 y14 y15 y16 y17
               (wz vA) (wz n) y20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_RET_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros Q m q n nloc hv y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 HN H8 HS H47 HC HSH RH RHS ST FR MI K.
    unfold zu64 in HvA, Hhn. unfold A_WI_RET_HPUT, wi_frameA, wi_retA in *.
    unfold shz0 in HSH. rewrite (wi_nshz8 hn) in HSH by lia.
    unfold shadow_of in HSH, RHS. A_u16.shz_rd HSH 0. rewrite Z.add_0_r in RD.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (@ATOP_lo rc) as ALO.
    assert (ESHB : SHB = 2147450880) by reflexivity.
    assert (SHH : Z.shiftr hn 3 + SHB + 1 <= lo)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SHL : 0 <= Z.shiftr hn 3 + SHB)
      by (rewrite ESHB, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* bnez s0 (taken) ; srl ; add ; lbu shadow(hn) ; bnez ; sd s3 ; j *)
    zstep. brF_t B0. clear B0.
    zstep. zstep. zstep. zstep. if_false. zstep. zstep.
    wi_epi FR ST.
    apply evtF_done. eapply K; [exact MU| exact WM| assumption| assumption| exact ST].
  Qed.

  (** [wi_choiceA]: the two inlined dsl_u8 reads (each checking the shadow of V's pc / frame_end / prog fields and of
      the operand byte), base = 8 + b1 % 8, mode = b2 % 5, wb = iwb_of base mode; at inflateInit2_'s entry with
      (q, wb, "1.4", 112) *)
  Lemma wi_choiceA : forall (Q : machine_state -> Prop) (m : word -> option byte) (v : vmc) (P : list byte) (q : Z)
      (y1 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= vA ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : word -> option byte) (z14 z15 : word),
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (wiA_v2 v) ->
       evtF psegs RNG Q
         (MS (mkR (wz A_WI_RET_I2) (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz q) (wz (wiA_wb v P)) (wz A_WI_VERSION)
                  (wz 112) z14 z15 y16 y17 (wz vA) (wz (wiA_wb v P)) x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (wz A_WI_I2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) z10 z11 z12 y13 y14 y15 y16 y17
               (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (wz A_WI_CHOICE) fc None m (seg_rom psegs)).
  Proof.
    intros Q m v P q y1 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           V PB MI PRE PLP SZV SZP RV RP VIM FV FVS FP FPS K.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    unfold A_WI_CHOICE, A_WI_RET_I2, A_WI_I2, A_WI_VERSION in *.
    (* V's 81 shadow bytes, at its aligned base *)
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    unfold shz0 in SZV. rewrite N81 in SZV. unfold shadow_of in SZV.
    rewrite N81 in FVS. unfold shadow_of in FVS, FPS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    destruct SZP as (r & LAST & SZU). unfold shadow_of in SZU.
    assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                  = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
    { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))).
    { rewrite NBv. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia. }
    rewrite HNS in FPS. clear HNS.
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVR : (Z.shiftr vA 3 + SHB + 81 <= vA
                   /\ Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA)
                  \/ (vA + 648 <= Z.shiftr vA 3 + SHB /\ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB)).
    { rewrite NBv. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (u8_val_range v P) as R1. pose proof (u8_pc_mono v PCFE) as UPC.
    set (v1 := set_pc v (u8_pc v)) in *.
    pose proof (u8_pre_next vA v P PRE) as PRE1.
    pose proof (u8_val_range v1 P) as R2.
    (* ==== the join at [a1115]: auipc ; add a2 ("1.4") ; li a3,112 ; mv a0,s1 ; mv a1,s3 ; jal inflateInit2_ ==== *)
    assert (KK : forall (m3 : word -> option byte) (w10 w11 w12 w13 w14 w15 w19 : word), w19 = wz (wiA_wb v P) ->
      munch [(vA + 16, vA + 24)] m m3 -> wmono psegs m m3 -> mem_inv psegs m3 -> VAT psegs m3 vA (wiA_v2 v) ->
      evtF psegs RNG Q
        (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) w10 w11 w12 w13 w14 w15 y16 y17
                 (wz vA) w19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (wz (addr! (AddrA.f_want_inf + 0x200))) fc None m3 (seg_rom psegs))).
    { intros m3 w10 w11 w12 w13 w14 w15 w19 -> MU3 WM3 MI3 V3. do 6 zstep. eapply K; eassumption. }
    (* ==== the join at [a1115] (the second byte b2 in a0): mode = b2 % 5, then wb by the mode, then KK ==== *)
    assert (K3 : forall (m2 : word -> option byte) (b2 : Z) (w11 w12 w13 w14 w15 : word),
      b2 = u8_val v1 P -> w11 = wz (u8_val v P mod 8) ->
      munch [(vA + 16, vA + 24)] m m2 -> wmono psegs m m2 -> mem_inv psegs m2 -> VAT psegs m2 vA (wiA_v2 v) ->
      evtF psegs RNG Q
        (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz b2) w11 w12 w13 w14 w15 y16 y17
                 (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (wz (addr! (AddrA.f_want_inf + 0x1bc))) fc None m2 (seg_rom psegs))).
    { intros m2 b2 w11 w12 w13 w14 w15 EB2 -> MU2 WM2 MI2 V2.
      assert (B2R : 0 <= b2 < 256) by (rewrite EB2; exact R2).
      (* li 205 ; mul ; srl ; sll ; subw ; subw ; zext.b: clang's b2 % 5 *)
      do 7 zstep.
      lazymatch goal with |- context [wz (Z.land ?e 255)] =>
        let f := eval pattern b2 in (Z.land e 255) in
        lazymatch f with ?g _ =>
          assert (MD5 : g b2 = b2 mod 5)
            by (apply Z.eqb_eq; apply (checkNA_sound 256 (fun x => g x =? x mod 5)); [vm_compute; reflexivity| lia])
        end
      end.
      cbv beta in MD5. rewrite MD5. clear MD5.
      pose proof (Z.mod_pos_bound b2 5 ltac:(lia)) as MR.
      assert (EWB : wiA_wb v P
                    = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (b2 mod 5)))
        by (unfold wiA_wb; fold v1; rewrite <- EB2; reflexivity).
      pose proof (Z.mod_pos_bound (u8_val v P) 8 ltac:(lia)) as B1R.
      set (md := b2 mod 5) in *. set (b1m := u8_val v P mod 8) in *. clearbody md b1m.
      (* li a2,1 ; li s3,0 ; blt a2,a0 *)
      zstep. zstep. zstep. rewrite (wi_lts_small 1 md) by lia.
      destruct (Z.lt_ge_cases 1 md) as [GT|LE].
      - brF_t B3. clear B3.
        (* li a2,2 ; beq a0,a2 *)
        zstep. zstep.
        destruct (Z.eq_dec md 2) as [E2|N2].
        + brF_t B4. clear B4. (* add s3,a1,24 ; j *) zstep. zstep.
          eapply KK; [| exact MU2| exact WM2| exact MI2| exact V2].
          rewrite EWB, E2. apply f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of. simpl. lia.
        + brF_f B4. clear B4. (* li a2,3 ; bne a0,a2 *) zstep. zstep.
          destruct (Z.eq_dec md 3) as [E3|N3].
          * brF_f B5. clear B5. (* add s3,a1,40 ; j *) zstep. zstep.
            eapply KK; [| exact MU2| exact WM2| exact MI2| exact V2].
            rewrite EWB, E3. apply f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of. simpl. lia.
          * brF_t B5. clear B5. (* mode 4: wb = 0 *)
            assert (E4 : md = 4) by lia.
            eapply KK; [| exact MU2| exact WM2| exact MI2| exact V2].
            rewrite EWB, E4. reflexivity.
      - brF_f B3. clear B3.
        (* beqz a0 *)
        zstep.
        destruct (Z.eq_dec md 0) as [E0|N0].
        + brF_t B4. clear B4. (* add s3,a1,8 *) zstep.
          eapply KK; [| exact MU2| exact WM2| exact MI2| exact V2].
          rewrite EWB, E0. apply f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of. simpl. lia.
        + brF_f B4. clear B4. assert (E1 : md = 1) by lia.
          (* li a2,1 ; bne a0,a2 (not taken) ; li a0,-8 ; sub s3,a0,a1 ; j *)
          zstep. zstep. brF_f B5. clear B5. zstep. zstep. zstep.
          eapply KK; [| exact MU2| exact WM2| exact MI2| exact V2].
          rewrite EWB, E1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of. simpl.
          apply Z_to_bv_eqm. Z.div_mod_to_equations. lia. }
    (* ==== the join at [a1115] (b1 % 8 in a1): the second inlined dsl_u8, then K3, or the spent frame's mode 0 ==== *)
    assert (K2 : forall (m1 : word -> option byte) (w11 w14 w15 : word), w11 = wz (u8_val v P mod 8) ->
      munch [(vA + 16, vA + 24)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
      VAT psegs m1 vA (set_pc v (u8_pc v)) -> u8ro psegs m1 (mv_prog v) P ->
      u8ro psegs m1 SV (repeat (Z_to_bv 8 0) 81) -> u8ro psegs m1 SPB (shz_bytes (mv_prog v) (mv_prog_len v) r) ->
      evtF psegs RNG Q
        (MS (mkR y1 (wz (sp + -64)) x3 x4 y5 y6 y7 (wz hn) (wz q) (wz (vA + 16)) w11 (wz (SV + 2)) (wz (mv_frame_end v))
                 w14 w15 y16 y17 (wz vA) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (wz (addr! (AddrA.f_want_inf + 0x170))) fc None m1 (seg_rom psegs))).
    { intros m1 w11 w14 w15 EW11 MU1 WM1 MI1 V1 PB1 SZV1 SZU1.
      pose proof (munch_refl [(vA + 16, vA + 24)] m1) as MU. pose proof (wmono_refl psegs m1) as WM.
      assert (UP : u8_pc (set_pc v (u8_pc v)) = if u8_pc v <? mv_frame_end v then u8_pc v + 1 else u8_pc v) by reflexivity.
      assert (UV : u8_val (set_pc v (u8_pc v)) P = if u8_pc v <? mv_frame_end v then zbyte_at P (u8_pc v) else 0)
        by reflexivity.
      vat_open V1.
      (* lbu shadow(V+16) (a2) ; bnez *)
      A_u16.shz_rd SZV1 2. zstep. zstep. if_false.
      (* ld pc' ; bgeu pc',fe *)
      zstep. zstep.
      destruct (Z.ltb_spec (u8_pc v) (mv_frame_end v)) as [LT2|GE2].
      - brF_f B1. clear B1.
        (* srl a3,s2,3 ; add ; lbu shadow(V) ; bnez *)
        zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
        A_u16.shz_rd SZV1 0. fix0. zstep. zstep. if_false.
        (* lbu shadow(V+16) (a2) ; bnez *)
        A_u16.shz_rd SZV1 2. zstep. zstep. if_false.
        (* ld prog ; add a3,pc',1 ; sd pc'+1 ; add a0,prog,pc' ; srl ; add *)
        do 6 zstep.
        (* lb shadow(prog+pc') ; bnez: the operand byte is addressable *)
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
            by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU1]) end.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + u8_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                      SZPc ltac:(lia)) as (ks & RDP & AOK) end.
        unfold shadow_of in RDP. clear SZPc.
        set (QS := Z.shiftr (mv_prog v + u8_pc v) 3 + SHB) in *.
        lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
          assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
        assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
        { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (mv_prog v / 8 <= (mv_prog v + u8_pc v) / 8) by (apply Z.div_le_mono; lia).
          assert ((mv_prog v + u8_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
          lia. }
        zstep.
        destruct (nth_error_in P (u8_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) P (u8_pc v) b (wa (mv_prog v + u8_pc v)) PB1 NB1 ltac:(lia) eq_refl) as RB.
        pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
        assert (EB2 : bv_unsigned b = u8_val (set_pc v (u8_pc v)) P).
        { rewrite UV. replace (u8_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT2). symmetry; exact ZB. }
        assert (VE : wiA_v2 v = set_pc (set_pc v (u8_pc v)) (u8_pc v + 1)).
        { unfold wiA_v2. rewrite UP. replace (u8_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT2).
          reflexivity. }
        destruct (Z.eqb_spec ks 0) as [K0|KN].
        + (* a whole granule *)
          subst ks. zstep. if_false.
          (* lbu a0,0(prog+pc') *)
          zstep.
          (* the store tactic carried MU1 / WM1 (from m) through the pc store *)
          eapply (K3 _ (bv_unsigned b)); [exact EB2| exact EW11| exact MU1| exact WM1| assumption|].
          rewrite VE. vat_close. exact V1.
        + (* the last, partial granule: bnez taken, then (x & 7) < k *)
          assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
          rewrite (sxb_small ks) by lia.
          zstep. brF_t B3. clear B3.
          (* andi a3,a0,7 ; blt a3,a2 (taken) *)
          zstep. zstep.
          rewrite (lts_land7 (mv_prog v + u8_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
          (* lbu a0,0(prog+pc') *)
          zstep.
          eapply (K3 _ (bv_unsigned b)); [exact EB2| exact EW11| exact MU1| exact WM1| assumption|].
          rewrite VE. vat_close. exact V1.
      - (* the frame is spent: mode 0, wb = base; add s3,a1,8 *)
        brF_t B1. clear B1.
        zstep.
        eapply KK; [| exact MU1| exact WM1| assumption|].
        + subst w11. unfold wiA_wb. rewrite UV. replace (u8_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE2).
          pose proof (Z.mod_pos_bound (u8_val v P) 8 ltac:(lia)) as BMR.
          set (bm := u8_val v P mod 8) in *. clearbody bm.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of. simpl.
          rewrite unsigned_lit by lia. apply f_equal. lia.
        + unfold wiA_v2. rewrite UP. replace (u8_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE2).
          vat_close. exact V1. }
    (* ==== the first inlined dsl_u8, from [a1115] to the join at [a1115] ==== *)
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* add a0,s2,16 ; srl ; add ; lbu shadow(V+16) ; bnez *)
    zstep. zstep. zstep. vsh vA 16 SV ESV. A_u16.shz_rd SZV 2. zstep. zstep. if_false.
    (* add a1,s2,32 ; srl ; add ; lbu shadow(V+32) ; bnez *)
    zstep. zstep. zstep. vsh vA 32 SV ESV. A_u16.shz_rd SZV 4. zstep. zstep. if_false.
    (* ld frame_end ; ld pc ; bgeu pc,frame_end *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - (* a byte is left in the frame *)
      brF_f B1. clear B1.
      (* srl a4,s2,3 ; add ; lbu shadow(V) ; bnez *)
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      A_u16.shz_rd SZV 0. fix0. zstep. zstep. if_false.
      (* lbu shadow(V+16) (a2) ; bnez *)
      A_u16.shz_rd SZV 2. zstep. zstep. if_false.
      (* ld prog ; add a5,pc,1 ; sd pc+1 ; add a1,prog,pc ; srl ; add *)
      do 6 zstep.
      (* lb shadow(prog+pc) ; bnez: the operand byte is addressable *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
          by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                    SZPc ltac:(lia)) as (ks & RDP & AOK) end.
      unfold shadow_of in RDP. clear SZPc.
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
      { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia).
        assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
        lia. }
      zstep.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
      assert (EB1 : u8_val v P mod 8 = Z.land (bv_unsigned b) 7).
      { unfold u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
        rewrite ZB. symmetry. apply wi_land7. lia. }
      assert (UPT : set_pc v (u8_pc v) = set_pc v (mv_pc v + 1)).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). reflexivity. }
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + (* a whole granule *)
        subst ks. zstep. if_false.
        (* lbu a1,0(prog+pc) ; andi a1,7 ; j *)
        zstep. zstep. zstep.
        eapply K2; [rewrite EB1; reflexivity| exact MU| exact WM| assumption| | exact PB| exact SZV| exact SZU].
        rewrite UPT. vat_close. exact V.
      + (* the last, partial granule: bnez taken, then (x & 7) < k *)
        assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t B3. clear B3.
        (* andi a5,a1,7 ; blt a5,a4 (taken) *)
        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        (* lbu a1,0(prog+pc) ; andi a1,7 ; j *)
        zstep. zstep. zstep.
        eapply K2; [rewrite EB1; reflexivity| exact MU| exact WM| assumption| | exact PB| exact SZV| exact SZU].
        rewrite UPT. vat_close. exact V.
    - (* the frame is spent: b1 = 0 ; li a1,0 *)
      brF_t B1. clear B1.
      zstep.
      eapply K2; [| exact MU| exact WM| assumption| | exact PB| exact SZV| exact SZU].
      + unfold u8_val. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE). reflexivity.
      + unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE).
        vat_close. exact V.
  Qed.
End WantInfA.
