(*                        (api r2         , ASAN+UBSAN pin                     , lps         ): D17b/DUAU/Tr2/ASpFrame.v =
   the r2 AU FRAME of target_run, RE-DESIGNED (not a retarget) from the 11-15 ASan+UBSan D17b/Both/DUA/Sp/ASpFrame.v
   (            unreplayed edition, md5 in             ). The 11-15 names are kept where the meaning is the same.
   In r2 dsl_step is INLINED in target_run, so the arms run inside target_run's two frames; everything below was read off
   the AU listing (                                              ;               ,               ,        ; the frame
   descriptor AddrAU.a_target_run_3,                   ). Symbol + offset only.
   - The REAL frame: add sp,-640 at the entry sp SPE, the 13 saves at [SPE - 104, SPE) (s11 .. s0 ra ascending), s0 := SPE,
     sp := s1 := (SPE - 640) & -32 (SPE - 640 or SPE - 656). From s1: 60 word slots [s1, s1 + 480): 50 spine-owned
     constants (trslotsA below, in four runs) and 10 arm scratch words (s1 + 112 .. s1 + 168, s1 + 232, s1 + 360);
     16 unused bytes [s1 + 480, s1 + 496); F again at s1 + 496 (stored at target_run+0xb0, never read); dsl_serialize's S
     at s1 + 504 (h, n, truncated) and one more arm scratch word at s1 + 528 (arm 8).
   - The FAKE frame F = __asan_stack_malloc_5(1568) (option (A) as 11-15: the use-after-return flag is set and the class-5
     call returns a frame; the stack fallback at target_run+0x94 is not this design's path). Layout (descriptor
     "15 32 8 6 dlen.i ... 480 648 6 V:1484 1264 240 9 line:1625"): the header (magic, descriptor, pc) at F; the 13
     INLINED-ARM LOCALS band [F + 32, F + 480) (dlen.i @32, dlen37.i @64, slen38.i @96, pending.i @128, bits.i @144,
     dlen223.i @160, pending360.i @176, pbits.i @192, pending495.i @208, bits496.i @224, dlen699.i @240, st.i @256 (112),
     c.i @400 (48)), V = F + 480 (648 bytes), the line buffer F + 1264 (240), redzones between; 2048 bytes in all (class 5),
     the frame's flag word at F + 2040.
   - F's shadow after the prologue (196 bytes for [F, F + 1568)): f1 x4; the locals band's use-after-scope pattern (each
     local f8, each redzone f2; fkband_sh); V 81 x 0; f2 x17; the line f8 x30; f3 x8.
   11-15 differences: V was F + 32 and the line F + 816 in a 1120-byte request; the real frame was 480 with 37 slots at
   s1 + 24; no locals band (the out-of-line dsl_step had its own class-3 frame). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** Image constants *)
Definition A_TARGET_RUN : Z := AddrAU.f_target_run.
Definition A_TR_REAL : Z := 640.               (** the real frame below the entry sp, before the 32-alignment *)
Definition A_TR_SAVES : Z := 104.              (** the 13 saves at [SPE - 104, SPE) *)
Definition A_TR_FKC : Z := 5.                  (** the fake frame's class: __asan_stack_malloc_5 *)
Definition A_TR_FKN : Z := 1568.               (** its request (target_run+0x74: li a0,1568) *)
Definition A_TR_MAGIC : Z := 1102416563.       (** 0x41b58ab3, the frame header's magic (+0xb4 .. +0xd8) *)
Definition A_TR_RETIRED : Z := 1172321806.     (** 0x45e0360e, the retired-frame magic the epilogue stores (+0x3d80) *)
Definition A_TR_DESC : Z := AddrAU.a_target_run_3.   (** the frame descriptor string (auipc at +0xb8, + its offset) *)
Definition A_TR_V : Z := 480.                  (** V = F + 480 (s10, +0x39c) *)
Definition A_TR_LINE : Z := 1264.              (** F + 1264: the 240-byte line buffer (slot s1 + 376) *)
Definition A_TR_LOCALS : Z := 32.              (** the inlined arms' locals band [F + 32, F + 480) *)
Definition A_TR_LOCALS_N : Z := 448.
Definition A_TR_SLOT_FR : Z := 32.             (** s1 + 32: F (the epilogue's frame base) *)
Definition A_TR_SLOT_FKR : Z := 48.            (** s1 + 48: __asan_stack_malloc_5's result (the epilogue's test) *)
Definition A_TR_SLOT_FR2 : Z := 496.           (** s1 + 496: F again (+0xb0) *)
(* dsl_serialize's S is at s1 + 504: ArmStmtA.A_S_OFF *)
Definition A_FNV_PRIME : Z := 1099511628211.   (** = 2^40 + 435, slot 464 *)
Definition A_FNV_BASIS : Z := 1469598103934665603.   (** slot 472, from the rodata word A_FNV_BASIS_A (+0x47c) *)
Definition A_FNV_BASIS_A : Z := AddrAU.a_target_run_5.
Definition A_RNG_XOR : Z := 11400714819323198485.    (** the seed constant 0x9e3779b97f4a7c15 *)
Definition A_RNG_XOR_A : Z := AddrAU.a_target_run_4. (** its rodata word (ld at +0x2e0 / +0x348) *)
(** the two band constants the arms read from slots (as plain's PSpFrame band):         (s1 + 224), 0xff80 (s1 + 88) *)
Definition A_KFFFFF : Z := 1048575.            Definition A_KFF80 : Z := 65408.
(** the four base pointers the prologue keeps for the scratch statics' stores (auipc at target_run+0x4fc, +0x504, +0x50c,
    +0x514, kept in slots 440, 424, 416, 408); the repeat head stores through them with the offsets 1192, 1216, 1240, 1264
    (target_run+0x5c0, +0x5d4, +0x5e8, +0x604); the end (E0a) clears through the same slots *)
Definition A_SCI_BASE : Z := AddrAU.p_target_run__4fc.  Definition A_SCO_BASE : Z := AddrAU.p_target_run__504.
Definition A_SCD_BASE : Z := AddrAU.p_target_run__50c.  Definition A_SCW_BASE : Z := AddrAU.p_target_run__514.
Lemma sc_bases : A_SCI_BASE + 1192 = AddrAU.d_sc_in /\ A_SCO_BASE + 1216 = AddrAU.d_sc_out
                 /\ A_SCD_BASE + 1240 = AddrAU.d_sc_dict /\ A_SCW_BASE + 1264 = AddrAU.d_sc_win.
Proof. vm_compute. repeat split. Qed.
(** the base the prologue keeps for fa_ready (auipc at +0x3bc, slot 64; stored through at +0x3d4 with offset 1384) and
    the one it uses for dsl_alloc_armed (auipc at +0x3a8, offset 1372; no slot) *)
Definition A_FAR_BASE : Z := AddrAU.p_target_run__3bc.
Lemma far_base : A_FAR_BASE + 1384 = AddrAU.d_fa_ready /\ AddrAU.p_target_run__3a8 + 1372 = AddrAU.d_dsl_alloc_armed.
Proof. vm_compute. split; reflexivity. Qed.

(** ** The real frame's base: s1 = (SPE - 640) & -32 *)
Definition tr_s1 (SPE : Z) : Z := Z.land (SPE - A_TR_REAL) (-32).

Lemma tr_s1_cases : forall SPE, 1024 <= SPE -> SPE mod 16 = 0 ->
  (tr_s1 SPE = SPE - 640 \/ tr_s1 SPE = SPE - 656) /\ tr_s1 SPE mod 32 = 0.
Proof.
  intros SPE H1 H2. unfold tr_s1, A_TR_REAL.
  assert (E : Z.land (SPE - 640) (-32) = (SPE - 640) - (SPE - 640) mod 32).
  { change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    change (2 ^ 5) with 32. Z.div_mod_to_equations. lia. }
  rewrite E. split; [| Z.div_mod_to_equations; lia].
  assert (C : (SPE - 640) mod 32 = 0 \/ (SPE - 640) mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C]; rewrite C; [left|right]; lia.
Qed.

(** ** The 50 spine-owned word slots of the real frame (one C8 cell each), in four runs around the arms' scratch words:
    run 1 [s1, s1 + 112), run 2 [s1 + 176, s1 + 232), run 3 [s1 + 240, s1 + 360), run 4 [s1 + 368, s1 + 480).
    Written by the prologue (T; ta_rep by the repeat head, ta_any_failed by T and RE), only READ by the arms
    (                     over the cut). *)
Record trslotsA : Type := TRSA {
  (* run 1 *)
  ta_vp96 : Z;      (** 0: V + 96 *)
  ta_nvh : Z;       (** 8: the complement of V + 192 (`not a1,s6`), unsigned *)
  ta_c8 : Z;        (** 16: F + 408 (&c.i + 8) *)
  ta_c : Z;         (** 24: F + 400 (&c.i) *)
  ta_fr : Z;        (** 32: F *)
  ta_shv : Z;       (** 40: V's shadow address (shadow of F + 60) *)
  ta_fkr : Z;       (** 48: __asan_stack_malloc_5's result *)
  ta_slen38 : Z;    (** 56: F + 96 *)
  ta_far : Z;       (** 64: the fa_ready base A_FAR_BASE *)
  ta_st : Z;        (** 72: F + 256 (&st.i) *)
  ta_dlen : Z;      (** 80: F + 32 (&dlen.i) *)
  ta_kff80 : Z;     (** 88: 0xff80 *)
  ta_bits496 : Z;   (** 96: F + 224 *)
  ta_pend495 : Z;   (** 104: F + 208 *)
  (* run 2 *)
  ta_dlen37 : Z;    (** 176: F + 64 *)
  ta_pend360 : Z;   (** 184: F + 176 *)
  ta_pbits : Z;     (** 192: F + 192 *)
  ta_bits : Z;      (** 200: F + 144 *)
  ta_pend : Z;      (** 208: F + 128 *)
  ta_dlen699 : Z;   (** 216: F + 240 *)
  ta_kfffff : Z;    (** 224:         *)
  (* run 3 *)
  ta_any_failed : Z;  (** 240 *)
  ta_fmt4 : Z;      (** 248: .str.4 *)
  ta_vpc : Z;       (** 256: V + 16 (memset(&V.pc, 0, 632)) *)
  ta_step_max : Z; ta_terse : Z; ta_repeats : Z;   (** 264, 272, 280 *)
  ta_cfg : Z;       (** 288: the config pointer (argument 0) *)
  ta_pay : Z; ta_pay_len : Z;   (** 296, 304 (arguments 2, 3) *)
  ta_rng : Z;       (** 312: the seed *)
  ta_rep_last : Z;  (** 320: config[0] & 3 (= repeats - 1) *)
  ta_cfg_len : Z;   (** 328 (argument 1) *)
  ta_ihdr : Z;      (** 336: &ihdr *)
  ta_vp104 : Z; ta_vp88 : Z;   (** 344, 352: V + 104, V + 88 *)
  (* run 4 *)
  ta_dlen223 : Z;   (** 368: F + 160 (s5's reload) *)
  ta_line : Z;      (** 376: F + 1264 *)
  ta_fmt3 : Z;      (** 384: .str.3 *)
  ta_shoff : Z;     (** 392: the shadow offset (the value of __asan_shadow_memory_dynamic_address) *)
  ta_varena : Z;    (** 400: V + 176 (&V.arena) *)
  ta_scw : Z; ta_scd : Z; ta_sco : Z;   (** 408, 416, 424: the scratch statics' bases *)
  ta_rep : Z;       (** 432: the repeat counter *)
  ta_sci : Z;       (** 440 *)
  ta_vp80 : Z;      (** 448: V + 80 *)
  ta_vh : Z;        (** 456: V + 192 (&V.h[0]) *)
  ta_fnvp : Z;      (** 464: the FNV prime *)
  ta_fnvb : Z }.    (** 472: the FNV basis *)

Definition slotsA_run1 (s : trslotsA) : list Z :=
  [ta_vp96 s; ta_nvh s; ta_c8 s; ta_c s; ta_fr s; ta_shv s; ta_fkr s; ta_slen38 s; ta_far s; ta_st s; ta_dlen s; ta_kff80 s;
   ta_bits496 s; ta_pend495 s].
Definition slotsA_run2 (s : trslotsA) : list Z :=
  [ta_dlen37 s; ta_pend360 s; ta_pbits s; ta_bits s; ta_pend s; ta_dlen699 s; ta_kfffff s].
Definition slotsA_run3 (s : trslotsA) : list Z :=
  [ta_any_failed s; ta_fmt4 s; ta_vpc s; ta_step_max s; ta_terse s; ta_repeats s; ta_cfg s; ta_pay s; ta_pay_len s; ta_rng s;
   ta_rep_last s; ta_cfg_len s; ta_ihdr s; ta_vp104 s; ta_vp88 s].
Definition slotsA_run4 (s : trslotsA) : list Z :=
  [ta_dlen223 s; ta_line s; ta_fmt3 s; ta_shoff s; ta_varena s; ta_scw s; ta_scd s; ta_sco s; ta_rep s; ta_sci s; ta_vp80 s;
   ta_vh s; ta_fnvp s; ta_fnvb s].
Definition wcells (zs : list Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  map (fun z => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 z)) zs.
(** the slot runs' offsets from s1 *)
Definition A_SLOT_RUN1 : Z := 0.     Definition A_SLOT_RUN2 : Z := 176.
Definition A_SLOT_RUN3 : Z := 240.   Definition A_SLOT_RUN4 : Z := 368.
(** the arms' scratch words in the real frame: [s1 + 112, s1 + 176) (8 words), s1 + 232, s1 + 360, and [s1 + 504, s1 + 536)
    (S and the word at s1 + 528) *)
Definition A_SCR1 : Z := 112.  Definition A_SCR1_N : Z := 64.
Definition A_SCR2 : Z := 232.  Definition A_SCR3 : Z := 360.
Definition A_SCR4 : Z := 504.  Definition A_SCR4_N : Z := 32.

Lemma slotsA_runs_size : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (wcells (slotsA_run1 s)) = 112%nat
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (wcells (slotsA_run2 s)) = 56%nat
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (wcells (slotsA_run3 s)) = 120%nat
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (wcells (slotsA_run4 s)) = 112%nat.
Proof. intros s. repeat split. Qed.

(** dsl_serialize's S at s1 + 504: h, n, truncated (int) *)
Definition serA_cells (h n t : Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell := [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 h); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 n); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 t)].

(** ** The fake frame *)
(** its header, as the prologue writes it (target_run+0x94 .. +0x9c): magic, descriptor, target_run's pc *)
Definition fkhdr_cells : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 A_TR_MAGIC); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 A_TR_DESC); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 A_TARGET_RUN)].
(** the locals band's shadow (56 bytes for [F + 32, F + 480)): out of scope everywhere but inside the arm that uses a local
    (each local's granules f8, each redzone f2); the arms restore it before the join *)
Definition fkband_sh : list Z :=
  repeat 0xf8 1 ++ repeat 0xf2 3 ++ repeat 0xf8 1 ++ repeat 0xf2 3 ++ repeat 0xf8 1 ++ repeat 0xf2 3     (* dlen.i, dlen37.i, slen38.i *)
  ++ concat (repeat [0xf8; 0xf2] 8)                                                                       (* the eight 4-byte locals *)
  ++ repeat 0xf8 14 ++ repeat 0xf2 4                                                                      (* st.i *)
  ++ repeat 0xf8 6 ++ repeat 0xf2 4.                                                                      (* c.i *)
Lemma fkband_sh_length : length fkband_sh = 56%nat. Proof. reflexivity. Qed.
(** F's 196 shadow bytes once the prologue is done (target_run+0xac .. +0x2d8,              ): the left redzone f1 x4, the
    locals band, V's 81 bytes zero, the middle redzone f2 x17, the line buffer f8 x30 (out of scope until the summary
    prints), the right redzone f3 x8 *)
Definition fksh_bytes : list Z :=
  repeat 0xf1 4 ++ fkband_sh ++ repeat 0 81 ++ repeat 0xf2 17 ++ repeat 0xf8 30 ++ repeat 0xf3 8.
Lemma fksh_bytes_length : length fksh_bytes = 196%nat. Proof. reflexivity. Qed.
Definition fksh_cells : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell := map (fun v => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 v)) fksh_bytes.
Definition fkband_cells : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell := map (fun v => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 v)) fkband_sh.

(** ** Recasts on the ASan image (USpFrame's, at DAUImg.psegs) *)
Lemma rw_cells_cb_wordsA : forall m A pre k junk post,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A (pre ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (8 * k) junk :: post) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A (pre ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunks k junk) ++ post).
Proof.
  intros m A pre k junk post H.
  assert (L : length junk = (8 * k)%nat).
  { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [W _]]. exact W. }
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; [apply zcells_wf| exact W2].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite zcells_bytes_junks by exact L. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. rewrite zcells_size, zjunks_length. lia.
Qed.

(** the repeat head's memset(&V.pc, 0, 632) as the structured zero record (PSpFrame.vzero_recast at DAUImg.psegs) *)
Lemma vzero_recastA : forall m A j0,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 16 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vzero_tail (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (firstn 8 j0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytes by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8 (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8 (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.
