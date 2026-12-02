(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (                ), seat of             ,             the NON-WALK part of the both twin of                    under the split by name (b6's cut                              and its split tool b6_splitemit          on my staged twin): the five choices' definitions (vnx, wdA_lv, wdA_wb, wdA_ml, wdA_st, wdA_v5), wd_shz0_one, and the frame's definitions and three lemmas of Section WantDefW, with the template's names and statements; it takes no machine step. A_wdsiteA's non-walk part needs these definitions, so this part ships with it. The stack-level walk lemmas (wd_enterA .. wd_putNA) go to A_wdwalkAW.v, re-stated on the both want_def (one new_stream call, five dsl_u8 calls, no hooks lemma): the comment below is the template's and describes ASan's. *)
(*         (ASan want_def site,          ; DRAFT           ): want_def's walk (A_wdsegA's segments) packaged at the
   stack level, in the shapes of pc-inflate's A_wantinfWA, for the site proof A_wdsiteA (which replays pc-inflate's
   A_wisiteA). want_def keeps a 96-byte frame at sp - 96 (A_wdsegA.wd_frameA: 8 junk bytes, n at +8, the ten saves);
   s0 = hn, s1 = the result, s2 = V, s3 = level then n, s4 = wb, s5 = ml, s6 = st, s7 = rc, s8 = the shadow base.
   [wd_enterA]: the prologue, at dsl_hget's entry (V, K_DEF, &n);
   [wd_hit0A] / [wd_hitNA]: dsl_hget found the slot: return its pointer, after *hn = n when hn != NULL;
   [wd_missA]: not found: at dsl_zalloc's entry (V, 112);
   [wd_nullA]: dsl_zalloc refused: return 0;
   (dsl_zalloc granted: A_wdsegA.wdA_w4, the hooks, to the first inlined dsl_u8)
   [wd_choiceA]: the five inlined dsl_u8 choices, at deflateInit2_'s entry (q, level, 8, wb, ml, st, "1.3.1", 112);
   (deflateInit2_ returned: A_wdsegA.wdA_c2, at dsl_note's entry)
   [wd_rcbadA] / [wd_putA]: dsl_note returned; rc != Z_OK: return 0; rc = Z_OK: at dsl_hput's entry (V, 3, q, wb + 64);
   [wd_put0A] / [wd_putNA]: dsl_hput returned: return q, after *hn = n when hn != NULL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.   (* image-free: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** V after one dsl_u8 read *)
Definition vnx (v : vmc) : vmc := set_pc v (u8_pc v).
(** want_def's five choices from the program bytes at V's pc (ZArmsGen.want_def's level / wb / ml / st) *)
Definition wdA_lv (v : vmc) (P : list byte) : Z := u8_val v P mod 11 - 1.
Definition wdA_wb (v : vmc) (P : list byte) : Z := wbA (u8_val (vnx v) P mod 8) (u8_val (vnx (vnx v)) P mod 3).
Definition wdA_ml (v : vmc) (P : list byte) : Z := u8_val (vnx (vnx (vnx v))) P mod 9 + 1.
Definition wdA_st (v : vmc) (P : list byte) : Z := u8_val (vnx (vnx (vnx (vnx v)))) P mod 5.
(** V after the five reads *)
Definition wdA_v5 (v : vmc) : vmc := vnx (vnx (vnx (vnx (vnx v)))).

(** a zero shadow over one byte is its shadow byte *)
Lemma wd_shz0_one : forall {rc : runConstT} m x, shz0 psegs m x 1 -> u8ro psegs m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros rc m x S. unfold shz0, nshz in S. replace (x + 1 - 1) with x in S by lia.
  rewrite Z.sub_diag in S. exact S.
Qed.

Section WantDefW.
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis FSTK : rng RNG lo (sp - lo).

  (** want_def's frame at sp - 96, its local n at sp - 88 *)
  Definition wd_frameW (m : mem) (nloc : word) : Prop :=
    exists j0, rw_cells psegs m (sp + -96) (wd_frameA j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24).

  (** the return to want_def's caller with a0 = res, every callee-saved register restored from the frame *)
  Definition wd_retA (Q : machine_state -> Prop) (m : mem) (res : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : Prop :=
    stk psegs m lo sp ->
      Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz res) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (ret_pc x1) fc None m (seg_rom psegs)).

  Lemma wd_frng : rng RNG (sp + -96) 96.
  Proof. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. Qed.

  Lemma wd_frame_n : forall m j0 nloc,
    rw_cells psegs m (sp + -96) (wd_frameA j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) ->
    rw_cells psegs m (sp + -88) [C8 nloc].
  Proof.
    intros m j0 nloc H. unfold wd_frameA in H.
    change (CB 8 j0 :: C8 nloc :: ?r) with ([CB 8 j0] ++ [C8 nloc] ++ r) in H.
    apply ABytes.rw_cells_app in H as [_ H]. apply ABytes.rw_cells_app in H as [H _].
    cbn [cells_size csize Nat.add] in H. replace (sp + -96 + Z.of_nat 8) with (sp + -88) in H by lia. exact H.
  Qed.

  (** a write above sp keeps the frame and the free stack *)
  Lemma wd_keep_above : forall m m' nloc a n,
    stk psegs m lo (sp + -96) -> wd_frameW m nloc -> munch [(a, a + n)] m m' -> wmono psegs m m' -> sp <= a ->
    stk psegs m' lo (sp + -96) /\ wd_frameW m' nloc.
  Proof.
    intros m m' nloc a n ST [j0 FR] MU WM HA. split.
    - eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - exists j0. eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. unfold wd_frameA.
      cbn [cells_size csize Nat.add]. cbn [disjoint_from]. split; [lia| exact I].
  Qed.
End WantDefW.
