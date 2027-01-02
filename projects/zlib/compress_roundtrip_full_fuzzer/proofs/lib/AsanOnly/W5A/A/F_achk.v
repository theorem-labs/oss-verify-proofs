(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/F_achk.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 697144e07eb26b1a97ef8db6ac981c6e *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memcpyw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memsetw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_strnlenw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition chkr (m : mem) (p n : Z) : Prop :=
  acc asegs m p n
  /\ (forall i, 0 <= i < n -> exists w : word, ro_cells asegs m (al8 (shad (p + i))) [C8 w])
  /\ (region_in_mem p n /\ n <= 2^40).

Lemma chkr_chk_ok : forall m p n, chkr m p n -> chk_ok m p n.
Proof.
  intros m p n (AC & QW & RO). split; [exact AC|]. split; [| intros _; exact RO].
  intros Hn. destruct (QW 0 ltac:(lia)) as (w1 & W1). destruct (QW (n - 1) ltac:(lia)) as (w2 & W2).
  exists w1, w2. rewrite Z.add_0_r in W1. replace (p + (n - 1)) with (p + n - 1) in W2 by lia. split; assumption.
Qed.

Lemma chkr_sub : forall m p n p' n', chkr m p n -> p <= p' -> p' + n' <= p + n -> 0 <= n' -> chkr m p' n'.
Proof.
  intros m p n p' n' (AC & QW & RO) H1 H2 H3. split; [| split].
  - intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply AC. lia.
  - intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply QW. lia.
  - destruct RO as (RIM & Hb). split; [| lia].
    unfold region_in_mem in *. lia.
Qed.

Lemma chkr_bound : forall m p n, chkr m p n -> 0 <= p /\ p + n + 8 <= kHighMemEnd.
Proof. intros m p n (_ & _ & (RIM & _)). unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *. lia. Qed.

Definition SHADOW_LO : Z := 0x7fff8000.
Definition SHADOW_HI : Z := 0x10007fff8007.

Lemma chkr_agree : forall m m' p n, chkr m p n ->
  agree_on (fun x => SHADOW_LO <= x < SHADOW_HI) m m' -> chkr m' p n.
Proof.
  intros m m' p n C AG. pose proof (chkr_bound m p n C) as (H0 & H1). unfold kHighMemEnd in H1.
  destruct C as (AC & QW & RO). split; [| split; [| exact RO]].
  - intros i Hi. destruct (AC i Hi) as (b & Hb & Ok). exists b. split; [| exact Ok].
    apply (bytes_at_agree asegs m m' _ _ Hb). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length] in Hx.
    unfold SHADOW_LO, SHADOW_HI, shad, SHB in *. Z.div_mod_to_equations. lia.
  - intros i Hi. destruct (QW i Hi) as (w & Hw). exists w.
    apply (ro_cells_agree asegs m m' _ _ Hw). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [cells_size csize] in Hx.
    unfold SHADOW_LO, SHADOW_HI, al8, shad, SHB in *. Z.div_mod_to_equations. lia.
Qed.

Lemma chkr_munch : forall W m m' p n, chkr m p n -> munch W m m' ->
  (forall x, SHADOW_LO <= x < SHADOW_HI -> outside W x) -> chkr m' p n.
Proof.
  intros W m m' p n C MU HW. apply (chkr_agree m m' p n C). apply (agree_of_munch W m m' _ MU). exact HW.
Qed.

Definition ictx (m : mem) : Prop := icells m /\ icells_ms m /\ icells_sn m /\ m2s_cells m.

Fixpoint in_rl (l : list (Z * Z)) (x : Z) : Prop :=
  match l with [] => False | (lo, hi) :: l' => (lo <= x < hi) \/ in_rl l' x end.
Definition ICR : list (Z * Z) :=
  [((symaddr (Symbols.Asan.Sec.s_got + 0x50)%Z), (symaddr (Symbols.Asan.Sec.s_got + 0x80)%Z)); ((symaddr (Symbols.Asan.Sec.s_got + 0xbc8)%Z), (symaddr (Symbols.Asan.Sec.s_got + 0xbd0)%Z)); ((symaddr Symbols.Asan.s__ZN14__interception11real_memchrE), (symaddr Symbols.Asan.s__ZN14__interception11real_frexplE)); ((symaddr Symbols.Asan.s__ZN14__interception12real_strnlenE), (symaddr Symbols.Asan.s__ZN14__interception32real_pthread_attr_getdetachstateE)); ((symaddr Symbols.Asan.s__ZN14__interception11real_memcpyE), (symaddr Symbols.Asan.s__ZN6__asanL17kSuppressionTypesE));
   (0xc7578, (symaddr Symbols.Asan.s___asan_option_detect_stack_use_after_return)); ((symaddr Symbols.Asan.s__ZN6__asanL11asan_initedE), (symaddr Symbols.Asan.s__ZN6__asanL22sealed_shadow_reservedE)); ((symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfb)%Z), (symaddr (Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE + 0xfc)%Z))].

Lemma ictx_agree : forall m m', ictx m -> agree_on (in_rl ICR) m m' -> wmono asegs m m' -> ictx m'.
Proof.
  intros m m' ((G2 & G1 & RM & SHC & RI) & (M1 & M2 & M3 & M4 & M5) & (N1 & N2 & N3 & N4 & N5 & N6 & N7) & (X1 & X2 & X3)) AG WM.
  assert (RO : forall A cs, ro_cells asegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> in_rl ICR x) ->
                 ro_cells asegs m' A cs).
  { intros A cs H HX. apply (ro_cells_agree asegs m m' _ _ H). apply (agree_sub _ _ _ _ AG). exact HX. }
  assert (RW : forall A cs, rw_cells asegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> in_rl ICR x) ->
                 rw_cells asegs m' A cs).
  { intros A cs H HX. apply (rw_cells_agree asegs m m' _ _ H); [| exact WM].
    apply (agree_sub _ _ _ _ AG). exact HX. }
  unfold in_rl, ICR.
  split; [| split; [| split]].
  - split; [| split; [| split; [| split]]]; (apply RO; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]).
  - split; [| split; [| split; [| split]]]; (apply RO; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]).
  - split; [| split; [| split; [| split; [| split; [| split]]]]];
      first [ apply RO; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]
            | apply RW; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia] ].
  - split; [| split]; (apply RW; [assumption| cbn [cells_size csize]; intros x Hx; cbn; lia]).
Qed.

Lemma ictx_munch : forall W m m', ictx m -> munch W m m' -> wmono asegs m m' ->
  (forall x, in_rl ICR x -> outside W x) -> ictx m'.
Proof.
  intros W m m' C MU WM HW. apply (ictx_agree m m' C); [| exact WM]. apply (agree_of_munch W m m' _ MU). exact HW.
Qed.

Definition PFX_A : Z := (symaddr (Symbols.Asan.Sec.s_rodata + 0x894)%Z).
Definition XDIG_A : Z := (symaddr Symbols.Asan.s_xdigits).
Definition NULLS_A : Z := (symaddr (RtSymsA.sec_rodata + 0x1053c)).
Definition rod_chk (m : mem) : Prop := chkr m PFX_A 10 /\ chkr m XDIG_A 16 /\ chkr m NULLS_A 7.
