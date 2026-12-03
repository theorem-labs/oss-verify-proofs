(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_vprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 325 of its 352 lines of code are new or changed and 389 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzC3B/IVsnBr.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB Require Import BridgeB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require I_vprintfw I_vsnw2 FX_Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3B Require IVsn ISnFmt ISnS IVsnK IVsnHK ISnBr. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3A Require PiecesA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3B Require HgvsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface R_m2s I_qck I_consts I_lkit I_lift F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Module GPw := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.I_vprintfw.
Module GVs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.I_vsnw2.
Module GFL := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.FX_Layout.
Module GPM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec.PrintfModel.
Module RPM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.PrintfModel.
Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P.F_printf_snfp.

(** printf's first pass (the tree model) bounds a text with no '%' by INT_MAX *)


(** [IcptSnA.P1A] is GzFPA's first pass: its copy (IcptSnA loads no GzFPA module) computes the same [pass1_ok].
    The two texts differ only in their [dir] records, two inductives, so the proof splits every case both sides
    share and leaves only the final [Some (mkDir ..)]. *)
Local Ltac dshared :=
  match goal with
  | |- ?L = ?R => match L with context [match ?x with _ => _ end] => match R with context [x] => destruct x end end
  end.



(** the same for GzFPA's model as vsn_callA's format premise ([IcptSnA.fmt_inA]) states it ([IcptSnA.P1A], its
    copy of GzFPA's first pass) *)
Lemma lit_run_textG : forall l, Forall (fun c => c <> 0 /\ c <> 37) l -> IcptSnB.P1A.lit_run (l ++ [0]) = l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  inversion H as [|a' l' [Ha0 Ha37] Hl]; subst. cbn [app IcptSnB.P1A.lit_run].
  rewrite (proj2 (Z.eqb_neq a 0) Ha0), (proj2 (Z.eqb_neq a 37) Ha37). cbn [orb]. rewrite (IH Hl). reflexivity.
Qed.

Lemma pass1_litG : forall l, Forall (fun c => 0 < c < 256 /\ c <> 37) l -> IcptSnB.P1A.pass1_ok (l ++ [0]) = true ->
  zlen l <= GPM.INT_MAX.
Proof.
  intros l F P. unfold IcptSnB.P1A.pass1_ok in P.
  rewrite lit_run_textG in P by (eapply Forall_impl; [| exact F]; intros c [[H1 _] H2]; lia).
  apply andb_prop in P. destruct P as [P _]. apply Z.leb_le in P. exact P.
Qed.

Section VBr.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_LSH : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= GAc.SHADOW_LO \/ GAc.SHADOW_HI <= p.
Hypothesis AF_SN : forall Σ m, ART RT Σ m -> ISnBr.sn_consts m.

(* ISnBr's helpers over the runtime's facts (copied: they are section lemmas there) *)
Lemma rng_class_sub' : forall Σ p n p' n', rng_class RT Σ p n -> p <= p' -> p' + n' <= p + n -> rng_class RT Σ p' n'.
Proof.
  intros Σ p n p' n' H H1 H2. unfold rng_class in *.
  destruct H as [(q & k & IN & A1 & A2) | [(f & k & IN & A1 & A2) | [(A1 & A2) | (A1 & A2)]]].
  - left. exists q, k. split; [exact IN| lia].
  - right; left. exists f, k. split; [exact IN| lia].
  - right; right; left. lia.
  - right; right; right. lia.
Qed.

Lemma gchkr_of : forall Σ m p n, ART RT Σ m -> 0 < n <= 2^40 -> acc bsegs m p n -> rng_class RT Σ p n -> GAc.chkr m p n.
Proof using AF_SHW.
  intros Σ m p n ART0 Hn AC RC. apply chkr_to. split; [exact AC|]. split.
  - intros i Hi. destruct (AF_SHW Σ m (p + i) 1 ART0 ltac:(lia) (rng_class_sub' Σ p n (p + i) 1 RC ltac:(lia) ltac:(lia)))
      as (QW & _).
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & _). exists w1. exact W1.
  - destruct (AF_SHW Σ m p n ART0 ltac:(lia) RC) as (_ & RIM). split; [exact RIM| lia].
Qed.

Lemma rng_class_range : forall Σ m s n, ART RT Σ m -> 0 < n -> rng_class RT Σ s n -> 0 < s /\ s + n <= USTACK_TOP - 10.
Proof using AF.
  intros Σ m s n ART0 Hn RC. pose proof (af_sp0_range RT AF Σ m ART0) as R0.
  destruct RC as [(p & k & IN & A1 & A2) | [(f & k & IN & A1 & A2) | [(A1 & A2) | (A1 & A2)]]].
  - destruct (af_live_range RT AF Σ m p k ART0 IN) as (P0 & P1 & _). unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - destruct (af_frames_range RT AF Σ m f k ART0 IN) as (F0 & F1 & _).
    assert (0 <= fs_size k) by (unfold fs_size; rewrite Z.shiftl_mul_pow2 by lia; lia).
    unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
  - unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *. lia.
Qed.

Lemma stk_gchkr : forall Σ m lo usp, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> usp + 16 <= USTACK_TOP ->
  usp <= rt_ceil RT Σ -> forall p n, lo + 64 <= p -> p + n <= usp -> GAc.chkr m p n.
Proof using AF AF_SHW.
  intros Σ m lo usp ART0 LOW SPT CEIL p n H1 H2. pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct (Z_lt_le_dec 0 n) as [NP|NN].
  - apply (gchkr_of Σ m p n ART0).
    + unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *. lia.
    + apply (af_acc_stack RT AF Σ m p n ART0); unfold STACK_WIN, USTACK_TOP in *; lia.
    + right; right; left. unfold STACK_WIN, USTACK_TOP in *. lia.
  - unfold GAc.chkr. split; [intros i Hi; lia| split; [intros i Hi; lia|]]. split; [| lia].
    unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.I_consts.region_in_mem,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.R_m2s.kLowMemEnd,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.R_m2s.kHighShadowEnd,
      OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.R_m2s.kHighMemEnd.
    right. unfold STACK_WIN, USTACK_TOP in *. lia.
Qed.

(** a "%s" argument from the va_list (GzPrintf's varg_ok) as printf_core's (ISnS.sarg), readable to its next
    8-aligned address *)
Lemma vsarg_ofA : forall Σ m lo usp S s slack, ART RT Σ m -> lo <= usp ->
  bytes_at bsegs m S (gz_bytes (s ++ [0]) ++ slack) -> Forall (fun c => 0 < c < 256) s ->
  (- (S + zlen s + 1)) mod 8 <= zlen slack -> usp <= S ->
  acc bsegs m S (zlen s + 1) -> rng_class RT Σ S (zlen s + 1) -> zlen s + 1 <= 2 ^ 40 ->
  exists slack', ISnS.sarg m (lo + 64) usp S s slack'.
Proof using AF AF_SHW.
  intros Σ m lo usp S s sl ART0 LSP HB HF HK HS AC RC B40.
  destruct (rng_class_range Σ m S (zlen s + 1) ART0 ltac:(unfold zlen; lia) RC) as (S0 & RH).
  unfold zlen, USTACK_TOP in *.
  assert (Hk : 0 <= (- (S + Z.of_nat (length s) + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (LF : length (firstn (Z.to_nat ((- (S + Z.of_nat (length s) + 1)) mod 8)) sl)
               = Z.to_nat ((- (S + Z.of_nat (length s) + 1)) mod 8)) by (rewrite length_firstn; lia).
  exists (firstn (Z.to_nat ((- (S + Z.of_nat (length s) + 1)) mod 8)) sl).
  unfold ISnS.sarg, GPr.zlength. rewrite LF.
  split.
  { lazymatch goal with |- context [?f s ++ Z_to_bv 8 0 :: _] => change (f s) with (map (Z_to_bv 8) s) end.
    replace (map (Z_to_bv 8) s ++ Z_to_bv 8 0 :: firstn (Z.to_nat ((- (S + Z.of_nat (length s) + 1)) mod 8)) sl)
      with (gz_bytes (s ++ [0]) ++ firstn (Z.to_nat ((- (S + Z.of_nat (length s) + 1)) mod 8)) sl)
      by (unfold gz_bytes; rewrite map_app, <- app_assoc; reflexivity).
    rewrite <- (firstn_skipn (Z.to_nat ((- (S + Z.of_nat (length s) + 1)) mod 8)) sl) in HB.
    rewrite app_assoc in HB. apply (proj1 (bytes_at_app _ _ _ _ _)) in HB. exact (proj1 HB). }
  split; [exact HF|]. split; [lia|]. split; [lia|]. split; [right; exact HS|]. split; [lia|].
  apply (gchkr_of Σ m S _ ART0); [lia | exact AC | exact RC].
Qed.

Context {St ptr DS IS Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cl_live : Cl -> list (Z * Z).
Variable cl_frames : Cl -> list (Z * nat).
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable vsn_stkA : Z.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hstk : IVsn.IVSN_DEPTH + 64 <= vsn_stkA.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis GVS_A : forall fmt args, gvsnprintf gops fmt args = PiecesA.gvs_of PiecesA.FPP_gz fmt args.

Local Notation env_A := (GzContractsB.env_A addr env cl_live cl_frames RT).

Lemma owned_live : forall Σ c s m O sp tp lo p k, env_A Σ c s m O sp tp lo -> In (p, k) O -> In (addr p, k) (rt_live RT Σ).
Proof.
  intros Σ c s m O sp tp lo p k (_ & _ & HL & _) Hin. rewrite Forall_forall in HL. exact (HL (p, k) Hin).
Qed.

(** the destination after the call: the text's first k bytes, a NUL, then the rest of the old bytes *)
Lemma vsn_dst_bytes : forall (bs out : list Z) k, (k <= length out)%nat ->
  firstn k (map (Z_to_bv 8) out) ++ Z_to_bv 8 0 :: skipn (S k) (gz_bytes bs)
  = gz_bytes (lput bs 0 (firstn k out ++ [0])).
Proof.
  intros bs out k Hk. unfold lput, gz_bytes. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add].
  assert (L : length (firstn k out ++ [0]) = S k) by (rewrite length_app, length_firstn; cbn [length]; lia).
  rewrite L. rewrite !map_app, firstn_map, skipn_map. cbn [map app]. rewrite <- app_assoc. reflexivity.
Qed.

Local Ltac knum := unfold IVsn.IVSN_DEPTH, GFL.GLOBALS_TOP, GFL.STATIC_SPLIT, STACK_WIN, USTACK_TOP, SEGTOP_A,
  FMT_HI, FMT_LO, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.R_m2s.kHighShadowEnd in *; unfold zlen, GPr.zlength in *;
  cbn [length] in *; lia.

(** gzvprintf's vsnprintf(D, n, fmt, va) on the ASan image, at the harness's five calls: ICPT_SN's third contract *)
Theorem vsn_callA_okA : vsn_callA addr env frame cl_live cl_frames RT nstep gops vsn_stkA.
Proof using AF AF_SHW AF_LSH AF_SN Hlaws Hstk gret_mret GVS_A.
  unfold vsn_callA, GzContractsB.call_contract_A.
  intros O D n Fm VA bs fmt slots args out Kx Hn HB HG HO HSH (PFI & PVA & PS) (p & k & Pin & Pk0 & Pk1) DJ KXO.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    PMc cf HE (HU & -> & -> & HFI & -> & -> & HVA) HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  pose proof (Forall_inv HBS) as BD. pose proof (Forall_inv (Forall_inv_tail HBS)) as BF.
  pose proof (Forall_inv_tail (Forall_inv_tail HBS)) as BSs. cbv beta iota in BD, BF.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA).
  pose proof HE as (Henv & HTP & HLV & HCL1 & HCL2).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Pin) as PL.
  destruct (af_live_range RT AF Σ m _ _ ART0 PL) as (P0 & P1 & P2).
  pose proof (AF_LSH Σ m _ _ ART0 PL) as PSH.
  destruct (AF_SN Σ m ART0) as (PFC & VSN & IC & ROD & RODF & FRX & canary & SSP).
  assert (O0 : 0 <= zlen out) by (unfold zlen; lia). unfold zlen, SN_TEXT_MAX in HO, Hn.
  destruct HVA as (VAA & QVA & VOK).
  assert (VAB : 0x7fff00000000 <= VA) by (unfold STACK_WIN, RT_STACK in *; lia).
  (* the destination, whole: its old bytes, writable *)
  pose proof (rw_cells_of_u8arr bsegs m D (gz_bytes bs) HU) as DST.
  assert (LB : length (gz_bytes bs) = Z.to_nat n) by (unfold gz_bytes, zlen in *; rewrite length_map; lia).
  rewrite LB in DST.
  destruct (BD ltac:(lia)) as (DAC & DRC).
  pose proof (gchkr_of Σ m D n ART0 ltac:(lia) DAC DRC) as CHD.
  (* the stack *)
  assert (LO64 : lo + 64 <= usp - IVsn.IVSN_DEPTH) by lia.
  destruct (stk_split bsegs m lo (lo + 64) usp ST ltac:(unfold IVsn.IVSN_DEPTH in *; lia)) as (STa & STb).
  pose proof (stk_gchkr Σ m lo usp ART0 LOW SPT CEIL) as STKC.
  (* the format: static when it has an argument, else static or at or above the va area *)
  assert (FmR : 0 < zlen fmt + 1 -> Fm + zlen fmt + 1 <= USTACK_TOP - 10).
  { intros H0. destruct (BF H0) as (_ & FRC). destruct (rng_class_range Σ m Fm _ ART0 H0 FRC) as (_ & FH). lia. }
  assert (FMB : (Fm + zlen fmt + 1 <= FMT_HI /\ bytes_at bsegs m Fm (gz_bytes (fmt ++ [0])) /\ FMT_LO <= Fm)
                \/ (VA <= Fm /\ bytes_at bsegs m Fm (gz_bytes (fmt ++ [0])) /\ FMT_LO <= Fm)).
  { destruct HFI as [(RO & _ & L1 & L2 & _) | (BY & _ & L1 & L2 & _)].
    - left. split; [exact L2|]. split; [| exact L1].
      destruct (ISnBr.snp_fmtA m Fm fmt MI RO ltac:(unfold FMT_LO, FMT_HI, zlen in *; lia)) as (FB & _ & _ & _).
      rewrite (Z.mod_small Fm) in FB by (unfold FMT_LO, FMT_HI, zlen in *; lia). exact FB.
    - right. split; [exact L2|]. split; [exact BY | exact L1]. }
  assert (FmB : 0 < zlen fmt + 1 -> GAc.chkr m Fm (zlen fmt + 1)).
  { intros H0. destruct (BF H0) as (FAC & FRC). pose proof (FmR H0) as FH.
    apply (gchkr_of Σ m Fm _ ART0); [| exact FAC | exact FRC].
    destruct FMB as [(FH' & _ & FL') | (FV & _ & FL')];
      unfold FMT_LO, FMT_HI, USTACK_TOP, STACK_WIN, RT_STACK, IVsn.IVSN_DEPTH in *; unfold zlen in *; lia. }
  assert (FNZ : Forall (fun c => 0 < c < 256) fmt) by (destruct HFI as [(_ & H & _) | (_ & H & _)]; exact H).
  rewrite gret_mret.
  eapply (implMA_ret_evt RT AF) with (Σ := Σ) (PMc := PMc) (mo0 := cfg_model cf).
  - exact MST.
  - apply asta_pin. exact HA.
  - shelve.
  - intros c' HA'. exists Σ. destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c' HA') as [HA2 _].
    split; [exact (asta_true RT Σ PMc _ c' HA2)|]. split; [reflexivity|]. split; [lia|].
    split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]].
  Unshelve.
  intros ms <-. unfold entry_st, VSNPRINTF_PCA. rewrite ESP.
  eapply evt_to.
  { pose proof (HgvsA.hgvs_a fmt args out HSH FNZ HO (eq_trans (eq_sym (GVS_A fmt args)) HG)) as MODEL.
    unfold IVsnHK.vsn_modelA in MODEL.
    destruct HSH as [(Ef & v & ->) | [(Ef & md & af & ->) | [(Ef & sx & ->) | (NP & ->)]]].
    - (* "%d" / "%c" of an int *)
      destruct slots as [|w ws]; [destruct VOK|]. destruct VOK as ((Hv & Hw) & _).
      destruct FMB as [(FH & FB & FL) | (FV & _)]; [| unfold FMT_HI in PFI; unfold zlen in *; exfalso;
        pose proof (PFI ltac:(discriminate)); lia].
      destruct Ef as [-> | ->].
      + apply (IVsnHK.ivsn_dc_k GRp.rip_proof 100 ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F (GFc.mkFc fc FRM) m usp D n Fm VA (Z.to_nat n) (gz_bytes bs) (lo + 64) canary w ws v (zlen out) out);
          first [ (left; reflexivity) | (apply rw_cells_to; exact DST) | exact FB | exact MODEL | reflexivity | exact VAA
                | exact STb | exact SSP | exact MI | exact I | exact IC | exact ROD | exact RODF | exact FRX | exact PFC
                | exact VSN | exact CHD | exact Hw | (unfold in_int in Hv; lia)
                | exact (FmB ltac:(unfold zlen; cbn; lia))
                | (intros p' n' H1 H2; apply STKC; lia)
                | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in PSH;
                   unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
                   split; [left; lia| split; [destruct P2; [left| right]; lia | destruct PSH; [left | right]; lia]])
                | (left; rewrite Z2Nat.id by lia; unfold STACK_WIN in *; lia)
                | knum ].
      + apply (IVsnHK.ivsn_dc_k GRp.rip_proof 99 ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F (GFc.mkFc fc FRM) m usp D n Fm VA (Z.to_nat n) (gz_bytes bs) (lo + 64) canary w ws v (zlen out) out);
          first [ (right; reflexivity) | (apply rw_cells_to; exact DST) | exact FB | exact MODEL | reflexivity | exact VAA
                | exact STb | exact SSP | exact MI | exact I | exact IC | exact ROD | exact RODF | exact FRX | exact PFC
                | exact VSN | exact CHD | exact Hw | (unfold in_int in Hv; lia)
                | exact (FmB ltac:(unfold zlen; cbn; lia))
                | (intros p' n' H1 H2; apply STKC; lia)
                | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in PSH;
                   unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
                   split; [left; lia| split; [destruct P2; [left| right]; lia | destruct PSH; [left | right]; lia]])
                | (left; rewrite Z2Nat.id by lia; unfold STACK_WIN in *; lia)
                | knum ].
    - (* "%f" of a float widened to double *)
      subst fmt. destruct slots as [|w ws]; [destruct VOK|]. destruct VOK as (Hw & _).
      destruct FMB as [(FH & FB & FL) | (FV & _)]; [| unfold FMT_HI in PFI; unfold zlen in *; exfalso;
        pose proof (PFI ltac:(discriminate)); lia].
      apply (IVsnHK.ivsn_f_k GRp.rip_proof ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F (GFc.mkFc fc FRM) m usp D n Fm VA (Z.to_nat n) (gz_bytes bs) (lo + 64) canary w ws
               (fst (fp_convert fmt_single fmt_double md af)) (zlen out) out);
        first [ (apply rw_cells_to; exact DST) | exact FB | exact MODEL | reflexivity | exact VAA
              | (exists md, af; reflexivity)
              | exact STb | exact SSP | exact MI | exact I | exact IC | exact ROD | exact RODF | exact FRX | exact PFC
              | exact VSN | exact CHD | exact Hw
              | exact (FmB ltac:(unfold zlen; cbn; lia))
              | (intros p' n' H1 H2; apply STKC; lia)
              | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in PSH;
                 unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
                 split; [left; lia| split; [destruct P2; [left| right]; lia | destruct PSH; [left | right]; lia]])
              | (left; rewrite Z2Nat.id by lia; unfold STACK_WIN in *; lia)
              | knum ].
    - (* "%s" of a string at or above the va area *)
      subst fmt. destruct slots as [|w ws]; [destruct VOK|]. destruct VOK as ((sl & SB & SF & SK & SS) & _).
      pose proof (PS sx w ws eq_refl eq_refl) as VS.
      destruct FMB as [(FH & FB & FL) | (FV & _)]; [| unfold FMT_HI in PFI; unfold zlen in *; exfalso;
        pose proof (PFI ltac:(discriminate)); lia].
      pose proof (Forall_inv BSs) as BSS. cbn [str_bufs] in BSS. cbv beta iota in BSS.
      destruct (BSS ltac:(unfold zlen; lia)) as (SAC & SRC).
      destruct (rng_class_range Σ m (bv_unsigned w) (zlen sx + 1) ART0 ltac:(unfold zlen; lia) SRC) as (S0 & SH).
      destruct (vsarg_ofA Σ m lo usp (bv_unsigned w) sx sl ART0 ltac:(unfold RT_STACK in *; lia) SB SF SK SS SAC SRC
                  ltac:(unfold USTACK_TOP, zlen in *; lia)) as (slack' & SA).
      pose proof SA as (_ & _ & _ & _ & _ & SAH & _).
      apply (IVsnHK.ivsn_s_k GRp.rip_proof ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F (GFc.mkFc fc FRM) m usp D n Fm VA (Z.to_nat n) (gz_bytes bs) (lo + 64) canary w ws sx slack' (zlen out) out);
        first [ (apply rw_cells_to; exact DST) | exact FB | exact MODEL | reflexivity | exact VAA | exact SA | exact VS
              | exact STb | exact SSP | exact MI | exact I | exact IC | exact ROD | exact RODF | exact FRX | exact PFC
              | exact VSN | exact CHD
              | exact (FmB ltac:(unfold zlen; cbn; lia))
              | (intros p' n' H1 H2; apply STKC; lia)
              | (right; rewrite Z2Nat.id by lia; unfold STACK_WIN in *; lia)
              | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in PSH;
                 unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
                 split; [left; lia| split; [destruct P2; [left| right]; lia | destruct PSH; [left | right]; lia]])
              | (left; rewrite Z2Nat.id by lia; unfold STACK_WIN in *; lia)
              | knum ].
    - (* a text with no '%' and no argument *)
      assert (TX : Forall (fun c => 0 < c < 256 /\ c <> 37) fmt).
      { apply Forall_forall. intros x Hx. rewrite Forall_forall in FNZ, NP. split; [exact (FNZ x Hx) | exact (NP x Hx)]. }
      assert (FBY : bytes_at bsegs m Fm (gz_bytes (fmt ++ [0]))) by (destruct FMB as [(_ & H & _) | (_ & H & _)]; exact H).
      assert (FL : FMT_LO <= Fm) by (destruct FMB as [(_ & _ & H) | (_ & _ & H)]; exact H).
      assert (FLI : zlen fmt <= GPM.INT_MAX).
      { assert (PS1 : IcptSnB.P1A.pass1_ok (fmt ++ [0]) = true)
          by (destruct HFI as [(_ & _ & _ & _ & H) | (_ & _ & _ & _ & _ & H)]; exact H).
        exact (pass1_litG fmt TX PS1). }
      apply (IVsnHK.ivsn_t_k GRp.rip_proof ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F (GFc.mkFc fc FRM) m usp D n Fm VA (Z.to_nat n) (gz_bytes bs) (lo + 64) canary slots fmt (zlen out) out);
        first [ (apply rw_cells_to; exact DST) | exact FBY | exact TX | exact MODEL | reflexivity | exact VAA
              | exact STb | exact SSP | exact MI | exact I | exact IC | exact ROD | exact RODF | exact FRX | exact PFC
              | exact VSN | exact CHD | exact FLI
              | exact (FmB ltac:(unfold zlen; lia))
              | (intros p' n' H1 H2; apply STKC; lia)
              | (destruct FMB as [(FH & _) | (FV & _)]; [left | right]; knum)
              | (pose proof (FmR ltac:(unfold zlen; lia)); knum)
              | (destruct FMB as [(FH & _) | (FV & _)]; [destruct P2; [left | right] | left];
                 rewrite ?Z2Nat.id by lia; knum)
              | (unfold ISnFmt.dst_apart; rewrite Z2Nat.id by lia; unfold GAc.SHADOW_LO, GAc.SHADOW_HI in PSH;
                 unfold GFL.GLOBALS_TOP, GAc.SHADOW_LO, GAc.SHADOW_HI, STACK_WIN, SEGTOP_A in *;
                 split; [left; lia| split; [destruct P2; [left| right]; lia | destruct PSH; [left | right]; lia]])
              | (left; rewrite Z2Nat.id by lia; unfold STACK_WIN in *; lia)
              | knum ]. }
  (* the post: from the GzFPA-world call's to gz_post at env_A and rt_after_f *)
  intros ms' P. unfold IVsnK.ivsn_c_post_k in P.
  destruct P as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & -> & MU & WM & MI'
                 & FRM' & _ & ST' & _ & DST').
  rewrite Z2Nat.id in MU by lia.
  assert (MUr : munch [(lo + 64, usp); (D, D + n)] m m') by exact MU. clear MU. rename MUr into MU.
  assert (WMr : wmono bsegs m m') by exact WM. clear WM. rename WMr into WM.
  assert (MIr : mem_inv bsegs m') by exact MI'. clear MI'. rename MIr into MI'.
  assert (STr : stk bsegs m' (lo + 64) usp) by exact ST'. clear ST'. rename STr into ST'.
  assert (PIV : In (addr p, addr p + k) (fp_of addr O)) by exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Pin).
  assert (MUo : munch ((lo, usp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [H1 H2]. cbn [outside].
    pose proof (outside_mem _ _ _ _ PIV H2) as H3. split; [lia| split; [lia | exact I]]. }
  destruct (Lown c s m m' _ sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  rewrite ESP in Henv', Hfr'.
  split.
  -- unfold gz_post.
    exists u0, u1, u2, (Z_to_bv 64 (zlen out)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, (GFc.fcv fc'), m'.
    split; [rewrite <- ESP; reflexivity|]. split; [exact (GFc.fc_ok fc')|].
    split; [split; [exact Henv'|]; split; [exact HTP|]; split; [exact HLV|]; split; [exact HCL1| exact HCL2]|].
    split; [exact Hfr'|].
    split.
    + apply (munch_keeps bsegs [(lo + 64, usp); (D, D + n)] Kx m m' MU WM).
      intros x Hx. destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
      unfold disj_all in DJ. rewrite Forall_forall in KXO, DJ. pose proof (KXO (l, h) Hlh) as (p' & k' & Pin' & L1 & L2).
      pose proof (DJ (l, h) Hlh) as DJl. cbn [fst snd disjoint_from] in L1, L2, DJl.
      pose proof (owned_live _ _ _ _ _ _ _ _ _ _ HE Pin') as PL'.
      destruct (af_live_range RT AF Σ m _ _ ART0 PL') as (_ & P1' & _).
      cbn [outside]. split; [unfold STACK_WIN in *; lia| split; [| exact I]].
      unfold disjoint_from in DJl. cbn [outside] in DJl. destruct DJl as [DJl _]. lia.
    + split; [unfold gzw; f_equal; symmetry; apply Z.mod_small; unfold zlen in *; lia|].
      apply rw_cells_to in DST'. cbn [map c_to] in DST'.
      change (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A.FX_lib.zb out) with (map (Z_to_bv 8) out) in DST'.
      rewrite (vsn_dst_bytes bs out) in DST' by (unfold GPr.zlength in *; lia).
      replace (Z.to_nat (Z.min (GPr.zlength out) (n - 1))) with (Z.to_nat (Z.min (zlen out) (n - 1))) in DST' by reflexivity.
      exact (ISnBr.cb_u8arr_head _ _ _ _ [] ltac:(rewrite app_nil_r; exact DST')).
  -- unfold rt_after_f. cbn [ms_mem]. split; [| split; [exact MI'|]].
    + destruct (icpt_after RT AF Σ m m' usp lo [(lo + 64, usp); (D, D + n)] D n ART0 LOW
                  ltac:(unfold RT_STACK in LOR; lia) ltac:(lia) MU WM) as [ART' _].
      * intros x (l & h & Hin & Hx). cbn in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; [right | left]; lia.
      * intros i Hi. right; right; left. exists (addr p), k. split; [exact PL| lia].
      * exact ART'.
    + apply (stk_merge bsegs m' lo (lo + 64) usp); [| exact ST' | unfold IVsn.IVSN_DEPTH in *; lia].
      apply (stk_transport_disjoint bsegs _ _ _ _ _ STa MU WM). cbn [disjoint_from]. unfold STACK_WIN in *. lia.
Qed.

End VBr.
