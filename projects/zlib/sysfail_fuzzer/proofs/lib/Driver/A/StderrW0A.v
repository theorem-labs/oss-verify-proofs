(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Cells Mem Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition stderr_wfile0A (m : mem) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells psegsAS m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (wend = 0 \/ (wend = RSTDERR_BUF /\ e = RSTDERR_BUF))
    /\ 0 <= e < 2 ^ 63.

Lemma stderr_wfile0A_file : forall m, stderr_wfile0A m -> stderr_file m.
Proof. intros m (flags & mode & e & wend & tail & H & _). exists flags, mode, e, wend, tail. exact H. Qed.



Definition CLI_STRS_A : list (Z * Z) :=
  [ (AddrAS.a_main_2, 17)     
  ; (AddrAS.a_main_8, 21)     
  ; (AddrAS.a_main_5, 23)     
  ; (AddrAS.a_main_6, 33)     
  ; (AddrAS.a_main_7, 20)     
  ; (AddrAS.a_main_3, 32)     
  ; (AddrAS.a_main_4, 32)     
  ; (AddrAS.a_printf_core_3, 9) ].          


Definition cli_strs_okA (m : mem) : Prop :=
  Forall (fun pn => shz0 psegsAS m (fst pn) (snd pn)) CLI_STRS_A /\ shw psegsAS m AddrAS.img_lo ((AddrAS.seg1_lo + 0x1000) - AddrAS.img_lo).

 
Lemma cli_strs_boundsA : Forall (fun pn => AddrAS.img_lo <= fst pn /\ fst pn + snd pn <= (AddrAS.seg1_lo + 0x1000) /\ 0 < snd pn) CLI_STRS_A.
Proof. unfold CLI_STRS_A. repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. Qed.

 
Lemma shadow_inK : forall (K : Z -> Prop) lo hi P n, (forall a, lo <= a < hi -> K (shadow_of a)) ->
  0 <= lo -> lo mod 8 = 0 -> lo <= P -> P + n <= hi -> 0 < n ->
  forall x, shadow_of P <= x < shadow_of P + Z.of_nat (nshz P n) -> K x.
Proof.
  intros K lo hi P n HK H0 H8 H1 H2 H3 x Hx.
  unfold shadow_of, nshz, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  replace x with (shadow_of (8 * (x - SHB))).
  - apply HK. unfold SHB. Z.div_mod_to_equations. lia.
  - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8.
    replace (8 * (x - 2147450880)) with ((x - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia.
Qed.

 
Lemma cli_strs_okA_magree : forall (K : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegsAS K m m' -> (forall a, AddrAS.img_lo <= a < (AddrAS.seg1_lo + 0x1000) -> K (shadow_of a)) ->
  cli_strs_okA m -> cli_strs_okA m'.
Proof.
  intros K m m' AG HK (CF & SW). split.
  - pose proof cli_strs_boundsA as CB. rewrite Forall_forall in CF, CB |- *. intros [P n] IN.
    specialize (CF _ IN). specialize (CB _ IN). cbn [fst snd] in CF, CB |- *. destruct CB as (B1 & B2 & B3).
    unfold shz0, u8ro in *. eapply DrvAgree.bytes_at_magree; [exact AG| exact CF|].
    rewrite repeat_length. exact (shadow_inK K AddrAS.img_lo (AddrAS.seg1_lo + 0x1000) P n HK ltac:(lia) eq_refl B1 B2 B3).
  - unfold shw in *. eapply DrvAgree.wr_at_magree; [exact AG| exact SW|].
    exact (shadow_inK K AddrAS.img_lo (AddrAS.seg1_lo + 0x1000) AddrAS.img_lo ((AddrAS.seg1_lo + 0x1000) - AddrAS.img_lo) HK ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
             ltac:(lia)).
Qed.

 
Lemma shw_subN : forall (m : mem) P len P' len',
  P <= P' -> 0 < len' -> P' + len' <= P + len -> shw psegsAS m P len -> shw psegsAS m P' len'.
Proof.
  intros m P len P' len' HPP HL' HE H.
  unfold shw, wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

 
Lemma asan_win_magreeA : forall (K : Z -> Prop) (m m' : mem) P n,
  DrvAgree.magree psegsAS K m m' -> Callee6a.asan_win m P n -> 0 < n ->
  (forall a, 64 * (P / 64) <= a < 64 * ((P + n + 63) / 64) -> K (shadow_of a)) -> Callee6a.asan_win m' P n.
Proof.
  intros K m m' P n AG (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) N HK.
  assert (AM : 0 <= P) by (unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia).
  split; [exact AMR|]. split; [exact NSZ|].
  exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
  assert (B : RLO <= 64 * (P / 64) /\ 64 * (P / 64) <= P /\ P + n <= 64 * ((P + n + 63) / 64)
              /\ 64 * ((P + n + 63) / 64) <= RHI /\ 0 <= 64 * (P / 64)) by (Z.div_mod_to_equations; lia).
  split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|]. split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|].
  split; [lia|]. split; [lia|].
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in *.
  assert (W1 : shw psegsAS m (64 * (P / 64)) (64 * ((P + n + 63) / 64) - 64 * (P / 64)))
    by (eapply (shw_subN m RLO (RHI - RLO)); [lia| lia| lia| exact SW]).
  unfold shw in *. eapply DrvAgree.wr_at_magree; [exact AG| exact W1|].
  apply (shadow_inK K (64 * (P / 64)) (64 * ((P + n + 63) / 64))); [exact HK| lia| | lia| lia| lia].
  replace (64 * (P / 64)) with (8 * (P / 64) * 8) by ring. apply Z.mod_mul. lia.
Qed.

 
Lemma asan_win_wmonoA : forall (m m' : mem) P n,
  Callee6a.asan_win m P n -> wmono psegsAS m m' -> Callee6a.asan_win m' P n.
Proof.
  intros m m' P n (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) WM.
  split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI.
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in *. unfold shw in *.
  eapply wr_at_transport; [exact SW| exact WM].
Qed.



Definition str_slackA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (P E : Z) : Prop :=
  exists slack : list byte, Z.of_nat (length slack) = (- E) mod 8 /\ bytes_at psegsAS m E slack
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P (E - P + (- E) mod 8) /\ E + (- E) mod 8 <= 2 ^ 47.

 
Lemma str_slackA_keep : forall (K : Z -> Prop) RNG RNG' (m m' : mem) P E,
  DrvAgree.magree psegsAS K m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' ->
  (forall a, E <= a < E + (- E) mod 8 -> K a) -> str_slackA RNG m P E -> str_slackA RNG' m' P E.
Proof.
  intros K RNG RNG' m m' P E AG FP HK (slack & L & B & R & H). exists slack.
  split; [exact L|]. split; [| split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact FP| exact R]| exact H]].
  eapply DrvAgree.bytes_at_magree; [exact AG| exact B|]. intros a Ha. apply HK. lia.
Qed.

Lemma str_slackA_bound : forall RNG (m : mem) P E, str_slackA RNG m P E -> 0 <= (- E) mod 8 < 8 /\ E + (- E) mod 8 <= 2 ^ 47.
Proof. intros RNG m P E (slack & L & B & R & H). split; [apply Z.mod_pos_bound; lia| exact H]. Qed.

 
Lemma stderr_wfile0A_magree : forall (P : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegsAS P m m' -> (forall a, RSTDERR <= a < RSTDERR + 232 -> P a) -> stderr_wfile0A m -> stderr_wfile0A m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & S1 & S2 & S3 & S4). exists flags, mode, e, wend, tail.
  split; [| exact (conj S2 (conj S3 S4))].
  eapply (DrvAgree.rw_cells_magree psegsAS _ _ _ _ _ AG S1). intros a Ha. apply HP.
  cbn [cells_size csize file_cells Nat.add] in Ha. lia.
Qed.
