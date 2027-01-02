(*                           (             ,                   ): the AU twin                           = RELABEL
   (           's              ,                 relabel rule) of the placed ASan r2 text                         
            (replay 0). It unblocks the M2 walk A_mnDiagA. The relabel's REVIEW lines, each checked:
   - REVIEW-GOT (9): AddrAU.a_main_2 .. a_main_8 and a_printf_core_3 are the strings' own addresses (CLI_STRS_A), not
     .got slots. Checked BY CONTENT in the AU ELF (                  ): each holds the string its comment names, with the
     length the row gives (17 / 21 / 23 / 33 / 20 / 32 / 32 with the NUL; a_printf_core_3 = "-+   0X0x", 9 as the ASan
     text). Kept as relabelled;
   - REVIEW-RSEG (6): RETARGET to the AU canonical spelling of the R segment, [AddrAU.seg0_lo, AddrAU.seg0_hi + 0x1000), as
     the placed AU law                                     (edition 2) and GlobShzA / PenvKeepA write it (same values);
   - REVIEW-HEX (1): 0xffffffff at file_cells is a VALUE (file_cells' lbf argument: stderr's line-buffer character, EOF as a 32-bit word), kept (    ).
   Nothing else changed. ASan provenance follows. *)
(*                      (claim              ,                C2): r2 port of         D17b/DUA/StderrW0A.v (replay 0),
   names kept; relabel_a1 +                         (musl's prefix string by AddrAU.a_printf_core_3, as r2's
   CalleeSnp6a.A6A_PFX; the R segment's page bound as AddrAU.seg0_hi + 0x1000, as the placed law
   AsanLawsA_r2.aci_rseg_lawA_r2) + repath_a1. r2 (      ) replaces         , which held the bound as a code address. *)
(*         (B7, the A_mnDiagA fix,           item 2,           ): stderr's FILE as main's diagnostics need it, U's
   DU/Stdio_iface.stderr_wfile0 over the ASan image: the FILE cells (StdioFilesA.stderr_file's) with F_ERR and F_NOWR
   clear (flags & 40 = 0: musl's __towrite refuses a FILE with F_NOWR, and vfprintf keeps F_ERR's printing off) and
   write mode either off (wend = 0, the program's start) or at its zero-size buffer (wend = wpos = wbase = RSTDERR_BUF,
   after an fwrite: so __fwritex never takes its "fits" path). Both diagnostics leave the FILE in this form. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Cells Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition stderr_wfile0A (m : mem) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells psegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (wend = 0 \/ (wend = RSTDERR_BUF /\ e = RSTDERR_BUF))
    /\ 0 <= e < 2 ^ 63.

Lemma stderr_wfile0A_file : forall m, stderr_wfile0A m -> stderr_file m.
Proof. intros m (flags & mode & e & wend & tail & H & _). exists flags, mode, e, wend, tail. exact H. Qed.

(**         B7 gap 3 (              YES): main's seven .rodata literals the interceptors read-check (the four fprintf
    formats through printf_common, the three fwrite messages through fwrite's READ_RANGE), each with its NUL. They are
    .rodata.str literals, not registered ASan globals (GlobShzA.ASAN_GLOBALS_A), so glob_shz_tabA says nothing of their
    shadow: [cli_strs_okA] states it zero, and the R segment's shadow writable (their Callee6a.asan_win). A list, not R
    whole: R also holds registered globals whose redzones the start-up poisons. The eighth row is musl's prefix
    string, which printf_core's out() copies through the memcpy interceptor. *)
Definition CLI_STRS_A : list (Z * Z) :=
  [ (AddrAU.a_main_2, 17)    (* "usage: %s INPUT\n" *)
  ; (AddrAU.a_main_8, 21)    (* "cli: cannot open %s\n" *)
  ; (AddrAU.a_main_5, 23)    (* "cli: read error on %s\n" *)
  ; (AddrAU.a_main_6, 33)    (* "cli: input >= %u bytes, refused\n" *)
  ; (AddrAU.a_main_7, 20)    (* "cli: out of memory\n" *)
  ; (AddrAU.a_main_3, 32)    (* "cli: input shorter than header\n" *)
  ; (AddrAU.a_main_4, 32)    (* "cli: config_len overruns input\n" *)
  ; (AddrAU.a_printf_core_3, 9) ].          (*         B7 AFPR: musl printf_core's prefix string "-+   0X0x" (D6A/CalleeSnp6a.A6A_PFX),
                                which out() copies through the memcpy interceptor *)

Definition cli_strs_okA (m : mem) : Prop :=
  Forall (fun pn => shz0 psegs m (fst pn) (snd pn)) CLI_STRS_A /\ shw psegs m AddrAU.seg0_lo ((AddrAU.seg0_hi + 0x1000) - AddrAU.seg0_lo).

(** the rows lie inside R (computed) *)
Lemma cli_strs_boundsA : Forall (fun pn => AddrAU.seg0_lo <= fst pn /\ fst pn + snd pn <= (AddrAU.seg0_hi + 0x1000) /\ 0 < snd pn) CLI_STRS_A.
Proof. unfold CLI_STRS_A. repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. Qed.

(** a shadow byte of [P, P + n) inside [lo, hi) (lo granule-aligned) is the shadow of an address of [lo, hi) *)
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

(** cli_strs_okA across an agreement on the R segment's shadow (its bytes and its writability) *)
Lemma cli_strs_okA_magree : forall (K : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegs K m m' -> (forall a, AddrAU.seg0_lo <= a < (AddrAU.seg0_hi + 0x1000) -> K (shadow_of a)) ->
  cli_strs_okA m -> cli_strs_okA m'.
Proof.
  intros K m m' AG HK (CF & SW). split.
  - pose proof cli_strs_boundsA as CB. rewrite Forall_forall in CF, CB |- *. intros [P n] IN.
    specialize (CF _ IN). specialize (CB _ IN). cbn [fst snd] in CF, CB |- *. destruct CB as (B1 & B2 & B3).
    unfold shz0, u8ro in *. eapply DrvAgree.bytes_at_magree; [exact AG| exact CF|].
    rewrite repeat_length. exact (shadow_inK K AddrAU.seg0_lo (AddrAU.seg0_hi + 0x1000) P n HK ltac:(lia) eq_refl B1 B2 B3).
  - unfold shw in *. eapply DrvAgree.wr_at_magree; [exact AG| exact SW|].
    exact (shadow_inK K AddrAU.seg0_lo (AddrAU.seg0_hi + 0x1000) AddrAU.seg0_lo ((AddrAU.seg0_hi + 0x1000) - AddrAU.seg0_lo) HK ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
             ltac:(lia)).
Qed.

(** a writable shadow window restricts to any sub-window (ShadowKitA.shw_sub's, without its 2^60 bound) *)
Lemma shw_subN : forall (m : mem) P len P' len',
  P <= P' -> 0 < len' -> P' + len' <= P + len -> shw psegs m P len -> shw psegs m P' len'.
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

(** a %s argument's window (Callee6a.asan_win) across an agreement on the shadow of its 64-aligned hull *)
Lemma asan_win_magreeA : forall (K : Z -> Prop) (m m' : mem) P n,
  DrvAgree.magree psegs K m m' -> Callee6a.asan_win m P n -> 0 < n ->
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
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  assert (W1 : shw psegs m (64 * (P / 64)) (64 * ((P + n + 63) / 64) - 64 * (P / 64)))
    by (eapply (shw_subN m RLO (RHI - RLO)); [lia| lia| lia| exact SW]).
  unfold shw in *. eapply DrvAgree.wr_at_magree; [exact AG| exact W1|].
  apply (shadow_inK K (64 * (P / 64)) (64 * ((P + n + 63) / 64))); [exact HK| lia| | lia| lia| lia].
  replace (64 * (P / 64)) with (8 * (P / 64) * 8) by ring. apply Z.mod_mul. lia.
Qed.

(** the same across a step that keeps every writable byte writable *)
Lemma asan_win_wmonoA : forall (m m' : mem) P n,
  Callee6a.asan_win m P n -> wmono psegs m m' -> Callee6a.asan_win m' P n.
Proof.
  intros m m' P n (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) WM.
  split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI.
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
  eapply wr_at_transport; [exact SW| exact WM].
Qed.

(**         B7 gap 4 (                  YES): a %s string's alignment slack. musl's printf_core measures it with
    strnlen = memchr, which reads aligned words: up to the next multiple of 8 past the NUL (AsanW/F_printf_iface.arg_ok's
    slack, U's diag_args'). [P] is the string's start, [E] its end with the NUL; the footprint covers [P, E + slack) as
    ONE range, since the aligned word reads cross from the string into the slack. *)
Definition str_slackA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (P E : Z) : Prop :=
  exists slack : list byte, Z.of_nat (length slack) = (- E) mod 8 /\ bytes_at psegs m E slack
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P (E - P + (- E) mod 8) /\ E + (- E) mod 8 <= 2 ^ 47.

(** across an agreement on the slack's bytes and a larger footprint *)
Lemma str_slackA_keep : forall (K : Z -> Prop) RNG RNG' (m m' : mem) P E,
  DrvAgree.magree psegs K m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
  (forall a, E <= a < E + (- E) mod 8 -> K a) -> str_slackA RNG m P E -> str_slackA RNG' m' P E.
Proof.
  intros K RNG RNG' m m' P E AG FP HK (slack & L & B & R & H). exists slack.
  split; [exact L|]. split; [| split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact FP| exact R]| exact H]].
  eapply DrvAgree.bytes_at_magree; [exact AG| exact B|]. intros a Ha. apply HK. lia.
Qed.

Lemma str_slackA_bound : forall RNG (m : mem) P E, str_slackA RNG m P E -> 0 <= (- E) mod 8 < 8 /\ E + (- E) mod 8 <= 2 ^ 47.
Proof. intros RNG m P E (slack & L & B & R & H). split; [apply Z.mod_pos_bound; lia| exact H]. Qed.

(** across an agreement on the FILE's bytes (A_mnBrE.stderr_file_magree's) *)
Lemma stderr_wfile0A_magree : forall (P : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegs P m m' -> (forall a, RSTDERR <= a < RSTDERR + 232 -> P a) -> stderr_wfile0A m -> stderr_wfile0A m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & S1 & S2 & S3 & S4). exists flags, mode, e, wend, tail.
  split; [| exact (conj S2 (conj S3 S4))].
  eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG S1). intros a Ha. apply HP.
  cbn [cells_size csize file_cells Nat.add] in Ha. lia.
Qed.
