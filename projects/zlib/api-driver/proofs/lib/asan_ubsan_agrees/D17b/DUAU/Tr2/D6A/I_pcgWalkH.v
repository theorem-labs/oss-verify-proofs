(*             (            ,    ): walk pcs as printf_common / internal_strnlen + offset (byte-equal functions), one register
   value as AddrAU.a__ZL13printf_commonPvPKcS__3, and FIMG's 11-15 image bound in the approved span form
   `AddrAU.img_lo <= FMT /\ FMT + L + 1 <= AddrAU.img_hi`; FBL's 11-15 image bound as AddrAU.img_hi; the walk's stop pc
   (the callee entry) as AddrAU.f__ZN11__sanitizer15internal_strchrEPKci; the comments' 39 addresses as symbol+offset (they
   named a layout 0x1c8 above the code's pcs: the epilogue's and loop head's comments against the code's +0x8ec / +0x114;
   written at the code's offsets, 23 of them equal to a pc of this text); Require AddrA and Import Lib.AddrEval (the addr!
   notation of the pc forms) added; the one stop pc inside a lazymatch pattern bound first by `let hd10c := eval
   vm_compute in (..)` (addr! is not allowed in a pattern; the form of the AsanW sibling I_pcgWalk);     speed: the SHH
   assert keeps only H6 (`RHI <= KEND`) before its unfold / div_mod / lia (122 s user without it); C2N's and C1N's first
   lias try a cut-down context first (pcgH_keep_arith / `clear - R C2N`), the 11-15 lia the fallback *)
(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 205a9af0408ee28e16c5bf87851ba812 *)
(*         (B7 AFPR gap 5 = (d),           , DEV): mmap-port's AsanW/I_pcgWalk (unchanged there) with a %s argument
   allowed in HighMem:        's D6A/PcgHStmtA.pcg_stmtH, proved as pcg_proofH. Against the original: the read check
   rchk and the %s step L_cstr take 65536 <= S and S + N <= 2^47 in place of the image bound (the shadow reads, the
   overflow test and __asan_region_is_poisoned hold at any application address), L_cstr takes the string's footprint,
   the %s step L_dir takes pc_argH (the image case as before; the HighMem case above the entry sp, so the frame window
   misses it), the loop and the entry take pc_argsH. The rest is the original, word for word. NEW.
   The original's header:
   mmap-port ((d), printf_common on ASan): the walk of ASan's printf_common(ctx, format, aq) (_ZL13printf_commonPvPKcS_+0x0) on any format
   Common/PrintfL models, piece by piece, for I_printf_commonGP: the entry (strlen, the read check of the format and
   its NUL on all three paths: the two shadow words, the shadow bytes, __asan_region_is_poisoned), the loop head
   (memset of the directive), the literal run, the end of the format and the epilogue. Built on u2's
   AsanW/I_printf_common (whose lemmas cover a format of at most 62 bytes with one directive and no flags); this file
   takes any length. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_irt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_rip. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_atoll.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require I_pcgModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import PcgHStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(*             (    speed): keep only the Z-arithmetic facts (and their negations / disjunctions) before one lia; the 11-15
   lia stays the fallback of each first [..] *)
Local Ltac pcgH_is_arith T :=
  lazymatch T with
  | ?A /\ ?B => pcgH_is_arith A; pcgH_is_arith B
  | ?A \/ ?B => pcgH_is_arith A; pcgH_is_arith B
  | ~ ?A => pcgH_is_arith A
  | @eq Z _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac pcgH_keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif pcgH_is_arith T then fail else clear H
         end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; mem_after_store_fast.
Local Ltac zs ::= zstep; norm_sub.
Local Ltac if_litF := lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota end.

Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module MD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_pcgModel.

Section CANSEC1. Context {rc : runConstT}.
Lemma le1_lit8 : forall z, (0 <= z < 256)%Z -> le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof. intros z Hz. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 z Hz) at 1. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1_zxb (Z_to_bv 8 z)). Qed.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; try (rewrite le1_lit8 by lia); mem_after_store_fast.

(** format_get_value_size(c, lm, 1) (_ZL21format_get_value_sizecPKcb+0x0) for c in "diouxXn" and lm[0] = 'l': 8 (u2's fgvs_spec is lm[0] = 0: 4) *)
Definition fgvs_post8 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 8) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma fgvs_spec8 : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (c : Z) (idx : nat) (LM : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_DIOUX = Some idx -> (0 < c < 256)%Z ->
  rw_cells asegs m LM [C1 (Z_to_bv 8 108)] -> (bv_unsigned sp <= LM)%Z -> (LM < 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG LM 1 ->
  evtF asegs RNG (fgvs_post8 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 LM) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZL21format_get_value_sizecPKcb) fc None m (seg_rom asegs)).
Proof.
  intros until LM. intros MI ST LO HF CR LMC SEP LMH RSTK RI RLM.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  assert (RSTK' : rng RNG (bv_unsigned sp + -32) 32) by (eapply rng_sub'; [exact RSTK| lia]).
  carve_frame 32%nat ST.
  do 11 zstep. zstep.
  call istrchr_spec; [ eassumption | apply dioux_bytes; assumption | exact dioux_noz | reflexivity | exact CR
                     | rewrite unsigned_lit by lia; eapply rng_sub'; [exact RI | cbn; lia] | ].
  unfold istrchr_res. rewrite HF. rewrite unsigned_lit by (unfold S_DIOUX; lia).
  zstep. if_cases K1; zify_cond K1.
  { exfalso. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte_Some in HF. destruct HF as [HF _]. cbn in HF.
    change 18446744073709551615%Z with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia. rewrite Z.mod_small in K1 by lia. lia. }
  clear K1. zstep. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zstep. zstep. zstep.
  try if_litF.
  do 6 zstep. try if_litF.
  do 7 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

(** __sanitizer::internal_strnlen(s, k) (_ZN11__sanitizer16internal_strnlenEPKcm+0x0, a leaf), k >= 1, on a NUL-terminated string: min(|s|, k) *)
Definition istrnlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (v : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom asegs)
    /\ munch [] m m /\ wmono asegs m m /\ mem_inv asegs m.

Section Strnlen.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str rest : list byte) (k : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis STR : bytes_at asegs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest).
  Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) str.
  Hypothesis A1 : a1 = Z_to_bv 64 k.
  Hypothesis HK : (1 <= k < 2^63)%Z.
  Hypothesis RR : rng RNG (bv_unsigned a0) (Z.min (Z.of_nat (length str) + 1) k).
  Notation A := (bv_unsigned a0).
  Notation len := (Z.of_nat (length str)).
  Notation POST := (istrnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (Z.min len k) m).

  Lemma istrnlen_loop : forall (j : nat) (i : Z) x2 x3,
    Z.to_nat (Z.min len (k - 1) - i) = j -> (0 <= i <= Z.min len (k - 1))%Z -> x2 = a0 ->
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 i) (Z_to_bv 64 k) x2 x3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer16internal_strnlenEPKcm + 0xc))) fc None m (seg_rom asegs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
    induction j as [|j IH]; intros i x2 x3 Hj Hi ->.
    - destruct (Z.eq_dec i len) as [Ei|Ei].
      + subst i.
        pose proof (u8ro_read asegs m A _ len (Z_to_bv 8 0) _ STR
                      ltac:(rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by lia; reflexivity) ltac:(lia) eq_refl) as RD.
        do 2 zstep. cbv beta. zsimp. fold_lits. zstep. if_cases K; zify_cond K; [|exfalso; clear - K; cbv in K; lia].
        zstep. unfold istrnlen_post. replace (Z.min len k) with len by lia. finish.
      + (* i = k - 1 < len: the byte is not NUL, then i + 1 = k *)
        assert (Ei2 : i = k - 1) by lia.
        destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
        assert (Hb : bv_unsigned b <> 0%Z). { rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto. }
        pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
        pose proof (u8ro_read asegs m A _ i b _ STR ltac:(rewrite nth_error_app1 by lia; exact E) ltac:(lia) eq_refl) as RD.
        do 2 zstep. cbv beta. zsimp. zstep. if_cases K; zify_cond K; [exfalso; clear - K Hb Rb; lia|].
        zstep. zstep. if_cases K2; zify_cond K2; [exfalso; clear - K2 Ei2 HK; lia|].
        zstep. zstep. unfold istrnlen_post. replace (Z.min len k) with k by lia. finish.
    - destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E. 2:{ apply nth_error_None in E. lia. }
      assert (Hb : bv_unsigned b <> 0%Z). { rewrite Forall_forall in NOZ. apply NOZ. eapply nth_error_In; eauto. }
      pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
      pose proof (u8ro_read asegs m A _ i b _ STR ltac:(rewrite nth_error_app1 by lia; exact E) ltac:(lia) eq_refl) as RD.
      do 2 zstep. cbv beta. zsimp. zstep. if_cases K; zify_cond K; [exfalso; clear - K Hb Rb; lia|].
      zstep. zstep. if_cases K2; zify_cond K2; [|exfalso; clear - K2 Hj Hi HK; lia].
      eapply (IH (i + 1)%Z); [lia | lia | reflexivity].
  Qed.

  Lemma istrnlen_body :
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer16internal_strnlenEPKcm) fc None m (seg_rom asegs)).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
    subst a1. zstep. if_cases K; zify_cond K; [exfalso; clear - K HK; lia|].
    zstep. zstep. apply (istrnlen_loop (Z.to_nat (Z.min len (k - 1) - 0)) 0); [reflexivity | lia | ].
    try rewrite Z_to_bv_bv_unsigned; reflexivity.
  Qed.
End Strnlen.

Lemma istrnlen_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str rest : list byte) (k : Z),
  mem_inv asegs m ->
  bytes_at asegs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest) ->
  Forall (fun b : byte => bv_unsigned b <> 0%Z) str ->
  a1 = Z_to_bv 64 k -> (1 <= k < 2^63)%Z ->
  rng RNG (bv_unsigned a0) (Z.min (Z.of_nat (length str) + 1) k) ->
  evtF asegs RNG (istrnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6
                    (Z.min (Z.of_nat (length str)) k) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer16internal_strnlenEPKcm) fc None m (seg_rom asegs)).
Proof. intros. eapply istrnlen_body; eassumption. Qed.

Section PCW.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (FMT : Z) (fmt : list Z) (FRLO FRHI : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2320)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  Hypothesis A1 : a1 = Z_to_bv 64 FMT.
  Hypothesis FB : bytes_at asegs m FMT (zb fmt ++ [Z_to_bv 8 0]).
  Hypothesis FC : Forall (fun c => 0 < c < 256)%Z fmt.
  Notation L := (Z.of_nat (length fmt)).
  Hypothesis FIMG : (AddrAU.img_lo <= FMT /\ FMT + L + 1 <= AddrAU.img_hi)%Z.
  Hypothesis FSH : shclean m FMT (FMT + L + 1) FRLO FRHI.
  Hypothesis RFS : rng RNG (shad FRLO) (shad FRHI - shad FRLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).

  Notation W := [(bv_unsigned sp + -2320, bv_unsigned sp)]%Z.
  Notation SAVES := [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Notation PAT := 12297829382473034410%Z.
  Notation POST := (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).

  (** the frame while the loop runs: the saved registers, the low cells (the ctx and the stack-trace buffer pointer),
      the unused stack between, the stack below; memory changed only in W *)
  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -104) SAVES
    /\ (exists cs, rw_cells asegs mc (bv_unsigned sp + -2240) cs /\ cells_size cs = 24%nat)
    /\ stk asegs mc (bv_unsigned sp + -2176) (bv_unsigned sp + -104)
    /\ stk asegs mc lo (bv_unsigned sp + -2240)
    /\ munch W m mc /\ wmono asegs m mc /\ mem_inv asegs mc /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2320 /\ 17594333495296 <= lo /\ bv_unsigned sp < 2^64
     /\ AddrAU.img_lo <= FMT /\ FMT + L + 1 <= AddrAU.img_hi /\ 0 <= L)%Z.
  Lemma BL_ok : BL.
  Proof.
    unfold BL. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R.
    destruct ST as (L0 & _). unfold KHIGH in KLO. lia.
  Qed.

  Lemma NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) (zb fmt).
  Proof.
    unfold zb. apply Forall_map. eapply Forall_impl; [|exact FC]. intros c Hc. cbv beta in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. lia.
  Qed.

  Ltac hide_sec :=
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in FB; change (?P) with (sf_hide P) in LAY;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
  Ltac inv_open H := let cs := fresh "cs" in destruct H as (FRT & (cs & FRL & FRLs) & STM & ST1 & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1).
  Ltac prep IV :=
    inv_open IV;
    let B := fresh "B" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]);
    hide_sec.
  Ltac inv_close :=
    split; [eassumption|]; split; [eexists; split; eassumption|]; repeat (split; [eassumption|]); eassumption.

  (** a format byte, read in a later memory *)
  Lemma fmt_rd : forall mc (i : Z) b, mem_inv asegs mc -> munch W m mc ->
    nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat i) = Some b -> (0 <= i)%Z ->
    ov_read_bytes asegs mc (wa (FMT + i)) 1 = Some [b].
  Proof.
    intros mc i b MIc MUc Hn Hi. pose proof BL_ok as B; unfold BL in B.
    eapply u8ro_read; [| exact Hn | exact Hi | reflexivity].
    eapply bytes_at_transport; [exact FB | exact MUc |]. rewrite length_app, zb_length; cbn [length disjoint_from]. lia.
  Qed.

  Ltac br CC := let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; clear -K CC; lia); [clear K].
  (** a branch side that contradicts its condition K, the masks and the 2^64 wrap undone *)
  Ltac kz K := exfalso; try unfold S_FLAGS in *; try change 18446744073709551615 with (Z.ones 64) in K;
    rewrite ?Z.land_ones in K by lia; try change (2 ^ 64) with 18446744073709551616 in K; Z.div_mod_to_equations; lia.

  Ltac norm_stk H tgt :=
    lazymatch type of H with stk _ _ _ ?hi =>
      replace hi with tgt in H by (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia) end.

  (** the epilogue, _ZL13printf_commonPvPKcS_+0x8ec: any directive cells *)
  Lemma L_exit : forall mc dcs, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    forall y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                              y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x8ec))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc dcs IV DIR SZ. intros. prep IV.
    do 16 zstep.
    pose proof (stk_release _ _ _ _ _ ST1 FRL ltac:(lia)) as SK1. rewrite FRLs in SK1. norm_stk SK1 (bv_unsigned sp + -2216)%Z.
    pose proof (stk_release _ _ _ _ _ SK1 DIR ltac:(lia)) as SK2. rewrite SZ in SK2. norm_stk SK2 (bv_unsigned sp + -2176)%Z.
    pose proof (stk_merge _ _ _ _ _ SK2 STM ltac:(lia)) as SK3.
    pose proof (stk_release _ _ _ _ _ SK3 FRT ltac:(lia)) as SK4. norm_stk SK4 (bv_unsigned sp).
    replace (bv_unsigned sp + -2320)%Z with (bv_unsigned sp - 2320)%Z in MU1 by lia.
    finish.
  Qed.

  (** the read check of the format and its NUL, [FMT, FMT + L + 1), from _ZL13printf_commonPvPKcS_+0x5c (strlen returned L) to _ZL13printf_commonPvPKcS_+0xa8:
      L >= 64 goes to __asan_region_is_poisoned; otherwise the two shadow words, then (either nonzero) the bytes *)
  Definition FK (Q : machine_state -> Prop) (mc : word -> option byte) : Prop :=
    forall (mc' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      munch [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
      stk asegs mc' lo (bv_unsigned sp + -2240) ->
      evtF asegs RNG Q (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp s1 y10 y11 y12 y13 y14 y15 y16 y17
                                (Z_to_bv 64 (L + 1)) (Z_to_bv 64 FMT) s4 a2 s6 a0 (Z_to_bv 64 (bv_unsigned sp + -2184))
                                s9 s10 s11 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0xa8))) fc None mc' (seg_rom asegs)).

  Lemma fchk : forall Q (mc : word -> option byte) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    mem_inv asegs mc -> stk asegs mc lo (bv_unsigned sp + -2240) -> unpoisoned mc FMT (FMT + L + 1) ->
    wr_at asegs mc (shad FRLO) (shad FRHI - shad FRLO) -> rt_got mc -> rt_shbase mc -> rt_layout mc ->
    FK Q mc ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp s1 (Z_to_bv 64 L) x11 x12 x13 x14 x15 x16 x17
                              s2 (Z_to_bv 64 FMT) s4 a2 s6 a0 (Z_to_bv 64 (bv_unsigned sp + -2184)) s9 s10 s11 x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x5c))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 MIc STc UD WRD GOTc SHBc LAYc K. unfold FK in K.
    pose proof BL_ok as B; unfold BL in B.
    destruct FSH as (_ & (R1 & R2 & R3 & R4 & R5 & R6) & _ & ABD).
    unfold KHIGH in KLO.
    pose proof (munch_refl [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc) as MU0. pose proof (wmono_refl asegs mc) as WM0.
    assert (SHB8 : 2147450880 <= shad FRLO) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (RSTKc : rng RNG lo (bv_unsigned sp + -2240 - lo)) by (eapply rng_sub'; [exact RSTK | lia]).
    clear MI ST GOT SHB LAY FB.
    zs. zs. rewrite ?zb_lxor_ones by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear - K1 B. lia. }
    zs. zs. if_cases K2; zify_cond K2.
    - (* L >= 64: __asan_region_is_poisoned(FMT, L + 1) *)
      zs. if_cases K3; zify_cond K3; [|exfalso; clear - K3 B; lia].
      zs. zs. zs.
      remember (Z_to_bv 64 (bv_unsigned sp + -2240)) as spw eqn:Espw.
      assert (Hspw : bv_unsigned spw = bv_unsigned sp + -2240) by (subst spw; apply unsigned_lit; lia).
      assert (ABD2 : app_blk FMT (FMT + (L + 1))) by (replace (FMT + (L + 1)) with (FMT + L + 1) by lia; exact ABD).
      assert (UD2 : unpoisoned mc FMT (FMT + (L + 1))) by (replace (FMT + (L + 1)) with (FMT + L + 1) by lia; exact UD).
      call rip_spec.
      all: rewrite ?Hspw, ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (eapply rng_sub'; [exact RSTK | lia])
                 | (eapply rng_sub'; [exact RFS | rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia])
                 | (unfold KHIGH; lia) | lia
                 | match goal with |- ?g => idtac "RIP-OPEN:" g; fail 1 end ].
      zs. if_litF.
      rewrite ?Hspw in *. subst spw. eapply K; eassumption.
    - (* L < 64: the two shadow words *)
      assert (SD1 : 0 <= Z.shiftr FMT 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SD2 : 0 <= Z.shiftr (FMT + L) 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (L64 : L < 64) by (clear - K2; lia).
      do 10 zs.
      try replace (L + FMT) with (FMT + L) by lia. zsimp.
      assert (LM2 : Z.land (2147450880 + Z.shiftr (FMT + L) 3) 18446744073709551615 = 2147450880 + Z.shiftr (FMT + L) 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      assert (LM1 : Z.land (2147450880 + Z.shiftr FMT 3) 18446744073709551615 = 2147450880 + Z.shiftr FMT 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      rewrite ?LM1, ?LM2. clear LM1 LM2.
      change 18446744073709551608 with (2^64 - 2^3). rewrite !land_align_down by lia. zsimp.
      destruct (shadow_probe8 asegs mc FRLO FRHI FMT WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc FRLO FRHI (FMT + L) WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      assert (AC1 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr FMT 3 - (2147450880 + Z.shiftr FMT 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RFS eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 B L64; Z.div_mod_to_equations; lia).
      assert (AC2 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (FMT + L) 3 - (2147450880 + Z.shiftr (FMT + L) 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RFS eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 B L64; Z.div_mod_to_equations; lia).
      do 4 zs.
      if_cases K5; zify_cond K5.
      + (* the bytes *)
        destruct (unpoisoned_check_rd asegs mc FMT (FMT + L + 1) (FMT + L) 1 UD ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(clear - B; Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
        unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
        assert (AC3 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (FMT + L) 3), 1%nat))
          by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RFS eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
              change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 B L64; Z.div_mod_to_equations; lia).
        zs. rewrite ?sxb_sval. do 5 zs.
        rewrite land7_mod. rewrite (aip_zero ((FMT + L) mod 8) (sval b2)) by (clear - CK2 SR2 B; Z.div_mod_to_equations; lia).
        zs. if_cases K6; zify_cond K6.
        * (* one granule *)
          zs. zs. if_litF. eapply K; eassumption.
        * (* the shadow bytes before the last granule's, all zero *)
          assert (SL : 0 <= Z.shiftr FMT 3 /\ Z.shiftr FMT 3 * 8 <= FMT /\ Z.shiftr (FMT + L) 3 * 8 <= FMT + L)
            by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - B; Z.div_mod_to_equations; lia).
          clear P1 P2 AC1 AC2.
          remember (2147450880 + Z.shiftr FMT 3) as c0 eqn:Ec0.
          assert (HC0 : 2147450880 + Z.shiftr FMT 3 <= c0 < 2147450880 + Z.shiftr (FMT + L) 3) by (subst c0; lia).
          clear Ec0 K6.
          generalize (Z_to_bv 64 (sval b2)) as y14.
          remember (Z.to_nat (2147450880 + Z.shiftr (FMT + L) 3 - c0)) as k eqn:Hk.
          revert c0 Hk HC0. induction k as [|k IH]; intros c0 Hk HC0 y14; [exfalso; lia|].
          pose proof (unpoisoned_full_rd asegs mc FMT (FMT + L + 1) c0 UD ltac:(unfold shad, ASHOFF; lia)
                        ltac:(unfold ASHOFF; clear - HC0 SL; lia)) as RDc.
          assert (ACc : acc_in RNG (Z_to_bv 64 c0, 1%nat))
            by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RFS eq_refl eq_refl); unfold shad, ASHOFF;
                clear - HC0 R1 R2 R3 R4 R5 R6 B L64; rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *;
                Z.div_mod_to_equations; lia).
          zs. zs. zs. zs.
          if_cases K7; zify_cond K7.
          -- apply IH; lia.
          -- zs. zs. if_litF. eapply K; eassumption.
      + (* both words zero *) eapply K; eassumption.
  Qed.

  (** the loop head _ZL13printf_commonPvPKcS_+0x114, the format pointer at FMT + i, the va pointer aq *)
  Definition lregs (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 : word) (p aq : word) (y22 y28 y29 y30 y31 : word) :=
    mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp y5 y6 y7 sp y9 y10 y11 y12 y13 y14 y15 y16 y17
        (Z_to_bv 64 10) p (Z_to_bv 64 AddrAU.a__ZL13printf_commonPvPKcS__3) aq y22 (Z_to_bv 64 9) (Z_to_bv 64 (bv_unsigned sp + -2184))
        (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) y28 y29 y30 y31.

  (** the entry: an empty format ends here; otherwise _ZL13printf_commonPvPKcS_+0x114 at the format's first byte *)
  Lemma L_entryG :
    (0 < L -> forall mc dj, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) [CB 40 dj] ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + 0)) a2 y22 y28 y29 y30 y31)
                             F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs))) ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrAU.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    intros KL.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof BL_ok as B; unfold BL in B.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2320) 2320) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof FB as FBc. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof LAY as LAYc.
    pose proof ST as ST0.
    assert (FBL : (FMT + Z.of_nat (length (zb fmt ++ [Z_to_bv 8 0])) <= AddrAU.img_hi)%Z) by (rewrite length_app, zb_length; cbn [length]; lia).
    pose proof (zb_length fmt) as FBZ.
    hide_sec.
    subst a1.
    carve_frame 104%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2176) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    carve_frame 40%nat ST1. carve_frame 24%nat ST1.
    do 8 zstep. do 8 zstep. do 6 zstep. zstep.
    call istrlen_spec; [ exact MIc | rewrite unsigned_lit by lia; exact FBc | exact NOZ
                       | rewrite unsigned_lit, zb_length by lia; eapply rng_sub'; [exact RI| lia] | ].
    rewrite ?zb_length.
    (* the format's read check *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      destruct FSH as (UD0 & HULL0 & WR0 & AB0);
      assert (UD1 : unpoisoned mm FMT (FMT + L + 1))
        by (eapply unpoisoned_munch; [exact UD0 | exact MU |]; destruct HULL0 as (H1 & H2 & H3 & H4 & H5 & H6);
            cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF, KEND in *; Z.div_mod_to_equations; lia);
      pose proof (wr_at_transport _ _ _ _ _ WR0 WM) as WR1
    end.
    eapply fchk; [eassumption | eassumption | exact UD1 | exact WR1 | eassumption | eassumption | eassumption |].
    unfold FK. intros mc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' ST'.
    lazymatch type of MU' with munch _ ?mm _ => transport_after_call asegs mm mc' MU' WM'; clear MU' WM' end.
    clear UD1 WR1.
    (* _ZL13printf_commonPvPKcS_+0x80: the ctx store and the first byte *)
    zs. zs. zs.
    destruct (Nat.eq_dec (length fmt) 0) as [L0|L0].
    - (* the empty format: straight to the epilogue *)
      assert (E0 : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat 0) = Some (Z_to_bv 8 0))
        by (destruct fmt; [reflexivity | cbn in L0; lia]).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        pose proof (fmt_rd mc 0 _ MIc MUc E0 ltac:(lia)) as RD0; rewrite Z.add_0_r in RD0 end end.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      eapply L_exit; [ | eassumption | reflexivity].
      split; [eassumption|]. split; [eexists; split; [eassumption | reflexivity]|]. repeat (split; [eassumption|]). eassumption.
    - (* _ZL13printf_commonPvPKcS_+0xec at the first byte *)
      destruct (nth_error fmt 0) as [c0|] eqn:EF; [|apply nth_error_None in EF; lia].
      assert (HC0 : 0 < c0 < 256) by (eapply (proj1 (Forall_forall _ _) FC); eapply nth_error_In; exact EF).
      assert (E0 : nth_error (zb fmt ++ [Z_to_bv 8 0]) 0 = Some (Z_to_bv 8 c0))
        by (rewrite nth_error_app1 by (rewrite zb_length; lia); unfold zb; rewrite nth_error_map, EF; reflexivity).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        pose proof (fmt_rd mc 0 _ MIc MUc E0 ltac:(lia)) as RD0; rewrite Z.add_0_r in RD0 end end.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br HC0.
      do 17 zs.
      replace (Z_to_bv 64 FMT) with (Z_to_bv 64 (FMT + 0)) by (f_equal; lia).
      eapply KL; [lia | | eassumption].
      split; [eassumption|]. split; [eexists; split; [eassumption | reflexivity]|]. repeat (split; [eassumption|]). eassumption.
  Qed.

  Notation dcells1 :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** _ZL13printf_commonPvPKcS_+0xec -> _ZL13printf_commonPvPKcS_+0x140: the directive memset to zero, argIdx = precisionIdx = -1 (u2's L_head) *)
  Lemma L_head : forall Q mc dcs p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    (forall mc', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcells1 ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc dcs p aq IV DIR SZ K. intros. unfold lregs. prep IV.
    destruct (rw_cells_forget _ _ _ _ DIR) as [dj DJ]. rewrite SZ in DJ. clear DIR.
    do 5 zs. do 5 zs.
    destruct (u8arr_of_chunk _ _ _ _ DJ) as (dj2 & DA & DL). cbn in DL. clear DJ.
    call imemset_specZ; [ exact MI1 | exact DA | rewrite DL; reflexivity | lia | lia | lia | cbv; discriminate | ].
    match goal with H : u8arr asegs ?mc _ _ |- _ => rewrite ?unsigned_lit in H by lia;
      apply rw_cells_of_u8arr in H; recell H 0%nat 1%nat (zcells0 : list cell); rename H into DIR end.
    zs.
    eapply K. 2:{ exact DIR. }
    split; [exact FRT|]. split; [eexists; split; [exact FRL | exact FRLs]|]. repeat (split; [assumption|]). assumption.
  Qed.

  Lemma fmt_char : forall mc (i : Z), mem_inv asegs mc -> munch W m mc -> (0 <= i < L)%Z ->
    exists c, nth_error fmt (Z.to_nat i) = Some c /\ (0 < c < 256)%Z /\
              ov_read_bytes asegs mc (wa (FMT + i)) 1 = Some [Z_to_bv 8 c].
  Proof.
    intros mc i MIc MUc Hi.
    destruct (nth_error fmt (Z.to_nat i)) as [c|] eqn:E. 2:{ exfalso. apply nth_error_None in E. lia. }
    exists c. split; [reflexivity|]. split.
    { eapply (proj1 (Forall_forall _ _) FC). eapply nth_error_In; exact E. }
    eapply fmt_rd; [exact MIc | exact MUc | | lia].
    rewrite nth_error_app1 by (rewrite zb_length; lia). unfold zb. rewrite nth_error_map, E. reflexivity.
  Qed.

  (** _ZL13printf_commonPvPKcS_+0x118: k bytes, none '%' (nor NUL) *)
  Lemma L_skip : forall Q mc (k : nat) (i : Z) aq,
    mem_inv asegs mc -> munch W m mc -> (0 <= i)%Z -> (i + Z.of_nat k <= L)%Z ->
    (forall j c, (Z.to_nat i <= j < Z.to_nat i + k)%nat -> nth_error fmt j = Some c -> c <> 37%Z) ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + (i + Z.of_nat k))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc k. induction k as [|k IH]; intros i aq MIc MUc Hi Hk NP K; intros.
    - specialize (K y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31).
      rewrite Z.add_0_r in K. exact K.
    - pose proof BL_ok as B; unfold BL in B. unfold lregs.
      destruct (fmt_char mc i MIc MUc ltac:(lia)) as (c & Hn & RB & RD).
      assert (NP0 : c <> 37%Z) by (eapply NP; [|exact Hn]; lia).
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear -K1 NP0 RB. lia. }
      zs. if_cases K2; zify_cond K2. { exfalso. clear -K2 RB. lia. }
      zs. zs. zs.
      replace (FMT + i + 1)%Z with (FMT + (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [exact MIc | exact MUc | lia | lia | | ].
      { intros j c' Hj Hc'. eapply NP; [|exact Hc']. lia. }
      intros. replace (i + 1 + Z.of_nat k)%Z with (i + Z.of_nat (S k))%Z by lia. apply K.
  Qed.

  (** _ZL13printf_commonPvPKcS_+0x118 at the format's NUL, the directive zero: to the epilogue (u2's L_last) *)
  Lemma L_nul : forall mc aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + L)) aq y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc aq IV DIR. intros. unfold lregs. pose proof IV as IV0. prep IV.
    assert (HL : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0))
      by (rewrite nth_error_app2 by (rewrite zb_length; lia); rewrite zb_length, Nat2Z.id, Nat.sub_diag; reflexivity).
    assert (CC : True) by exact I.
    pose proof (fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC. zs. br CC.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC. zs.
    zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC.
    eapply L_exit; [exact IV0 | exact DIR | reflexivity].
  Qed.

  (** _ZL13printf_commonPvPKcS_+0xe4, after a directive, at FMT + i: the NUL ends the walk, any other byte starts the next round at _ZL13printf_commonPvPKcS_+0x114 *)
  Lemma L_next : forall mc dcs (i : Z) aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat -> (0 <= i <= L)%Z ->
    (i < L ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                             F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x114))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + i)) aq y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc (seg_rom asegs)).
  Proof.
    intros mc dcs i aq IV DIR SZ Hi K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct (Z.eq_dec i L) as [EL|NL].
    - subst i.
      assert (HL : nth_error (zb fmt ++ [Z_to_bv 8 0]) (Z.to_nat L) = Some (Z_to_bv 8 0))
        by (rewrite nth_error_app2 by (rewrite zb_length; lia); rewrite zb_length, Nat2Z.id, Nat.sub_diag; reflexivity).
      pose proof (fmt_rd mc L (Z_to_bv 8 0) MI1 MU1 HL ltac:(lia)) as RD.
      zs. cbv beta. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      eapply L_exit; [exact IV0 | exact DIR | exact SZ].
    - destruct (fmt_char mc i MI1 MU1 ltac:(lia)) as (c & Hn & RB & RD).
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br RB.
      unfold lregs in K. apply K. lia.
  Qed.

  (* ================================================================= *)
  (** ** a directive: the format bytes, by position in fmt ++ [0] *)
  (* ================================================================= *)
  Definition seg (k : nat) (xs : list Z) : Prop :=
    forall j x, nth_error xs j = Some x -> nth_error (fmt ++ [0]) (k + j) = Some x.

  Lemma seg_cons : forall k x xs, seg k (x :: xs) -> nth_error (fmt ++ [0]) k = Some x /\ seg (S k) xs.
  Proof.
    intros k x xs H. split.
    - rewrite <- (Nat.add_0_r k). apply H. reflexivity.
    - intros j y Hy. replace (S k + j)%nat with (k + S j)%nat by lia. apply H. exact Hy.
  Qed.

  Lemma seg_app : forall k xs ys, seg k (xs ++ ys) -> seg k xs /\ seg (k + length xs) ys.
  Proof.
    intros k xs ys H. split.
    - intros j x Hx. apply H. rewrite nth_error_app1; [exact Hx|]. apply nth_error_Some. congruence.
    - intros j y Hy. replace (k + length xs + j)%nat with (k + (length xs + j))%nat by lia. apply H.
      rewrite nth_error_app2 by lia. replace (length xs + j - length xs)%nat with j by lia. exact Hy.
  Qed.

  Lemma fmt0_range : forall j c, nth_error (fmt ++ [0]) j = Some c -> (0 <= c < 256)%Z /\ (j <= length fmt)%nat.
  Proof.
    intros j c H. destruct (Nat.lt_ge_cases j (length fmt)) as [Lt|Ge].
    - rewrite nth_error_app1 in H by lia. split; [|lia].
      pose proof (proj1 (Forall_forall _ _) FC c (nth_error_In _ _ H)) as Hc. cbv beta in Hc. lia.
    - rewrite nth_error_app2 in H by lia. destruct (j - length fmt)%nat as [|n] eqn:E; cbn in H; [|destruct n; discriminate].
      injection H as <-. lia.
  Qed.

  Lemma fmt_rdZ : forall mc (k : nat) c, mem_inv asegs mc -> munch W m mc -> nth_error (fmt ++ [0]) k = Some c ->
    ov_read_bytes asegs mc (wa (FMT + Z.of_nat k)) 1 = Some [Z_to_bv 8 c].
  Proof.
    intros mc k c MIc MUc H. eapply fmt_rd; [exact MIc | exact MUc | | lia]. rewrite Nat2Z.id. apply nth_zb_app. exact H.
  Qed.

  (** the format byte at position k, read in the current memory *)
  Ltac frd k c Hn :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch goal with MUc : munch _ m mc, MIc : mem_inv _ mc |- _ =>
        let H := fresh "RD" in pose proof (fmt_rdZ mc k c MIc MUc Hn) as H end end.

  Lemma seg_firstn : forall xs k, seg k xs -> firstn (length xs) (skipn k (fmt ++ [0])) = xs.
  Proof.
    intros xs k H. apply nth_error_ext. intros n. rewrite nth_error_firstn, nth_error_skipn.
    destruct (Nat.ltb_spec n (length xs)) as [Lt|Ge].
    - destruct (nth_error xs n) as [x|] eqn:E; [exact (H _ _ E)|]. apply nth_error_None in E. lia.
    - symmetry. apply nth_error_None. exact Ge.
  Qed.

  Lemma fmt_seg_bytes : forall mc k xs, munch W m mc -> xs <> [] -> seg k xs -> bytes_at asegs mc (FMT + Z.of_nat k) (zb xs).
  Proof.
    intros mc k xs MUc NE H. pose proof BL_ok as B; unfold BL in B.
    assert (FBm0 : bytes_at asegs mc FMT (zb fmt ++ [Z_to_bv 8 0])).
    { eapply bytes_at_transport; [exact FB | exact MUc |]. rewrite length_app, zb_length; cbn [length disjoint_from]. lia. }
    assert (FBm : bytes_at asegs mc FMT (zb (fmt ++ [0]))) by (unfold zb in *; rewrite map_app; exact FBm0).
    destruct xs as [|x xs']; [congruence|].
    assert (Hk : (k < length (fmt ++ [0%Z]))%nat) by (apply nth_error_Some; rewrite (proj1 (seg_cons _ _ _ H)); discriminate).
    rewrite <- (firstn_skipn k (zb (fmt ++ [0]))) in FBm. apply (proj1 (bytes_at_app _ _ _ _ _)) in FBm.
    destruct FBm as [_ F2]. rewrite length_firstn, zb_length in F2. replace (Nat.min k (length (fmt ++ [0]))) with k in F2 by lia.
    rewrite <- (firstn_skipn (length (x :: xs')) (skipn k (zb (fmt ++ [0])))) in F2.
    apply (proj1 (bytes_at_app _ _ _ _ _)) in F2. destruct F2 as [F2 _].
    unfold zb in F2 |- *. rewrite skipn_map, firstn_map, (seg_firstn _ _ H) in F2. exact F2.
  Qed.

  (** the param-index test's digit loop, _ZL13printf_commonPvPKcS_+0x18c: a1 at FMT + k, digits [ds] there, then [c] (neither a digit nor '$') *)
  Lemma L_dl1 : forall Q mc (ds : list Z) (k : nat) c p aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z -> c <> 36%Z ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1ac))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 (Z_to_bv 64 (FMT + Z.of_nat k)) y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x18c))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c p aq MIc MUc H DG ND N36 K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      if_cases K1; zify_cond K1. { exfalso. clear - K1 ND Rc. change 18446744073709551615 with (Z.ones 64) in K1.
        rewrite ?Z.land_ones in K1 by lia. change (2 ^ 64) with 18446744073709551616 in K1. Z.div_mod_to_equations. lia. }
      zs. zs. if_cases K2; zify_cond K2; [|exfalso; clear - K2 N36; lia].
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      if_cases K1; zify_cond K1; [|exfalso; clear - K1 Hd; change 18446744073709551615 with (Z.ones 64) in K1;
        rewrite ?Z.land_ones in K1 by lia; change (2 ^ 64) with 18446744073709551616 in K1; Z.div_mod_to_equations; lia].
      rewrite ?unsigned_lit by lia.
      replace (FMT + Z.of_nat k + 1)%Z with (FMT + Z.of_nat (S k))%Z by lia.
      eapply IH; eassumption.
  Qed.

  Notation dcellsB beg :=
    ([C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 0);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** _ZL13printf_commonPvPKcS_+0x118 at a '%' (FMT + i), the next byte c1 neither '%' nor NUL; ASan's "n$" test: a digit c1 starts a run of
      digits [ds] (worth at most INT_MAX) followed by a byte [c] that is not '$'. To _ZL13printf_commonPvPKcS_+0x1ac at FMT + i + 1. *)
  Lemma L_pct : forall Q mc (i : nat) c1 aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    seg i [37; c1] -> c1 <> 37%Z -> c1 <> 0%Z ->
    ((48 <= c1 <= 57)%Z -> exists ds c, seg (S i) (ds ++ [c]) /\ ds <> [] /\ Forall (fun d => 48 <= d <= 57)%Z ds
                                 /\ ~ (48 <= c <= 57)%Z /\ c <> 36%Z /\ (dval 0 ds <= 2147483647)%Z) ->
    (forall mc', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsB (FMT + Z.of_nat i)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i + 1)) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1ac))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc i c1 aq IV DIR H N37 N0 HD K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 _].
    destruct (fmt0_range _ _ H1) as [Rc1 Li1].
    pose proof (fmt_rdZ mc i 37 MI1 MU1 H0) as RD0.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
    zs. frd (S i) c1 H1. replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z in RD by lia.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br N37. zs. br N0.
    zs. zs. zs. if_cases K1; zify_cond K1.
    - (* not a digit: no "n$" *)
      eapply K; [ | eassumption]. inv_close.
    - (* a digit: internal_atoll, then the digit loop; the byte after the run is not '$' *)
      assert (DG1 : (48 <= c1 <= 57)%Z).
      { clear - K1 Rc1. change 18446744073709551615 with (Z.ones 64) in K1. rewrite ?Z.land_ones in K1 by lia.
        change (2 ^ 64) with 18446744073709551616 in K1. Z.div_mod_to_equations. lia. }
      destruct (HD DG1) as (ds & c & HS & NE & DGs & NDc & N36 & VB).
      pose proof (seg_app _ _ _ HS) as [_ HSc]. destruct (seg_cons _ _ _ HSc) as [HSc0 _].
      destruct (fmt0_range _ _ HSc0) as [Rc Lc].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
        pose proof (fmt_seg_bytes mc (S i) (ds ++ [c]) MUc ltac:(destruct ds; discriminate) HS) as BYS end end.
      unfold zb in BYS. rewrite map_app in BYS. fold (zb ds) in BYS. cbn [map] in BYS.
      replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z in BYS by lia.
      zs. zs.
      call iatoll_spec.
      all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (unfold zlength; eapply rng_sub'; [exact RI | lia])
                 | lia
                 | match goal with |- ?g => idtac "ATOLL-OPEN:" g; fail 1 end ].
      zs.
      replace (FMT + Z.of_nat i + 1)%Z with (FMT + Z.of_nat (S i))%Z by lia.
      eapply (L_dl1 Q _ ds (S i) c); [eassumption | eassumption | exact HS | exact DGs | exact NDc | exact N36 |].
      intros. replace (FMT + Z.of_nat (S i))%Z with (FMT + Z.of_nat i + 1)%Z by lia.
      eapply K; [inv_close | eassumption].
  Qed.

  Lemma istrchr_none : forall A str c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c str = None -> istrchr_res A str c = 0%Z.
  Proof. intros A str c H. unfold istrchr_res. rewrite H. reflexivity. Qed.
  Lemma istrchr_some : forall A str c i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c str = Some i -> istrchr_res A str c = (A + Z.of_nat i)%Z.
  Proof. intros A str c i H. unfold istrchr_res. rewrite H. reflexivity. Qed.

  (** the premises of the runtime's string calls (u2's prem) *)
  Ltac prem :=
    lazymatch goal with
    | |- evtF _ _ _ _ => idtac
    | |- mem_inv _ _ => first [assumption | eassumption | idtac "prem: mem_inv"; fail]
    | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by lia; prem
    | |- stk _ _ _ _ => first [assumption | eassumption | idtac "prem: stk"; fail]
    | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte _ _ = _ => first [eassumption | idtac "prem: find_byte"; fail]
    | |- rw_cells _ _ _ _ => first [eassumption | idtac "prem: rw_cells"; fail]
    | |- u8arr _ _ _ _ => first [eassumption | idtac "prem: u8arr"; fail]
    | |- bytes_at _ _ _ _ => first [eassumption | first [apply flags_bytes | apply jzt_bytes | apply ccss_bytes | apply aefg_bytes | apply dioux_bytes | apply cs_bytes | apply csb_bytes | apply ss_bytes | idtac "prem: bytes_at"; fail]; assumption]
    | |- Forall _ _ => first [exact flags_noz | exact jzt_noz | exact ccss_noz | exact aefg_noz | exact dioux_noz | exact cs_noz | exact csb_noz | exact ss_noz | assumption | idtac "prem: Forall"; fail]
    | |- _ = Z_to_bv 64 _ => first [reflexivity | idtac "prem: eq"; fail]
    | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RI | cbn; unfold sf_hide in *; lia] | eapply rng_sub'; [exact RSTK | unfold sf_hide in *; lia] | idtac "prem: rng"; fail ]
    | |- ?g => unfold sf_hide in *; first [lia | cbv; discriminate | cbn; lia | idtac "prem: other" g; fail]
    end.

  (** the flags loop, _ZL13printf_commonPvPKcS_+0x1b0: s3 at FMT + k, a2 = s3 - 1; the flag bytes [fl], then [c] (no flag, not NUL); to _ZL13printf_commonPvPKcS_+0x1cc
      with s3 one past [c], s1 = s3 - 2 and a0 = 0 *)
  Lemma L_flags : forall Q mc dcs (fl : list Z) (k : nat) c aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcs -> cells_size dcs = 40%nat ->
    seg k (fl ++ [c]) -> Forall (fun f => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte f B_FLAGS <> None) fl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS = None -> c <> 0%Z ->
    (forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat (k + length fl) - 1)) (Z_to_bv 64 0)
                                 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat (k + length fl) + 1)) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1cc))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat k)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1b0))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc dcs fl. induction fl as [|f fl IH]; intros k c aq IV DIR SZ H FF NFc N0 K; intros; unfold lregs;
      pose proof IV as IV0; prep IV.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MI1 MU1 H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem.
      rewrite (istrchr_none _ _ _ NFc).
      zs. zs. zs. if_litF.
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rf Lk].
      inversion FF as [|? ? HFf FF']; subst.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte f B_FLAGS) as [ix|] eqn:EF; [|congruence].
      assert (N0f : f <> 0%Z) by (intro E; subst f; cbv in EF; discriminate).
      pose proof (fmt_rdZ mc k f MI1 MU1 H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem.
      rewrite (istrchr_some _ _ _ _ EF).
      assert (IXB : (Z.of_nat ix < 7)%Z) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte_Some in EF; destruct EF as [EF _]; cbn in EF; lia).
      zs. zs. zs. if_cases K1; zify_cond K1; [|clear - K1 IXB; kz K1].
      rewrite ?unsigned_lit by lia.
      replace (FMT + Z.of_nat k + 1)%Z with (FMT + Z.of_nat (S k))%Z by lia.
      replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k) c aq); [inv_close | exact DIR | exact SZ | exact H2 | exact FF' | exact NFc | exact N0 |].
      intros. replace (S k + length fl)%nat with (k + length (f :: fl))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the width's digit loop, _ZL13printf_commonPvPKcS_+0x214: s1 one before FMT + k, digits [ds] there, then [c]; to _ZL13printf_commonPvPKcS_+0x228 with a0 = c and
      s1 = s3 at [c] *)
  Lemma L_dl2 : forall Q mc (ds : list Z) (k : nat) c aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z ->
    (forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) (Z_to_bv 64 c) y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 p y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x214))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c aq MIc MUc H DG ND K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 ND Rc; kz K1|].
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat k)%Z by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 Hd; kz K1].
      rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      try replace (FMT + Z.of_nat k)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k)); [exact MIc | exact MUc | exact H2 | exact DG' | exact ND |].
      intros. replace (S k + length ds)%nat with (k + length (d :: ds))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the precision's digit loop, _ZL13printf_commonPvPKcS_+0x3bc: s3 one before FMT + k, digits [ds] there, then [c]; to _ZL13printf_commonPvPKcS_+0x288 with s6 = s3
      at [c] *)
  Lemma L_dl3 : forall Q mc (ds : list Z) (k : nat) c aq,
    mem_inv asegs mc -> munch W m mc ->
    seg k (ds ++ [c]) -> Forall (fun d => 48 <= d <= 57)%Z ds -> ~ (48 <= c <= 57)%Z ->
    (forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) aq (Z_to_bv 64 (FMT + Z.of_nat (k + length ds))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat k - 1)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x3bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc ds. induction ds as [|d ds IH]; intros k c aq MIc MUc H DG ND K; intros; unfold lregs;
      pose proof BL_ok as B; unfold BL in B.
    - destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      pose proof (fmt_rdZ mc k c MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 ND Rc; kz K1|].
      zs.
      cbn [length] in K. rewrite Nat.add_0_r in K. rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat k)%Z by lia.
      apply K.
    - destruct (seg_cons _ _ _ H) as [H1 H2]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      inversion DG as [|? ? Hd DG']; subst.
      pose proof (fmt_rdZ mc k d MIc MUc H1) as RD.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 Hd; kz K1].
      rewrite ?unsigned_lit by lia.
      try replace (FMT + Z.of_nat k - 1 + 1)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      try replace (FMT + Z.of_nat k)%Z with (FMT + Z.of_nat (S k) - 1)%Z by lia.
      eapply (IH (S k)); [exact MIc | exact MUc | exact H2 | exact DG' | exact ND |].
      intros. replace (S k + length ds)%nat with (k + length (d :: ds))%nat by (cbn [length]; lia). apply K.
  Qed.

  (** the directive's 40 bytes: field width, precision, argIdx/precisionIdx (-1), begin, end, the two star flags, the
      two length-modifier bytes, the conversion character *)
  Notation dcellsW fw fp beg en lm0 lm1 t :=
    ([C4 fw; C4 fp; C8 (Z_to_bv 64 18446744073709551615); C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 en);
     C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 lm0; C1 lm1; C1 t; CB 3 (repeat (Z_to_bv 8 0) 3)]) (only parsing).

  (** _ZL13printf_commonPvPKcS_+0x1a4 -> _ZL13printf_commonPvPKcS_+0x228: the byte after the flags (at FMT + p) is not '*'; the width digits [wd] (worth at most
      INT_MAX) through internal_atoll and the digit loop; [c2] after them *)
  Lemma L_wid : forall Q mc (p : nat) (wd : list Z) c2 beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsB beg) ->
    seg p (wd ++ [c2]) -> Forall (fun d => 48 <= d <= 57)%Z wd -> ~ (48 <= c2 <= 57)%Z -> c2 <> 42%Z ->
    (dval 0 wd <= 2147483647)%Z ->
    (forall mc' fw, INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
       forall y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 (Z_to_bv 64 c2) y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (p + length wd))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 (Z_to_bv 64 (FMT + Z.of_nat p - 1)) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat p + 1)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x1cc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc p wd c2 beg aq IV DIR H DG ND N42 VB K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct wd as [|d wd'].
    - (* no width *)
      destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rc Lk].
      frd p c2 H1. try replace (FMT + Z.of_nat p)%Z with (FMT + Z.of_nat p + 1 + -1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br N42.
      zs. zs. frd p c2 H1.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
      if_cases K1; zify_cond K1; [|clear - K1 ND Rc; kz K1].
      cbn [length] in K. rewrite Nat.add_0_r in K.
      eapply K; [inv_close | eassumption].
    - (* the width digits: internal_atoll, the field width stored, the digit loop *)
      inversion DG as [|? ? Hd DG']; subst.
      destruct (seg_cons _ _ _ H) as [H1 _]. destruct (fmt0_range _ _ H1) as [Rd Lk].
      pose proof (seg_app _ _ _ H) as [_ HSc]. destruct (seg_cons _ _ _ HSc) as [HSc0 _].
      destruct (fmt0_range _ _ HSc0) as [Rc Lc].
      frd p d H1. try replace (FMT + Z.of_nat p)%Z with (FMT + Z.of_nat p + 1 + -1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br Hd.
      zs. zs. frd p d H1.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
      if_cases K1; zify_cond K1; [clear - K1 Hd; kz K1|].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
        pose proof (fmt_seg_bytes mc p ((d :: wd') ++ [c2]) MUc ltac:(discriminate) H) as BYS end end.
      unfold zb in BYS. rewrite map_app in BYS. fold (zb (d :: wd')) in BYS. cbn [map] in BYS.
      zs. zs.
      call iatoll_spec.
      all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI | discriminate
                 | (constructor; assumption)
                 | (unfold zlength; eapply rng_sub'; [exact RI | lia])
                 | lia
                 | match goal with |- ?g => idtac "ATOLL-OPEN:" g; fail 1 end ].
      zs.
      eapply (L_dl2 Q _ (d :: wd') p c2 aq); [eassumption | eassumption | exact H | constructor; assumption | exact ND |].
      intros. eapply K; [inv_close | eassumption].
  Qed.

  Definition pval (pdo : option (list Z)) : Z := match pdo with Some pd => dval 0 pd | None => 0 end.
  Definition plen (pdo : option (list Z)) : nat := match pdo with Some pd => S (length pd) | None => 0 end.
  Definition pc2 (pdo : option (list Z)) (c4 : Z) : Z := match pdo with Some _ => 46 | None => c4 end.
  Definition pseg (q : nat) (pdo : option (list Z)) (c4 : Z) : Prop :=
    match pdo with
    | None => seg q [c4] /\ c4 <> 46%Z
    | Some pd => seg q (46 :: pd ++ [c4]) /\ Forall (fun d => 48 <= d <= 57)%Z pd /\ (dval 0 pd <= 2147483647)%Z
    end.

  (** _ZL13printf_commonPvPKcS_+0x200 -> _ZL13printf_commonPvPKcS_+0x288: no precision (a0 not '.'), or '.' and its digits [pd] (worth at most INT_MAX, possibly
      none) through internal_atoll and the digit loop; [c4] after, neither a digit nor '*' *)
  Lemma L_prc : forall Q mc (q : nat) (pdo : option (list Z)) c4 fw beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 0) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    pseg q pdo c4 -> ~ (48 <= c4 <= 57)%Z -> c4 <> 42%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 (pval pdo)) beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                                 (Z_to_bv 64 (FMT + Z.of_nat (q + plen pdo))) y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 (Z_to_bv 64 (pc2 pdo c4)) y11 y12 y13 y14 y15 y16 y17
                              (Z_to_bv 64 (FMT + Z.of_nat q)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x228))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc q pdo c4 fw beg aq IV DIR PS ND N42 K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    destruct pdo as [pd|]; cbn [pc2 pval plen pseg] in *.
    - (* '.' *)
      destruct PS as (H & DG & VB).
      destruct (seg_cons _ _ _ H) as [_ H1]. pose proof (seg_app _ _ _ H1) as [_ HSc]. destruct (seg_cons _ _ _ HSc) as [HSc0 _].
      destruct (fmt0_range _ _ HSc0) as [Rc Lc].
      zs. zs. if_litF.
      destruct pd as [|d pd'].
      + (* no digits: the precision stays 0 *)
        cbn [app] in H1. destruct (seg_cons _ _ _ H1) as [H3 _].
        frd (S q) c4 H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br N42.
        zs. zs. frd (S q) c4 H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
        if_cases K1; zify_cond K1; [|clear - K1 ND Rc; kz K1].
        cbn [length] in K. replace (q + 1)%nat with (S q) in K by lia.
        replace (FMT + Z.of_nat q + 1)%Z with (FMT + Z.of_nat (S q))%Z by lia.
        eapply K; [inv_close | eassumption].
      + (* the digits: internal_atoll, the precision stored, the digit loop *)
        inversion DG as [|? ? Hd DG']; subst.
        destruct (seg_cons _ _ _ H1) as [H3 _]. destruct (fmt0_range _ _ H3) as [Rd Ld].
        frd (S q) d H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. br Hd.
        zs. zs. frd (S q) d H3. replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in RD by lia.
        zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs.
        if_cases K1; zify_cond K1; [clear - K1 Hd; kz K1|].
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => lazymatch goal with MUc : munch _ m mc |- _ =>
          pose proof (fmt_seg_bytes mc (S q) ((d :: pd') ++ [c4]) MUc ltac:(discriminate) H1) as BYS end end.
        unfold zb in BYS. rewrite map_app in BYS. fold (zb (d :: pd')) in BYS. cbn [map] in BYS.
        replace (FMT + Z.of_nat (S q))%Z with (FMT + Z.of_nat q + 1)%Z in BYS by lia.
        zs. zs.
        call iatoll_spec.
        all: rewrite ?unsigned_lit by lia.
        all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI | discriminate
                   | (constructor; assumption)
                   | (unfold zlength; eapply rng_sub'; [exact RI | lia])
                   | lia
                   | match goal with |- ?g => idtac "ATOLL-OPEN:" g; fail 1 end ].
        zs.
        replace (FMT + Z.of_nat q)%Z with (FMT + Z.of_nat (S q) - 1)%Z by lia.
        eapply (L_dl3 Q _ (d :: pd') (S q) c4 aq); [eassumption | eassumption | exact H1 | constructor; assumption | exact ND |].
        intros. replace (S q + length (d :: pd'))%nat with (q + S (length (d :: pd')))%nat by lia.
        eapply K; [inv_close | eassumption].
    - (* no '.' *)
      destruct PS as (H & N46). destruct (seg_cons _ _ _ H) as [H3 _]. destruct (fmt0_range _ _ H3) as [Rc _].
      zs. zs. if_cases K1; zify_cond K1; [|clear - K1 N46 Rc; kz K1].
      zs. rewrite Nat.add_0_r in K. eapply K; [inv_close | eassumption].
  Qed.

  Definition lmb (lmn k : nat) : byte := if Nat.leb k lmn then Z_to_bv 8 108 else Z_to_bv 8 0.

  (** _ZL13printf_commonPvPKcS_+0x260 -> _ZL13printf_commonPvPKcS_+0x2bc: [lmn] (at most two) 'l's at FMT + r, then the conversion character [t] (not in "jztLq",
      not 'l', 'h' or NUL): the length modifier, the end pointer and the conversion stored *)
  Lemma L_lenc : forall Q mc (r lmn : nat) t fw fp beg aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg 0 (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 0)) ->
    (lmn <= 2)%nat -> seg r (repeat 108%Z lmn ++ [t]) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_JZT = None -> t <> 108%Z -> t <> 104%Z -> (0 < t < 256)%Z ->
    (forall mc', INV mc' ->
       rw_cells asegs mc' (bv_unsigned sp + -2216)
         (dcellsW fw fp beg (FMT + Z.of_nat (r + lmn + 1)) (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (r + lmn + 1))) aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq
                              (Z_to_bv 64 (FMT + Z.of_nat r)) y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x288))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc r lmn t fw fp beg aq IV DIR Hl H JZ N108 N104 Rt K. intros. unfold lregs. pose proof IV as IV0. prep IV.
    assert (CC : (0 < t < 256 /\ t <> 108 /\ t <> 104)%Z) by lia.
    destruct lmn as [|[|[|lmn]]]; [ | | | lia]; cbn [repeat app lmb Nat.leb] in *.
    - (* no 'l' *)
      destruct (seg_cons _ _ _ H) as [H0 _].
      frd r t H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ JZ).
      frd r t H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. br CC. zs. zs. br CC.
      frd r t H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs. br CC.
      replace (FMT + Z.of_nat (r + 0 + 1))%Z with (FMT + Z.of_nat r + 1)%Z in K by lia.
      eapply K; [inv_close | eassumption].
    - (* "l" *)
      destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 _].
      assert (JL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 108 B_JZT = None) by reflexivity.
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ JL).
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. if_litF.
      zs. frd (S r) t H1. replace (FMT + Z.of_nat (S r))%Z with (FMT + Z.of_nat r + 1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. br CC.
      zs. frd (S r) t H1. replace (FMT + Z.of_nat (S r))%Z with (FMT + Z.of_nat r + 1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs. br CC.
      replace (FMT + Z.of_nat (r + 1 + 1))%Z with (FMT + Z.of_nat r + 2)%Z in K by lia.
      eapply K; [inv_close | eassumption].
    - (* "ll" *)
      destruct (seg_cons _ _ _ H) as [H0 H1']. destruct (seg_cons _ _ _ H1') as [H1 H2']. destruct (seg_cons _ _ _ H2') as [H2 _].
      assert (JL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 108 B_JZT = None) by reflexivity.
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs.
      call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ JL).
      frd r 108%Z H0. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. if_litF.
      zs. frd (S r) 108%Z H1. replace (FMT + Z.of_nat (S r))%Z with (FMT + Z.of_nat r + 1)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. if_litF.
      zs. zs. zs.
      frd (S (S r)) t H2. replace (FMT + Z.of_nat (S (S r)))%Z with (FMT + Z.of_nat r + 2)%Z in RD by lia.
      zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. zs. br CC.
      replace (FMT + Z.of_nat (r + 2 + 1))%Z with (FMT + Z.of_nat r + 3)%Z in K by lia.
      eapply K; [inv_close | eassumption].
  Qed.

  (** the integer conversions d i u x X *)
  Definition iconvc (t : Z) : Prop := t = 100%Z \/ t = 105%Z \/ t = 117%Z \/ t = 120%Z \/ t = 88%Z.
  Lemma ifacts : forall t, iconvc t ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_CCSS = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_AEFG = None /\ (exists ix, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_DIOUX = Some ix)
    /\ (58 <= t < 256)%Z /\ t <> 109%Z /\ t <> 110%Z /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_JZT = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_FLAGS = None.
  Proof.
    intros t [-> | [-> | [-> | [-> | ->]]]]; repeat split; try (cbv; reflexivity); try lia; eexists; cbv; reflexivity.
  Qed.

  (** from format_get_value_size's return (_ZL13printf_commonPvPKcS_+0x38c) to _ZL13printf_commonPvPKcS_+0x10c: not 'n', not a string, not a float, the size 4 or 8:
      aq + 8 *)
  Ltac cint_tail CC NF4 K DIR DIR2 DIR3 :=
    repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 AddrAU.f__ZN11__sanitizer15internal_strchrEPKci) _ _ _ _) => fail | _ => zs; cbv beta; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia; try br CC end);
    call istrchr_spec; [ prem .. | ];
    rewrite (istrchr_none _ _ _ NF4);
    let hd10c := eval vm_compute in (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c) in repeat (lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 hd10c) _ _ _ _) => fail | _ => zs; try br CC end);
    chunk_join DIR DIR2; chunk_join DIR DIR3;
    unfold lregs in K; eapply K; [ inv_close | exact DIR | reflexivity ].

  (** _ZL13printf_commonPvPKcS_+0x294 -> _ZL13printf_commonPvPKcS_+0x10c for d i u x X (after 0, 1 or 2 'l's): format_get_value_size gives 4 or 8, the value is
      skipped (aq + 8) *)
  Lemma L_cint : forall Q mc (lmn : nat) t fw fp beg en p aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw fp beg en (lmb lmn 1) (lmb lmn 2) (Z_to_bv 8 t)) ->
    (lmn <= 2)%nat -> iconvc t ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc lmn t fw fp beg en p aq IV DIR Hl HC K. intros. unfold lregs. prep IV.
    destruct (ifacts _ HC) as (NF3 & NF4 & (ix & HF) & CR & N109 & N110 & _).
    pose proof (conj CR (conj N109 N110)) as CC.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem.
    rewrite (istrchr_none _ _ _ NF3).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs. zs. zs. zs.
    chunk_split DIR 8%nat DIR2. chunk_split DIR2 1%nat DIR3.
    destruct (Nat.eq_dec lmn 0) as [L0|L0].
    - (* no 'l': 4 *)
      subst lmn. cbn [lmb Nat.leb] in DIR2, DIR3.
      call_sp fgvs_spec. all: prem.
      cint_tail CC NF4 K DIR DIR2 DIR3.
    - (* 'l' or "ll": 8 *)
      replace (lmb lmn 1) with (Z_to_bv 8 108) in DIR2 by (unfold lmb; destruct (Nat.leb_spec 1 lmn); [reflexivity | lia]).
      call_sp fgvs_spec8. all: prem.
      cint_tail CC NF4 K DIR DIR2 DIR3.
  Qed.

  (** the %s read check of [S, S + N), 1 <= N, from _ZL13printf_commonPvPKcS_+0x530 (s6 = S, s7 = N) to _ZL13printf_commonPvPKcS_+0x10c: N >= 65 goes to
      __asan_region_is_poisoned; otherwise the two shadow words, then (either nonzero) the bytes *)
  Lemma rchk : forall Q (mc : word -> option byte) (S N SRLO SRHI : Z) p aq
                      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    (1 <= N <= 2^40)%Z -> (65536 <= S /\ S + N <= 2^47)%Z ->
    (SRLO <= S /\ S + N <= SRHI /\ SRLO mod 64 = 0 /\ SRHI mod 64 = 0 /\ 0 <= SRLO /\ SRHI <= KEND)%Z ->
    app_blk S (S + N) -> rng RNG (shad SRLO) (shad SRHI - shad SRLO) ->
    mem_inv asegs mc -> stk asegs mc lo (bv_unsigned sp + -2240) -> unpoisoned mc S (S + N) ->
    wr_at asegs mc (shad SRLO) (shad SRHI - shad SRLO) -> rt_got mc -> rt_shbase mc -> rt_layout mc ->
    (forall (mc' : word -> option byte) (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
       munch [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
       stk asegs mc' lo (bv_unsigned sp + -2240) ->
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (Z_to_bv 64 10) p (Z_to_bv 64 AddrAU.a__ZL13printf_commonPvPKcS__3) aq (Z_to_bv 64 S) (Z_to_bv 64 N)
                              (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37) x28 x29 x30 x31)
                         F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x530))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc S N SRLO SRHI p aq x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
      HN HS (R1 & R2 & R3 & R4 & R5 & R6) ABD RSH MIc STc UD WRD GOTc SHBc LAYc K.
    pose proof BL_ok as B; unfold BL in B.
    unfold KHIGH in KLO.
    pose proof (munch_refl [(bv_unsigned sp + -2320, bv_unsigned sp + -2240)] mc) as MU0. pose proof (wmono_refl asegs mc) as WM0.
    assert (SHB8 : 2147450880 <= shad SRLO) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    clear MI ST GOT SHB LAY FB.
    zs. rewrite ?zb_lxor_ones by lia. zs. if_cases K1; zify_cond K1. { exfalso. clear - K1 HS. lia. }
    zs. zs. zs. if_cases K2; zify_cond K2.
    - (* N >= 65: __asan_region_is_poisoned(S, N) *)
      zs. if_cases K3; zify_cond K3; [|exfalso; clear - K3 HN; lia].
      zs. zs. zs.
      remember (Z_to_bv 64 (bv_unsigned sp + -2240)) as spw eqn:Espw.
      assert (Hspw : bv_unsigned spw = bv_unsigned sp + -2240) by (subst spw; apply unsigned_lit; lia).
      call rip_spec.
      all: rewrite ?Hspw, ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (eapply rng_sub'; [exact RSTK | lia])
                 | (eapply rng_sub'; [exact RSH | rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia])
                 | (unfold KHIGH; lia) | lia
                 | match goal with |- ?g => idtac "RIP2-OPEN:" g; fail 1 end ].
      zs. if_litF. zs. zs.
      rewrite ?Hspw in *. subst spw. eapply K; eassumption.
    - (* N <= 64: the two shadow words *)
      assert (N64 : N <= 64).
      { clear - K2 HN. change 18446744073709551615 with (Z.ones 64) in K2. rewrite ?Z.land_ones in K2 by lia.
        change (2 ^ 64) with 18446744073709551616 in K2. Z.div_mod_to_equations. lia. }
      assert (SD1 : 0 <= Z.shiftr S 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SD2 : 0 <= Z.shiftr (S + N + -1) 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      do 11 zs. zsimp.
      assert (LM2 : Z.land (2147450880 + Z.shiftr (S + N + -1) 3) 18446744073709551615 = 2147450880 + Z.shiftr (S + N + -1) 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      assert (LM1 : Z.land (2147450880 + Z.shiftr S 3) 18446744073709551615 = 2147450880 + Z.shiftr S 3)
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
      rewrite ?LM1, ?LM2. clear LM1 LM2.
      change 18446744073709551608 with (2^64 - 2^3). rewrite !land_align_down by lia. zsimp.
      destruct (shadow_probe8 asegs mc SRLO SRHI S WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc SRLO SRHI (S + N + -1) WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      assert (AC1 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr S 3 - (2147450880 + Z.shiftr S 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HN HS N64; Z.div_mod_to_equations; lia).
      assert (AC2 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3 - (2147450880 + Z.shiftr (S + N + -1) 3) mod 8), 8%nat))
        by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
            change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HN HS N64; Z.div_mod_to_equations; lia).
      do 4 zs.
      if_cases K5; zify_cond K5.
      + (* both words zero *) zs. zs. eapply K; eassumption.
      + (* the bytes *)
        destruct (unpoisoned_check_rd asegs mc S (S + N) (S + N + -1) 1 UD ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(clear - HS; Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
        unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
        assert (AC3 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (S + N + -1) 3), 1%nat))
          by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia;
              change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HN HS N64; Z.div_mod_to_equations; lia).
        zs. rewrite ?sxb_sval. do 5 zs.
        rewrite land7_mod. rewrite (aip_zero ((S + N + -1) mod 8) (sval b2)) by (clear - CK2 SR2 HS; Z.div_mod_to_equations; lia).
        zs. if_cases K6; zify_cond K6.
        * (* one granule *)
          zs. zs. if_litF. zs. zs. eapply K; eassumption.
        * (* the shadow bytes before the last granule's, all zero *)
          assert (SL : 0 <= Z.shiftr S 3 /\ Z.shiftr S 3 * 8 <= S /\ Z.shiftr (S + N + -1) 3 * 8 <= S + N + -1)
            by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - HS HN; Z.div_mod_to_equations; lia).
          clear P1 P2 AC1 AC2.
          remember (2147450880 + Z.shiftr S 3) as c0 eqn:Ec0.
          assert (HC0 : 2147450880 + Z.shiftr S 3 <= c0 < 2147450880 + Z.shiftr (S + N + -1) 3) by (subst c0; lia).
          clear Ec0 K6.
          generalize (Z_to_bv 64 (sval b2)) as y14.
          remember (Z.to_nat (2147450880 + Z.shiftr (S + N + -1) 3 - c0)) as k eqn:Hk.
          revert c0 Hk HC0. induction k as [|k IH]; intros c0 Hk HC0 y14; [exfalso; lia|].
          pose proof (unpoisoned_full_rd asegs mc S (S + N) c0 UD ltac:(unfold shad, ASHOFF; lia)
                        ltac:(unfold ASHOFF; clear - HC0 SL; lia)) as RDc.
          assert (ACc : acc_in RNG (Z_to_bv 64 c0, 1%nat))
            by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RSH eq_refl eq_refl); unfold shad, ASHOFF;
                clear - HC0 R1 R2 R3 R4 R5 R6 HN HS N64; rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *;
                Z.div_mod_to_equations; lia).
          zs. zs. zs. zs.
          if_cases K7; zify_cond K7.
          -- apply IH; lia.
          -- zs. zs. if_litF. zs. zs. eapply K; eassumption.
  Qed.

  Lemma sfactsG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_CCSS = Some 2%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_CS = None /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_CSB = Some 1%nat
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte 115 B_SS = Some 0%nat.
  Proof. repeat split; cbv; reflexivity. Qed.

  Lemma NOZ_of : forall s, Forall (fun c => 0 < c < 256)%Z s -> Forall (fun b : byte => bv_unsigned b <> 0%Z) (zb s).
  Proof.
    intros s H. unfold zb. apply Forall_map. eapply Forall_impl; [|exact H]. intros c Hc. cbv beta in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. lia.
  Qed.

  Lemma sx32_small : forall v, (0 <= v < 2^31)%Z -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
  Proof. intros v Hv. unfold sx32. rewrite unsigned_lit by lia. rewrite SysStep.swrap32_small by lia. reflexivity. Qed.

  (** _ZL13printf_commonPvPKcS_+0x294 -> _ZL13printf_commonPvPKcS_+0x10c for %s: the pointer [w] from the va cell at aq (aq + 8), a string there (its bytes, NUL and
      shadow clean); its length by internal_strlen, or by internal_strnlen when the precision is positive; then the
      read check of what printf will read *)
  Lemma L_cstr : forall Q mc fw (fpv : Z) beg en p aq (w : word) (s : list Z) SRLO SRHI,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) (dcellsW fw (Z_to_bv 64 fpv) beg en (Z_to_bv 8 0) (Z_to_bv 8 0) (Z_to_bv 8 115)) ->
    (0 <= fpv <= 2147483647)%Z ->
    bytes_at asegs mc (bv_unsigned aq) (le8 w) -> rng RNG (bv_unsigned aq) 8 ->
    bytes_at asegs mc (bv_unsigned w) (zb s ++ [Z_to_bv 8 0]) -> Forall (fun c => 0 < c < 256)%Z s ->
    (65536 <= bv_unsigned w /\ bv_unsigned w + Z.of_nat (length s) + 1 <= 2^47)%Z ->
    rng RNG (bv_unsigned w) (Z.of_nat (length s) + 1) -> (Z.of_nat (length s) + 1 <= 2^40)%Z ->
    shclean mc (bv_unsigned w) (bv_unsigned w + Z.of_nat (length s) + 1) SRLO SRHI ->
    rng RNG (shad SRLO) (shad SRHI - shad SRLO) ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p (Z_to_bv 64 (bv_unsigned aq + 8)) y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 p aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x2bc))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc fw fpv beg en p aq w s SRLO SRHI IV DIR Hfp VAB RVA BYS FCs SA RWS LNS SHs RSs K. intros. unfold lregs.
    pose proof IV as IV0. prep IV.
    destruct sfactsG as (F3 & F4 & F5 & F6).
    assert (CC : True) by exact I.
    pose proof (bytes_at_bound _ _ _ _ VAB) as VB. rewrite length_le8 in VB.
    pose proof (bytes_at_ov_read _ _ _ _ 0 8 VAB ltac:(rewrite length_le8; lia)) as RDQ0.
    change (firstn 8 (skipn (0 : nat) (le8 w))) with (le8 w) in RDQ0. rewrite Z.add_0_r in RDQ0.
    assert (RDQ : ov_read_bytes asegs mc aq 8 = Some (le8 w)).
    { rewrite <- RDQ0. f_equal. unfold wa. rewrite Z_to_bv_bv_unsigned. reflexivity. }
    clear RDQ0.
    pose proof (NOZ_of _ FCs) as NOZs.
    recell DIR 2%nat 1%nat [C4 (Z_to_bv 64 4294967295); C4 (Z_to_bv 64 4294967295)].
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. change (sx32 (Z_to_bv 64 4294967295)) with (Z_to_bv 64 (-1)). zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC. zs. zs. zs.
    call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F3). rewrite ?unsigned_lit by (unfold S_CCSS; lia).
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_none _ _ _ F4).
    zs. zs. zs. try br CC.
    zs. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F5). rewrite ?unsigned_lit by (unfold S_CSB; lia).
    zs. zs. try br CC. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. zs.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. zs. call istrchr_spec. all: prem. rewrite (istrchr_some _ _ _ _ F6).
    rewrite ?unsigned_lit by (unfold S_SS; lia).
    zs. try br CC. zs.
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. zs. try br CC.
    zs. zs. try br CC. zs. try br CC.
    (* the pointer, aq + 8, not NULL, the precision not starred *)
    destruct SHs as (US & (H1 & H2 & H3 & H4 & H5 & H6) & WRs & ABs).
    zs. zs. zs. if_cases K1; zify_cond K1; [exfalso; clear - K1 SA; lia|].
    zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.unsigned_lit8 by lia. zs. try br CC.
    zs. rewrite sx32_small by lia. zs.
    (* the read check, its continuation: INV and the directive back *)
    assert (KR : forall (Nr : Z) mc0 (x9 x10 x11 x12 x13 x14 x15 x16 x17 x1 x5 x6 x7 x28 x29 x30 x31 : word),
      (1 <= Nr <= Z.of_nat (length s) + 1)%Z -> munch W m mc0 -> mc0 = mc ->
      evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2240)) gp tp x5 x6 x7 sp x9 x10 x11 x12 x13 x14 x15 x16 x17
                                (Z_to_bv 64 10) p (Z_to_bv 64 AddrAU.a__ZL13printf_commonPvPKcS__3) (Z_to_bv 64 (bv_unsigned aq + 8)) (Z_to_bv 64 (bv_unsigned w))
                                (Z_to_bv 64 Nr) (Z_to_bv 64 (bv_unsigned sp + -2184)) (Z_to_bv 64 PAT) (Z_to_bv 64 (-1)) (Z_to_bv 64 37)
                                x28 x29 x30 x31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x530))) fc None mc0 (seg_rom asegs))).
    { intros Nr mc0 ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? HNr MU0 ->.
      eapply (rchk Q mc (bv_unsigned w) Nr SRLO SRHI p).
      all: first [ lia | eassumption | exact RI
                 | (split; lia)
                 | (repeat split; lia)
                 | (eapply app_blk_sub; [exact ABs | lia | lia | lia])
                 | (eapply unpoisoned_sub; [exact US | lia | lia])
                 | idtac ].
      intros mc' y1' y5' y6' y7' y9' y10' y11' y12' y13' y14' y15' y16' y17' y22' y28' y29' y30' y31' MU' WM' MI' ST'.
      lazymatch type of MU' with munch _ ?mm _ => transport_after_call asegs mm mc' MU' WM'; clear MU' WM' end.
      unfold lregs in K. eapply K; [inv_close | eassumption | reflexivity]. }
    if_cases K2; zify_cond K2.
    - (* precision 0: internal_strlen; the string and its NUL *)
      assert (E0 : fpv = 0%Z) by (clear - K2 Hfp; lia). subst fpv.
      zs. zs.
      call istrlen_spec. all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption
                 | (rewrite zb_length; eapply rng_sub'; [exact RWS | lia])
                 | match goal with |- ?g => idtac "STRLEN-OPEN:" g; fail 1 end ].
      rewrite zb_length.
      zs. rewrite <- (Z_to_bv_bv_unsigned w).
      eapply KR; [lia | eassumption | reflexivity].
    - (* precision > 0: internal_strnlen(s, precision) *)
      zs. zs.
      call istrnlen_spec. all: rewrite ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | reflexivity | lia
                 | (rewrite zb_length; eapply rng_sub'; [exact RWS | lia])
                 | match goal with |- ?g => idtac "STRNLEN-OPEN:" g; fail 1 end ].
      rewrite zb_length.
      zs. rewrite sx32_small by lia. zs. zs. zs.
      rewrite <- (Z_to_bv_bv_unsigned w).
      eapply KR; [ | eassumption | reflexivity].
      destruct (Z.ltb_spec (Z.min (Z.of_nat (length s)) fpv) fpv); cbn [Z.b2z]; lia.
  Qed.

  (* ================================================================= *)
  (** ** one directive, as Common/PrintfL parses it *)
  (* ================================================================= *)
  Lemma flag_find_all : forallb (fun c => Bool.eqb (MD.is_flagc c) (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS with Some _ => true | None => false end))
                                (map Z.of_nat (seq 0 256)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma flag_find : forall c, (0 <= c < 256)%Z -> (MD.is_flagc c = true <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS <> None).
  Proof.
    intros c Hc. pose proof (proj1 (forallb_forall _ _) flag_find_all c) as H.
    assert (Hin : In c (map Z.of_nat (seq 0 256))).
    { replace c with (Z.of_nat (Z.to_nat c)) by lia. apply in_map. apply in_seq. lia. }
    specialize (H Hin). apply Bool.eqb_prop in H.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c B_FLAGS); rewrite H; split; intros; try congruence; reflexivity.
  Qed.

  Lemma skipn_nth_cons : forall (l : list Z) i x, nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
  Proof.
    induction l as [|y l IH]; intros [|i] x H; cbn in H |- *; try discriminate.
    - injection H as ->. reflexivity.
    - exact (IH i x H).
  Qed.

  Lemma seg_of_skipn : forall k xs r, skipn k (fmt ++ [0]) = xs ++ r -> seg k xs.
  Proof.
    intros k xs r H j x Hx. rewrite <- nth_error_skipn, H. rewrite nth_error_app1; [exact Hx|].
    apply nth_error_Some. congruence.
  Qed.

  Lemma tconv_facts : forall t, MD.sconvc t \/ iconvc t ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte t B_JZT = None /\ t <> 108%Z /\ t <> 104%Z /\ (0 < t < 256)%Z /\ t <> 42%Z /\ t <> 46%Z /\ t <> 36%Z
    /\ ~ (48 <= t <= 57)%Z.
  Proof.
    unfold MD.sconvc, iconvc. intros t [-> | [-> | [-> | [-> | [-> | ->]]]]]; repeat split; try (cbv; reflexivity); lia.
  Qed.

  Lemma conv_ok_shape : forall u ty n t sr, MD.conv_ok u ty n t -> sr = skipn n u ->
    (1 <= n <= 3)%nat /\ u = repeat 108%Z (n - 1) ++ t :: sr.
  Proof.
    intros u ty n t sr C ->. destruct C as [(-> & r & -> & _) | [(-> & r & -> & _) | (-> & r & -> & _)]];
      (split; [lia | reflexivity]).
  Qed.

  Lemma L_dir : forall Q mc (i : nat) d sr cnt a pr w aq,
    INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    nth_error (fmt ++ [0]) i = Some 37%Z ->
    (match skipn (S i) (fmt ++ [0]) with [] => true | c2 :: _ => (c2 =? 37)%Z end) = false ->
    PM.parse_dir (skipn (S i) (fmt ++ [0])) = Some (d, sr) ->
    PM.conv_pieces cnt d a = Some pr ->
    pc_argH RNG m (bv_unsigned sp) w a ->
    bytes_at asegs m (bv_unsigned aq) (le8 w) -> (bv_unsigned aq + 8 <= lo \/ bv_unsigned sp <= bv_unsigned aq)%Z ->
    rng RNG (bv_unsigned aq) 8 ->
    (forall mc' dcs', INV mc' -> rw_cells asegs mc' (bv_unsigned sp + -2216) dcs' -> cells_size dcs' = 40%nat ->
       forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
       evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 (Z_to_bv 64 (FMT + Z.of_nat (length (fmt ++ [0%Z]) - length sr))) (Z_to_bv 64 (bv_unsigned aq + 8))
                                 y22 y28 y29 y30 y31)
                           F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x10c))) fc None mc' (seg_rom asegs))) ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG Q (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i)) aq y22 y28 y29 y30 y31)
                       F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc i d sr cnt a pr w aq IV DIR H37 N3737 PD CP PA VB VSEP VR K. intros.
    pose proof BL_ok as B; unfold BL in B.
    remember (skipn (S i) (fmt ++ [0])) as sd eqn:ES2.
    assert (SK : forall k, skipn (S i + k) (fmt ++ [0]) = skipn k sd) by (intros; subst sd; rewrite skipn_skipn; f_equal; lia).
    assert (Li : (S i <= length (fmt ++ [0%Z]))%nat) by (pose proof (proj1 (nth_error_Some (fmt ++ [0%Z]) i) ltac:(congruence)); lia).
    assert (LS2 : length sd = (length (fmt ++ [0%Z]) - S i)%nat) by (subst sd; apply length_skipn).
    pose proof (MD.parse_dir_shape _ _ _ PD) as SH. unfold MD.dir_shape in SH. cbv zeta in SH.
    destruct SH as ((c1 & r1 & ES1 & N42) & VW & EW & c2 & r2 & ES2' & ALT).
    set (fl := MD.flag_run sd) in *.
    set (sx1 := skipn (length fl) sd) in *.
    set (wd := MD.dig_run sx1) in *.
    assert (EFL : sd = fl ++ sx1) by apply MD.flag_run_app.
    assert (EWD : sx1 = wd ++ c2 :: r2) by (rewrite <- ES2'; apply MD.dig_run_app).
    assert (FLF : Forall (fun c => MD.is_flagc c = true) fl) by apply MD.flag_run_flags.
    assert (WDD : Forall (fun d => 48 <= d <= 57)%Z wd) by apply MD.dig_run_digits.
    assert (NDc2 : PM.is_digit c2 = false) by (eapply MD.dig_run_stop; exact ES2').
    (* the precision and the type suffix, both cases at once *)
    set (q := (S i + length fl + length wd)%nat).
    assert (SKq : skipn q (fmt ++ [0]) = c2 :: r2).
    { unfold q. replace (S i + length fl + length wd)%nat with (S i + (length wd + length fl))%nat by lia.
      rewrite SK, <- skipn_skipn. change (skipn (length fl) sd) with sx1. rewrite EWD, skipn_app, Nat.sub_diag, skipn_all. reflexivity. }
    assert (EXT : exists pdo c4 u n, pseg q pdo c4 /\ skipn (q + plen pdo) (fmt ++ [0]) = u /\ u <> [] /\ c4 = hd 0%Z u
                              /\ MD.conv_ok u (PM.d_ty d) n (PM.d_t d) /\ sr = skipn n u /\ (0 <= pval pdo <= 2147483647)%Z
                              /\ c2 = pc2 pdo c4).
    { destruct ALT as [(E46 & (c3 & r3 & ER2 & N42b) & VP & XP & EP & n & CO & ESR) | (N46 & XP & EP & n & CO & ESR)].
      - exists (Some (MD.dig_run r2)), (hd 0%Z (skipn (length (MD.dig_run r2)) r2)), (skipn (length (MD.dig_run r2)) r2), n.
        assert (Eu : r2 = MD.dig_run r2 ++ skipn (length (MD.dig_run r2)) r2) by apply MD.dig_run_app.
        assert (UNE : skipn (length (MD.dig_run r2)) r2 <> []) by (destruct CO as [(_ & ? & -> & _)|[(_ & ? & -> & _)|(_ & ? & -> & _)]]; discriminate).
        subst c2. cbn [plen pseg pval pc2].
        split; [|split; [|split; [exact UNE|split; [reflexivity|split; [exact CO|split; [exact ESR|split; [|reflexivity]]]]]]].
        + split; [|split; [apply MD.dig_run_digits | exact VP]].
          apply (seg_of_skipn _ _ (tl (skipn (length (MD.dig_run r2)) r2))). rewrite SKq. cbn [app].
          destruct (skipn (length (MD.dig_run r2)) r2) as [|c4 u'] eqn:EU; [congruence|]. cbn [hd tl]. rewrite <- app_assoc. cbn [app].
          rewrite <- Eu. reflexivity.
        + replace (q + S (length (MD.dig_run r2)))%nat with (length (MD.dig_run r2) + (1 + q))%nat by lia.
          rewrite <- skipn_skipn, <- skipn_skipn, SKq. reflexivity.
        + split; [apply dval_mono; [apply MD.dig_run_digits | lia] | exact VP].
      - rewrite ES2' in CO, ESR. exists None, c2, (c2 :: r2), n. cbn [plen pseg pval pc2]. rewrite Nat.add_0_r.
        split; [split; [apply (seg_of_skipn _ _ r2); rewrite SKq; reflexivity | exact N46]|].
        split; [exact SKq|]. split; [discriminate|]. split; [reflexivity|]. split; [exact CO|]. split; [exact ESR|]. split; [lia|reflexivity]. }
    clear ALT.
    destruct EXT as (pdo & c4 & u & n & PS & SKr & UNE & Ec4 & CO & ESR & PV & Ec2).
    destruct (conv_ok_shape _ _ _ _ _ CO ESR) as [Hn Eu].
    set (t := PM.d_t d) in *.
    pose proof (MD.conv_ok_char _ _ _ _ _ _ _ _ CO eq_refl CP) as CLS.
    assert (TC : MD.sconvc t \/ iconvc t) by (unfold MD.sconvc, MD.iconvc, iconvc in *; tauto).
    destruct (tconv_facts t TC) as (JZt & N108 & N104 & Rt & N42t & N46t & N36t & NDt).
    (* the byte after the precision: 'l' or the conversion *)
    assert (C4F : (c4 = 108 \/ c4 = t)%Z) by (rewrite Ec4, Eu; destruct (n - 1)%nat as [|[|]]; cbn; tauto).
    assert (C4N : ~ (48 <= c4 <= 57)%Z /\ c4 <> 42%Z /\ c4 <> 0%Z /\ c4 <> 36%Z) by (destruct C4F as [->| ->]; lia).
    assert (C2N : ~ (48 <= c2 <= 57)%Z /\ c2 <> 42%Z /\ c2 <> 0%Z /\ c2 <> 36%Z)
      by (rewrite Ec2; destruct pdo; cbn [pc2]; first [ (pcgH_keep_arith; lia) | lia ]).
    (* the byte after the flags: a width digit or c2 *)
    assert (SK1 : skipn (S i + length fl) (fmt ++ [0]) = c1 :: r1) by (rewrite SK; exact ES1).
    assert (NC1 : nth_error (fmt ++ [0]) (S i + length fl) = Some c1)
      by (rewrite <- (Nat.add_0_r (S i + length fl)), <- nth_error_skipn, SK1; reflexivity).
    assert (HS1 : MD.is_flagc c1 = false) by exact (MD.flag_run_stop sd c1 r1 ES1).
    assert (Ewd : MD.dig_run sx1 = wd) by reflexivity.
    assert (ESX : sx1 = c1 :: r1) by exact ES1.
    clearbody fl sx1 wd.
    assert (C1N : c1 <> 0%Z /\ c1 <> 36%Z /\ c1 <> 42%Z /\ (0 <= c1 < 256)%Z).
    { destruct (fmt0_range _ _ NC1) as [R _].
      rewrite EWD in ESX. destruct wd as [|d0 wd'].
      - cbn in ESX. injection ESX as <- _. first [ (clear - R C2N; lia) | lia ].
      - cbn in ESX. injection ESX as <- _. inversion WDD; lia. }
    assert (NF1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c1 B_FLAGS = None).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte c1 B_FLAGS) eqn:EF; [|reflexivity]. exfalso.
      pose proof (proj2 (flag_find c1 ltac:(lia)) ltac:(rewrite EF; discriminate)) as HF. congruence. }
    (* the byte after the '%', and ASan's n$ test *)
    assert (HSD : exists c1h sdr, sd = c1h :: sdr) by (destruct sd as [|c1h sdr]; [rewrite ESX in EFL; destruct fl; cbn in EFL; discriminate EFL | eauto]).
    destruct HSD as (c1h & sdr & ESD).
    assert (C1H : c1h <> 37%Z /\ c1h <> 0%Z /\ (0 <= c1h < 256)%Z /\ ((48 <= c1h <= 57)%Z -> fl <> [] -> c1h = 48%Z) /\ (fl = [] -> c1h = c1)).
    { rewrite ESD in N3737. apply Z.eqb_neq in N3737. rewrite ESD, ESX in EFL.
      destruct fl as [|f fl'].
      - cbn in EFL. injection EFL as <- _. clear - N3737 C1N. repeat split; try lia; intros; congruence.
      - cbn in EFL. injection EFL as <- _. inversion FLF as [|? ? Hf _]; subst.
        pose proof (MD.flagc_cases _ Hf) as FC0. clear - N3737 FC0. repeat split; try lia; intros; congruence. }
    assert (SEGP : seg i [37%Z; c1h]).
    { apply (seg_of_skipn _ _ sdr). rewrite (skipn_nth_cons _ _ _ H37), <- ES2, ESD. reflexivity. }
    assert (NDS : (48 <= c1h <= 57)%Z -> exists ds c, seg (S i) (ds ++ [c]) /\ ds <> [] /\ Forall (fun d => 48 <= d <= 57)%Z ds
                                    /\ ~ (48 <= c <= 57)%Z /\ c <> 36%Z /\ (dval 0 ds <= 2147483647)%Z).
    { intros DG. exists (MD.dig_run sd).
      pose proof (MD.dig_run_app sd) as EDS.
      destruct (skipn (length (MD.dig_run sd)) sd) as [|c rr] eqn:ER.
      - exfalso. rewrite app_nil_r in EDS.
        assert (Hin : In c2 (MD.dig_run sd)) by (rewrite <- EDS, EFL, EWD; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
        pose proof (proj1 (Forall_forall _ _) (MD.dig_run_digits sd) c2 Hin) as Hc. cbv beta in Hc.
        unfold PM.is_digit in NDc2. rewrite (proj2 (Z.leb_le 48 c2) ltac:(clear - Hc; lia)), (proj2 (Z.leb_le c2 57) ltac:(clear - Hc; lia)) in NDc2. discriminate.
      - exists c. split; [apply (seg_of_skipn _ _ rr); rewrite <- ES2, <- app_assoc; exact EDS|].
        split; [rewrite ESD; cbn [MD.dig_run]; unfold PM.is_digit;
                rewrite (proj2 (Z.leb_le 48 c1h) ltac:(clear - DG; lia)), (proj2 (Z.leb_le c1h 57) ltac:(clear - DG; lia)); cbn; discriminate|].
        split; [apply MD.dig_run_digits|].
        split. { pose proof (MD.dig_run_stop _ _ _ ER) as Hd. unfold PM.is_digit in Hd. intros [H1 H2].
                 rewrite (proj2 (Z.leb_le 48 c) H1), (proj2 (Z.leb_le c 57) H2) in Hd. discriminate. }
        split.
        + rewrite EFL in ER. destruct (MD.dig_run_flags_stop _ _ _ _ FLF ER) as [HF|HF].
          * exact (MD.flagc_not36 _ HF).
          * rewrite Ewd, EWD, skipn_app, Nat.sub_diag, skipn_all in HF. cbn in HF. injection HF as <- _. clear - C2N. lia.
        + rewrite EFL. pose proof (MD.dval_dig_run_flags fl sx1 FLF) as HB. rewrite Ewd in HB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.FmtFp.INT_MAX in VW. clear - HB VW. lia. }
    (* where the directive ends *)
    assert (PE : (q + plen pdo + (n - 1) + 1 = length (fmt ++ [0%Z]) - length sr)%nat).
    { pose proof (length_skipn (q + plen pdo) (fmt ++ [0%Z])) as LK. rewrite SKr, Eu, length_app, repeat_length in LK.
      cbn [length] in LK. clear - LK Hn. lia. }
    assert (SEGF : seg (S i) (fl ++ [c1])).
    { apply (seg_of_skipn _ _ r1). rewrite <- ES2, EFL, ESX, <- app_assoc. reflexivity. }
    assert (FLB : Forall (fun f => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_irt.find_byte f B_FLAGS <> None) fl).
    { eapply Forall_impl; [|exact FLF]. intros f Hf. apply flag_find; [pose proof (MD.flagc_range _ Hf); lia | exact Hf]. }
    assert (SEGW : seg (S i + length fl) (wd ++ [c2])).
    { apply (seg_of_skipn _ _ r2). rewrite SK1, <- ESX, EWD, <- app_assoc. reflexivity. }
    assert (SEGL : seg (q + plen pdo) (repeat 108%Z (n - 1) ++ [t])).
    { apply (seg_of_skipn _ _ sr). rewrite SKr, Eu, <- app_assoc. reflexivity. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.FmtFp.INT_MAX in VW.
    eapply (L_pct Q mc i c1h aq); [exact IV | exact DIR | exact SEGP | clear - C1H; lia | clear - C1H; lia | exact NDS | ].
    intros mc1 IV1 DIR1. intros. unfold lregs. zs.
    replace (FMT + Z.of_nat i + 1)%Z with (FMT + Z.of_nat (S i))%Z by lia.
    replace (Z_to_bv 64 (FMT + Z.of_nat i)) with (Z_to_bv 64 (FMT + Z.of_nat (S i) - 1)) by (f_equal; lia).
    eapply (L_flags Q mc1 _ fl (S i) c1 aq); [exact IV1 | exact DIR1 | reflexivity | exact SEGF | exact FLB | exact NF1 | clear - C1N; lia |].
    intros.
    eapply (L_wid Q mc1 (S i + length fl) wd c2 (FMT + Z.of_nat i) aq);
      [exact IV1 | exact DIR1 | exact SEGW | exact WDD | clear - C2N; lia | clear - C2N; lia | exact VW |].
    intros mc2 fw IV2 DIR2. intros. rewrite Ec2.
    eapply (L_prc Q mc2 q pdo c4 fw (FMT + Z.of_nat i) aq); [exact IV2 | exact DIR2 | exact PS | clear - C4N; lia | clear - C4N; lia |].
    intros mc3 IV3 DIR3. intros.
    eapply (L_lenc Q mc3 (q + plen pdo) (n - 1) t fw (Z_to_bv 64 (pval pdo)) (FMT + Z.of_nat i) aq);
      [exact IV3 | exact DIR3 | clear - Hn; lia | exact SEGL | exact JZt | exact N108 | exact N104 | exact Rt |].
    intros mc4 IV4 DIR4. intros.
    rewrite <- PE in K.
    destruct CLS as [(Ept & En1 & St) | (Npt & It)].
    - (* %s: the string, from the va cell *)
      destruct (MD.conv_pieces_arg _ _ _ _ CP) as [[_ (s & ->)] | [Hty _]]; [| exfalso; unfold MD.int_ty in Hty; rewrite Ept in Hty; unfold PM.T_PTR, PM.T_INT, PM.T_UINT, PM.T_LONG, PM.T_LLONG, PM.T_ULONG, PM.T_ULLONG in Hty; clear - Hty; lia].
      cbn [pc_argH] in PA.
      (* both cases of pc_strH as one fact: below 2^47, off the frame window, its footprint *)
      assert (PAX : bytes_at asegs m (bv_unsigned w) (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256)%Z s
                    /\ (65536 <= bv_unsigned w)%Z /\ (bv_unsigned w + zlength s + 1 <= 2^47)%Z
                    /\ (bv_unsigned w + zlength s + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP \/ bv_unsigned sp <= bv_unsigned w)%Z
                    /\ rng RNG (bv_unsigned w) (zlength s + 1) /\ (zlength s + 1 <= 2^40)%Z
                    /\ exists RLO RHI, shclean m (bv_unsigned w) (bv_unsigned w + zlength s + 1) RLO RHI
                                     /\ rng RNG (shad RLO) (shad RHI - shad RLO)).
      { destruct PA as [(BY & FC' & A0' & AH' & X)|(BY & FC' & KH' & SPC & AH' & LN' & RW' & X)].
        - split; [exact BY|]. split; [exact FC'|]. split; [exact A0'|].
          split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in AH'; lia|]. split; [left; exact AH'|].
          split; [eapply rng_sub'; [exact RI| unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *; lia]|].
          split; [unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *; lia| exact X].
        - split; [exact BY|]. split; [exact FC'|]. split; [unfold KHIGH in KH'; lia|].
          split; [exact AH'|]. split; [right; exact SPC|]. split; [exact RW'|].
          split; [lia| exact X]. }
      destruct PAX as (BYs & FCs & A0s & AHs & SEPs & RWs & LNs & RLO & RHI & SHs & RRs).
      unfold MD.sconvc in St. subst n. cbn [Nat.sub lmb Nat.leb] in DIR4 |- *.
      pose proof IV4 as IV4'. destruct IV4' as (_ & _ & _ & _ & MU4 & WM4 & _).
      pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
      unfold zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *. unfold KHIGH in KLO.
      assert (VB4 : bytes_at asegs mc4 (bv_unsigned aq) (le8 w)).
      { eapply bytes_at_transport; [exact VB | exact MU4 |]. rewrite length_le8. cbn [disjoint_from]. clear - VSEP B. lia. }
      assert (BY4 : bytes_at asegs mc4 (bv_unsigned w) (zb s ++ [Z_to_bv 8 0])).
      { eapply bytes_at_transport; [exact BYs | exact MU4 |]. rewrite length_app, zb_length. cbn [length disjoint_from]. clear - SEPs B. lia. }
      assert (SH4 : shclean mc4 (bv_unsigned w) (bv_unsigned w + Z.of_nat (length s) + 1) RLO RHI).
      { eapply shclean_transport; [exact SHs | exact MU4 | exact WM4 | | lia].
        destruct SHs as (_ & (H1 & H2 & H3 & H4 & H5 & H6) & _).
        assert (SHH : (shad RHI <= 17594333495296)%Z) by (clear - H6; unfold shad, ASHOFF, KEND in *; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
        cbn [disjoint_from]. clear - SHH B. lia. }
      rewrite St in DIR4.
      eapply (L_cstr Q mc4 fw (pval pdo) (FMT + Z.of_nat i) _ _ aq w s RLO RHI);
        [exact IV4 | exact DIR4 | exact PV | exact VB4 | exact VR | exact BY4 | exact FCs | clear - A0s AHs; lia | exact RWs | exact LNs
        | exact SH4 | exact RRs |].
      intros. eapply K; eassumption.
    - (* d i u x X *)
      eapply (L_cint Q mc4 (n - 1) t fw (Z_to_bv 64 (pval pdo)) (FMT + Z.of_nat i) _ _ aq);
        [exact IV4 | exact DIR4 | clear - Hn; lia | unfold MD.iconvc, iconvc in *; exact It |].
      intros. eapply K; eassumption.
  Qed.

  (* ================================================================= *)
  (** ** the whole format: induction over printf_pieces_loop *)
  (* ================================================================= *)
  Variables (VA : Z) (slots : list word).
  Hypothesis VAB : bytes_at asegs m VA (u64s slots).
  Hypothesis SEPV : (VA + 8 * Z.of_nat (length slots) <= lo \/ bv_unsigned sp <= VA)%Z.
  Hypothesis RVA : rng RNG VA (8 * Z.of_nat (length slots)).

  Lemma slot_bytes : forall j w rest, skipn j slots = w :: rest ->
    bytes_at asegs m (VA + 8 * Z.of_nat j) (le8 w) /\ (j < length slots)%nat.
  Proof.
    intros j w rest H.
    assert (Lj : (j < length slots)%nat).
    { destruct (Nat.lt_ge_cases j (length slots)) as [L0|G]; [exact L0|]. rewrite skipn_all2 in H by lia. discriminate. }
    split; [|exact Lj].
    pose proof VAB as V. rewrite <- (firstn_skipn j slots), u64s_app, H in V. cbn [u64s] in V.
    apply (proj1 (bytes_at_app _ _ _ _ _)) in V. destruct V as [_ V].
    apply (proj1 (bytes_at_app _ _ _ _ _)) in V. destruct V as [V _].
    rewrite u64s_length, length_firstn in V. replace (Nat.min j (length slots)) with j in V by lia.
    replace (VA + Z.of_nat (8 * j))%Z with (VA + 8 * Z.of_nat j)%Z in V by lia. exact V.
  Qed.

  Lemma skipn_cons_S : forall (l : list word) j w rest, skipn j l = w :: rest -> skipn (S j) l = rest.
  Proof.
    induction l as [|x l IH]; intros [|j] w rest H; cbn in *; try discriminate.
    - injection H as _ ->. reflexivity.
    - exact (IH _ _ _ H).
  Qed.

  Lemma LOOP : forall fuel (i j : nat) (args : list PM.parg) cnt ps r,
    PM.printf_pieces_loop fuel (skipn i (fmt ++ [0%Z])) args cnt = Some (ps, r) ->
    (i <= length fmt)%nat -> pc_argsH RNG m (bv_unsigned sp) (skipn j slots) args ->
    forall mc, INV mc -> rw_cells asegs mc (bv_unsigned sp + -2216) dcells1 ->
    forall y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31,
    evtF asegs RNG POST (MS (lregs y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (FMT + Z.of_nat i))
                              (Z_to_bv 64 (VA + 8 * Z.of_nat j)) y22 y28 y29 y30 y31)
                          F (Z_to_bv 64 (addr! (AddrAU.f__ZL13printf_commonPvPKcS_ + 0x140))) fc None mc (seg_rom asegs)).
  Proof.
    induction fuel as [|fuel IH]; intros i j args cnt ps r HP Hi HA mc IV DIR; intros; [discriminate|].
    cbn [PM.printf_pieces_loop] in HP.
    destruct (skipn i (fmt ++ [0%Z])) as [|c s'] eqn:ES; [discriminate|].
    assert (NC : nth_error (fmt ++ [0%Z]) i = Some c) by (rewrite <- (Nat.add_0_r i), <- nth_error_skipn, ES; reflexivity).
    pose proof IV as IV0. destruct IV0 as (_ & _ & _ & _ & MU0 & _ & MI0 & _).
    destruct (c =? 0)%Z eqn:E0.
    - (* the NUL: the end of the format *)
      apply Z.eqb_eq in E0. subst c.
      assert (Ei : i = length fmt).
      { destruct (Nat.lt_ge_cases i (length fmt)) as [Lt|Ge]; [|lia]. exfalso.
        rewrite nth_error_app1 in NC by lia. pose proof (proj1 (Forall_forall _ _) FC _ (nth_error_In _ _ NC)) as H0.
        cbv beta in H0. lia. }
      subst i. eapply L_nul; [exact IV | exact DIR].
    - cbv zeta in HP.
      pose proof (MD.lit_run_app (c :: s')) as ELR.
      pose proof (MD.lit_run_chars (c :: s')) as LITC.
      set (lit := PM.lit_run (c :: s')) in *.
      destruct (skipn (length lit) (c :: s')) as [|cx sx] eqn:ES1; [discriminate|].
      destruct ((cx =? 37)%Z && match sx with [] => true | c2 :: _ => (c2 =? 37)%Z end)%bool eqn:EPP; [discriminate|].
      assert (SEGL : seg i lit) by (apply (seg_of_skipn _ _ (cx :: sx)); rewrite ES; exact ELR).
      destruct (0 <? zlength lit)%Z eqn:EL.
      + (* a literal run, then the rest *)
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.FmtFp.INT_MAX - cnt <? zlength lit)%Z; [discriminate|].
        destruct (PM.printf_pieces_loop fuel (cx :: sx) args (cnt + zlength lit)) as [[ps' r']|] eqn:HP'; [|discriminate].
        assert (SKL : skipn (i + length lit) (fmt ++ [0%Z]) = cx :: sx)
          by (rewrite Nat.add_comm, <- skipn_skipn, ES; exact ES1).
        assert (Hil : (i + length lit <= length fmt)%nat).
        { destruct (Nat.le_gt_cases (i + length lit) (length fmt)) as [Le|Gt]; [exact Le|exfalso].
          destruct (nth_error lit (length fmt - i)) as [x|] eqn:EX; [|apply nth_error_None in EX; lia].
          pose proof (SEGL _ _ EX) as HX. replace (i + (length fmt - i))%nat with (length fmt) in HX by lia.
          rewrite nth_error_app2, Nat.sub_diag in HX by lia. cbn in HX. injection HX as <-.
          pose proof (proj1 (Forall_forall _ _) LITC _ (nth_error_In _ _ EX)) as H0. cbv beta in H0. lia. }
        eapply (L_skip POST mc (length lit) (Z.of_nat i) (Z_to_bv 64 (VA + 8 * Z.of_nat j))); [exact MI0 | exact MU0 | lia | lia | |].
        { intros j0 c0 Hj Hc0.
          destruct (nth_error lit (j0 - i)) as [x|] eqn:EX; [|apply nth_error_None in EX; lia].
          pose proof (SEGL _ _ EX) as HX. replace (i + (j0 - i))%nat with j0 in HX by lia.
          rewrite nth_error_app1 in HX by lia. rewrite Hc0 in HX. injection HX as ->.
          pose proof (proj1 (Forall_forall _ _) LITC _ (nth_error_In _ _ EX)) as H0. cbv beta in H0. lia. }
        intros. replace (Z.of_nat i + Z.of_nat (length lit))%Z with (Z.of_nat (i + length lit)) by lia.
        eapply (IH (i + length lit)%nat j args (cnt + zlength lit) ps' r'); [rewrite SKL; exact HP' | exact Hil | exact HA | exact IV | exact DIR].
      + (* a directive: the '%' *)
        assert (LIT0 : lit = []).
        { destruct lit as [|x l']; [reflexivity|]. exfalso. unfold zlength in EL. cbn [length] in EL. apply Z.ltb_ge in EL. lia. }
        rewrite LIT0 in ES1. cbn [length skipn] in ES1. injection ES1 as <- <-.
        assert (C37 : c = 37%Z) by (destruct (MD.lit_run_nil _ _ LIT0) as [Ec|Ec]; [apply Z.eqb_neq in E0; congruence | exact Ec]).
        subst c.
        destruct (PM.parse_dir s') as [[d sr]|] eqn:PD; [|discriminate]. destruct args as [|a args']; [discriminate|].
        destruct (PM.conv_pieces cnt d a) as [[ps1 cnt']|] eqn:CP; [|discriminate].
        destruct (PM.printf_pieces_loop fuel sr args' cnt') as [[ps' r']|] eqn:HP'; [|discriminate].
        cbn [pc_argsH] in HA. destruct (skipn j slots) as [|w rest] eqn:ESJ; [destruct HA|]. destruct HA as [PA HA'].
        destruct (slot_bytes j w rest ESJ) as [VBj Lj].
        assert (SS : skipn (S i) (fmt ++ [0%Z]) = s') by (rewrite <- MD.skipn_tl, ES; reflexivity).
        pose proof (bytes_at_bound _ _ _ _ VBj) as VBb. rewrite length_le8 in VBb.
        assert (VSj : bv_unsigned (Z_to_bv 64 (VA + 8 * Z.of_nat j)) = (VA + 8 * Z.of_nat j)%Z) by (apply unsigned_lit; lia).
        cbn [andb] in EPP. rewrite Z.eqb_refl in EPP. cbn [andb] in EPP.
        eapply (L_dir POST mc i d sr cnt a (ps1, cnt') w (Z_to_bv 64 (VA + 8 * Z.of_nat j)));
          [exact IV | exact DIR | exact NC | rewrite SS; exact EPP | rewrite SS; exact PD | exact CP | exact PA
          | rewrite VSj; exact VBj | rewrite VSj; clear - SEPV Lj; lia | rewrite VSj; eapply rng_sub'; [exact RVA | clear - Lj; lia] | ].
        intros mc' dcs' IV' DIR' SZ'. intros.
        rewrite VSj.
        (* the end of the directive *)
        destruct (MD.parse_dir_skipn _ _ _ PD) as [k Ek].
        assert (S3NE : sr <> []) by (intros ->; destruct fuel; discriminate).
        assert (Ls3 : length sr = (length (fmt ++ [0%Z]) - (k + S i))%nat) by (rewrite Ek, <- SS, skipn_skipn; apply length_skipn).
        assert (Lk : (k + S i <= length (fmt ++ [0%Z]))%nat) by (destruct sr; [congruence|]; cbn in Ls3; lia).
        assert (Ei' : (length (fmt ++ [0%Z]) - length sr = k + S i)%nat) by lia.
        assert (SKi' : skipn (length (fmt ++ [0%Z]) - length sr) (fmt ++ [0%Z]) = sr) by (rewrite Ei', <- skipn_skipn, SS; symmetry; exact Ek).
        assert (Hi' : (length (fmt ++ [0%Z]) - length sr <= length fmt)%nat).
        { destruct sr; [congruence|]. cbn [length] in *. rewrite length_app in *. cbn [length] in *. lia. }
        replace (VA + 8 * Z.of_nat j + 8)%Z with (VA + 8 * Z.of_nat (S j))%Z by lia.
        eapply (L_next mc' dcs' (Z.of_nat (length (fmt ++ [0%Z]) - length sr)) _); [exact IV' | exact DIR' | exact SZ' | lia | ].
        intros Hlt. intros. eapply L_head; [exact IV' | exact DIR' | exact SZ' | ].
        intros mc'' IV'' DIR''. intros.
        eapply (IH _ (S j) args' cnt' ps' r'); [rewrite SKi'; exact HP' | exact Hi' | rewrite (skipn_cons_S _ _ _ _ ESJ); exact HA' | exact IV'' | exact DIR''].
  Qed.

  (** printf_common from its entry *)
  Variables (args0 : list PM.parg) (ps0 : list (list Z)) (r0 : Z).
  Hypothesis PP : PM.printf_pieces (fmt ++ [0%Z]) args0 = Some (ps0, r0).
  Hypothesis PA0 : pc_argsH RNG m (bv_unsigned sp) slots args0.
  Hypothesis A2 : a2 = Z_to_bv 64 VA.

  Lemma PCG_main :
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrAU.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof.
    apply L_entryG. intros HL mc dj IV DIR. intros.
    eapply L_head; [exact IV | exact DIR | reflexivity |]. intros mc' IV' DIR'. intros.
    rewrite A2. replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * Z.of_nat 0)) by (f_equal; lia).
    replace (FMT + 0)%Z with (FMT + Z.of_nat 0)%Z by lia.
    eapply (LOOP (length (fmt ++ [0%Z])) 0 0 args0 0 ps0 r0); [exact PP | lia | exact PA0 | exact IV' | exact DIR'].
  Qed.
End PCW.

(** D6A/PcgHStmtA's contract of printf_common: a %s string in the image or in HighMem *)
Theorem pcg_proofH : pcg_stmtH.
Proof.
  unfold pcg_stmtH. intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m lo A VA fmt slots args ps r A1 A2 PSTR P1 PP FPC VAB PCA SEPV VA0 VAHI MI ST LO KH ENV RI RSTK RVA.
  destruct PSTR as (FB & FC & A0 & AH & FRLO & FRHI & FSH & RFS).
  destruct ENV as (GOT & _ & SHB & _ & LAY & _).
  unfold PCG_STK, zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.StdioFiles.GLOBALS_TOP in *.
  eapply PCG_main.
  all: first [ eassumption | (split; lia) | lia ].
Qed.
End CANSEC1.
