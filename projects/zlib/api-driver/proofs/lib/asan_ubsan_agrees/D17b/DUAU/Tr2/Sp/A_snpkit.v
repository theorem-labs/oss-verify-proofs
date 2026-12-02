(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                   (md5         ): rule 2; body whole paths to twinned texts given `Both.`: D6A.CalleeSnp6a 1. *)
(*        (the ASan spine's second seat, S0 / U0 / VOP): the program's snprintf through ASan as a `call`-ready spec, and
   the transports its string premises need.
   - snprintfA_spec: mmap-port's D6A/CalleeSnp6a.snprintf_run6a (      ,           the format NUL-terminated in
     the three printf-model premises, the destination above the image, the printf prefix's shadow, the stack from lo
     through the caller's stack words as ONE footprint range) restated with sp
     as the integer SP and a post in the shape StepF's post_call wants (the state, munch, wmono, mem_inv, then the
     rest).
   - astr_ok_munch / aargs_ok_munch: a string premise survives a munch inside HighMem (the strings lie in the image,
     their shadow below HIGHMEM_LO). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module SN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.

Section SnpKit.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).


  (** the post at the return state, munch-shaped, sp as the integer SP; the float registers and fcsr any (frm0) *)
  Definition snprintfA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (SP D n r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32)
                      (junk' : list byte) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch [(lo, SP); (D, D + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc' /\ stk psegs m' lo SP /\ ssp_cells m' canary
      /\ rw_cells psegs m' D [CB (Z.to_nat (Z.min (zlength o) (n - 1))) (zb (firstn (Z.to_nat (Z.min (zlength o) (n - 1))) o));
                             CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - Z.min (zlength o) (n - 1))) junk'].

  Hypothesis SNPN : SN.snprintf_run6a.

  Lemma snprintfA_spec : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP D n A : Z) (junk : list byte) (fmt : list Z) (stw : list word)
      (args : list PL.parg) (ps : list (list Z)) (r lo : Z) (canary : word),
    sp = Z_to_bv 64 SP -> 0 <= SP < 2^47 ->
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
    rw_cells psegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAU.img_hi <= D ->
    shz psegs m D n -> Callee6a.asan_win m D n ->
    SN.astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> SN.pfx_ok RNG m ->
    bytes_at psegs m SP (u64s stw) -> SN.aargs_ok RNG m ([a3; a4; a5; a6; a7] ++ stw) args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk psegs m lo SP -> lo <= SP - SN.SNP6A_STK -> KHIGH <= lo -> SP + 8 * zlength stw < 2^47 ->
    stk_shz0 psegs m SP SN.SNP6A_STK -> Callee6a.asan_win m (SP - SN.SNP6A_STK) SN.SNP6A_STK ->
    ssp_cells m canary -> mem_inv psegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ SP + 8 * zlength stw <= D) ->
    rng RNG lo (SP - lo) -> CalleeF6a.win_shad_rng RNG (SP - SN.SNP6A_STK) SN.SNP6A_STK ->
    rng RNG lo (SP + 8 * zlength stw - lo) ->
    rng_aimg RNG -> rng RNG D n -> CalleeF6a.win_shad_rng RNG D n ->
    evtF psegs RNG (snprintfA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 SN.A6A_SNPRINTF_TR) fc None m (seg_rom psegs)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      SP D n A junk fmt stw args ps r lo canary ESP SP0. intros.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; lia).
    eapply evtF_mono.
    - change psegs with asegs.
      eapply (SNPN RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                D n A junk fmt stw args ps r lo canary);
        change Segs6a.s6a_segs with psegs; rewrite ?US; eassumption.
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & junk' & m' & PO).
      cbv zeta in PO. destruct PO as (EMS & MU & WM & MI & FRM & _ & ST & SSP & RW).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', junk', m'.
      rewrite US in MU, ST.
      split; [exact EMS|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split; [exact FRM|]. split; [exact ST|]. split; [exact SSP| exact RW].
  Qed.

  (** a string premise across a munch that stays in HighMem *)
  Lemma astr_ok_munch : forall RNG m m' W a s,
    SN.astr_ok RNG m a s -> munch W m m' -> wmono psegs m m' -> ASpKit.win_in HIGHMEM_LO (2^47) W ->
    SN.astr_ok RNG m' a s.
  Proof.
    intros RNG m m' W a s (B & FA & A0 & AH & U & (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW) & WS) MU WM HW.
    unfold SN.A6A_RO_HI in AH.
    split; [| split; [exact FA| split; [exact A0| split; [unfold SN.A6A_RO_HI; exact AH| split; [| split; [| exact WS]]]]]].
    - change asegs with psegs in *. eapply bytes_at_transport; [exact B| exact MU|].
      eapply ASpKit.disjoint_from_in; [exact HW|]. left.
      unfold zb. rewrite length_app, length_map. cbn [length]. unfold zlength in AH. unfold HIGHMEM_LO. lia.
    - eapply unpoisoned_munch; [exact U| exact MU|].
      eapply ASpKit.disjoint_from_in; [exact HW|]. left.
      rewrite !shad_div. unfold ASHOFF, HIGHMEM_LO. Z.div_mod_to_equations. lia.
    - split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI. repeat (split; [assumption|]).
      change Segs6a.s6a_segs with psegs in *. unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.

  Lemma aargs_ok_munch : forall RNG m m' W slots args,
    SN.aargs_ok RNG m slots args -> munch W m m' -> wmono psegs m m' -> ASpKit.win_in HIGHMEM_LO (2^47) W ->
    SN.aargs_ok RNG m' slots args.
  Proof.
    intros RNG m m' W slots args. revert slots.
    induction args as [|a args IH]; intros slots H MU WM HW; [destruct slots; exact I|].
    destruct slots as [|w slots]; cbn [SN.aargs_ok] in H |- *; [destruct H|].
    destruct H as (HA & HR). split; [| exact (IH slots HR MU WM HW)].
    destruct a; cbn [SN.aarg_ok] in *; try exact HA. eapply astr_ok_munch; eassumption.
  Qed.
End SnpKit.
