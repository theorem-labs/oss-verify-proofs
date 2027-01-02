(*                           (                      the printf sub-chain              handed over       ;                  ):
   r2 BUILD and      SPEED FIX of             's corrected port          (not built in r2 before; first build 54.8 s u, seven
   sentences over 2.0 s u, Qed 2.7 s u). PROOFS ONLY: the 43 declarations' statements are unchanged (                  vs
                                                                                                 
   - every `do N zs` as one sentence per step;
   - RGsp, the stack's rng fact restated over sp, so the access checks of sp-relative cells find it first;
   - k's Z.min equation hidden (hideA) across the walk; facts no later step reads cleared (the format's facts, STP, PEND4);
   - before sn_write's transport_after_call, the frame cells and the flushed destination carried across its window by
     rw_cells_transport, each separation by a lia over the few facts it reads (the engine step was 5.4 s);
   - the walk after sn_write writes only the FILE: the two destination facts carried ONCE across it (munch_refl over
     [lo, Fp + 248)) and hidden with SEPD0, so its lias see no disjunction;
   - sn_write_specA's premise list as two sentences (the closing-by-name alternatives first; a small-context lia first in
     the second);
   - Qed split: the part after the second printf_core call is the Section lemma vf_snA_tail, stated over the proof context
     at that point (a Show dump;                   image numerals written back as the kits' names / addr! forms); the main
     proof ends with `exact (vf_snA_tail ..)`.
   Result (      round vp r13, load ~130, before the small-context lia): file 20.4 s u, slowest sentence 1.61 s u (the
   premise list), main Qed 1.54 s u, vf_snA_tail's Qed 0.89 s u. *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/F_vfprintf_snA.v (replay-free) to D17b/DUA/Tr2/AsanW/F_vfprintf_snA.v = relabel_a1 + repath_a1 (0 symbol + offset
   relabels) and, by meaning (                  +                    , map                                      ), the
   leftover literals by the names F_printf_iface's port gave them (           approved        the FILE window, buffer floor and printf
   prefix names; AddrAU.img_lo / AddrAU.img_hi are by meaning, reported to                  ): the format's floor image low AddrAU.img_lo, the printf prefix AddrAU.a_printf_core_3, image high AddrAU.img_hi (as the placed F_stdout_write states it in a statement). *)
(* reloc14 f033ef7ffdb8777c3fd7b4fb3a960904 *)
(* mmap-port ((d), printf on ASan): DU/Pf/F_vfprintf_sn on the s16 ASan image in the footprint form: musl's vfprintf
   ([a1115]) on the FILE musl's vsnprintf builds, reached through ASan's vfprintf interceptor (frame 48, between
   vsnprintf's frame and vfprintf's): printf_core's validating pass, the internal buffer lent, __towrite,
   printf_core into the memory sink AsanW/F_snfileA.SINK_sn, the final f->write(f, 0, 0) = sn_write, the FILE restored.
   The interceptor's 48 bytes are pinned in the sink with the top of vfprintf's frame and returned in the post. The
   interceptor checks' premises come from clean regions: the stack (it also covers the buffer span), the format, musl's
   prefix string, the destination. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit Stdio_kit2 Stdio_kitI F_syscalls StdioFiles MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Strnlen_iface Strnlen_proof F_printf_core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg F_snfileA F_fwritex_sn_gen F_sn_writeA F_fwritex_snA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

Lemma rwc_eqA : forall m A A' cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

(** args_ok3 across vfprintf's own writes below its sp and into the FILE, with a lower sp *)
Lemma arg_ok3_vfA : forall Fp B BS D DS RNG m m' lo sp sp' ap w a,
  arg_ok3 Fp B BS D DS RNG m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> arg_ok3 Fp B BS D DS RNG m' lo sp' ap w a.
Proof.
  intros Fp B BS D DS RNG m m' lo sp sp' ap w a H Hsp MU WM AW. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BYs & Hs & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RGs & r & RC & IR & RR). exists slack.
  split; [|repeat (split; [first [assumption | lia]|])].
  - eapply bytes_at_transport; [exact BYs | exact MU |].
    cbn [disjoint_from]. rewrite length_app, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length. cbn [length]. unfold zlength in *. lia.
  - exists r. split; [| split; [exact IR | exact RR]]. eapply rclean_transport; [exact RC | exact MU | exact WM | exact AW].
Qed.
Lemma args_ok3_vfA : forall Fp B BS D DS RNG m m' lo sp sp' ap ws args,
  args_ok3 Fp B BS D DS RNG m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> args_ok3 Fp B BS D DS RNG m' lo sp' ap ws args.
Proof.
  intros Fp B BS D DS RNG m m' lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp MU WM AW; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok3_vfA; eassumption | apply IH; assumption].
Qed.

(* ================================================================= *)
(** ** vfprintf on vsnprintf's FILE *)
(* ================================================================= *)
(** POST: a0 = r; the destination holds the first [min r n0] bytes of the rendering and the NUL; the cookie advanced;
    the FILE restored; the interceptor's frame [icf] unchanged; memory changed only from [lo] to the cookie's end and
    in [D, D+n0+1). *)
Definition vfprintf_snA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (Fp D n0 bufp : Z) (icf : list cell) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (modew : word) (junkD' : list byte) (m' : mem),
    let k := Z.min (zlength o) n0 in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, Fp + 248); (D, D + n0 + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' (bv_unsigned sp) icf
    /\ rw_cells asegs m' Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 modew (Fp + 232))
    /\ rw_cells asegs m' (Fp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD'].

(** PRE: a0 = &f = Fp, 48 bytes above sp (the interceptor's frame [icf] between), a1 = fmt, a2 = ap; the FILE as
    vsnprintf initialises it, the cookie (D, n0) behind it, the destination NUL-led; the format: static bytes, every
    conversion modelled, no floating one; the arguments: va cells at VA with args_ok3; the clean regions (the stack
    from lo to the cookie's end, the format, musl's prefix string, the destination) and the footprint. *)
Definition vfprintf_snA_stmt : Prop :=
  forall RNG (rstk rfmt rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (Fp D n0 bufp A VA : Z) (icf : list cell) (junkD : list byte) (fmt : list Z) (slots : list word) (args : list parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 Fp -> Fp = bv_unsigned sp + IVF_FRAME -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    rw_cells asegs m Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 (Z_to_bv 64 0) (Fp + 232)) ->
    rw_cells asegs m (Fp + 232) [C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n0)] ->
    rw_cells asegs m D [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat n0) junkD] ->
    rw_cells asegs m (bv_unsigned sp) icf -> Z.of_nat (cells_size icf) = IVF_FRAME ->
    bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    va_area m VA slots ->
    args_ok3 Fp (Fp - SNB_OFF) SNSPAN D (n0 + 1) RNG m lo (bv_unsigned sp) (bv_unsigned sp - VF_FRAME) slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - VF_DEPTH) -> (KHIGH <= lo) ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (AddrAU.img_lo <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
    (0 <= n0) -> (0 < bufp < 2^64) ->
    (GLOBALS_TOP <= D) -> (D + n0 + 1 <= 2^47) -> (D + n0 + 1 <= lo \/ Fp + 248 <= D) ->
    (Fp + 248 <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n0 + 1 <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> Fp + 248 <= r_hi rstk ->
    rclean m rfmt -> inreg rfmt A (zlength fmt) -> rclean m rpfx -> inreg rpfx AddrAU.a_printf_core_3 9 ->
    rclean m RDst -> inreg RDst D (n0 + 1) ->
    rng RNG lo (Fp + 248 - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D (n0 + 1) ->
    rrng RNG rstk -> rrng RNG rfmt -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (vfprintf_snA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp icf r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VFPRINTF) fc None m (seg_rom asegs)).

  Lemma vf_snA_tail : forall (RNG : footprint)
      (rstk rfmt rpfx RDst : region)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (Fp D n0 bufp A VA : Z)
      (icf : list cell)
      (junkD : list byte)
      (fmt : list Z)
      (slots : list word)
      (args : list parg)
      (ps : list (list Z))
      (r lo : Z)
      (canary : word)
      (EFp : Fp = bv_unsigned sp + 48)
      (m0 m2 m'' : mem)
      (ICF : rw_cells asegs m'' (bv_unsigned sp) icf)
      (ICFL : Z.of_nat (cells_size icf) = 48)
      (PP : printf_pieces fmt args = Some (ps, r))
      (LO : lo <= bv_unsigned sp - 5552)
      (KH : KHIGH <= lo)
      (FRM : frm0 fc)
      (Hn0 : 0 <= n0)
      (Hbufp : 0 < bufp < 2 ^ 64)
      (HD : AddrAU.img_hi <= D)
      (HDhi : D + n0 + 1 <= 2 ^ 47)
      (SEPD0 : D + n0 + 1 <= lo \/ Fp + 248 <= D)
      (HVA : Fp + 248 <= VA)
      (VAHI : VA + 8 * Z.of_nat (length slots) <= 2 ^ 47)
      (SEPDV : hideO (D + n0 + 1 <= VA \/ VA + 8 * Z.of_nat (length slots) <= D))
      (ENV : ashenv m)
      (RCS : rclean m rstk)
      (RSlo : r_lo rstk <= lo)
      (RShi : Fp + 248 <= r_hi rstk)
      (RCF : rclean m rfmt)
      (RFM : inreg rfmt A (Z.of_nat (length fmt)))
      (RCP : rclean m rpfx)
      (RPF : inreg rpfx AddrAU.a_printf_core_3 9)
      (RCD : rclean m RDst)
      (RDI : inreg RDst D (n0 + 1))
      (RGstk : rng RNG lo (Fp + 248 - lo))
      (RGimg : rng_aimg RNG)
      (RGva : rng RNG VA (8 * Z.of_nat (length slots)))
      (RGD : rng RNG D (n0 + 1))
      (RRS : rrng RNG rstk)
      (RRF : rrng RNG rfmt)
      (RRP : rrng RNG rpfx)
      (RRD : rrng RNG RDst)
      (AW : appW [(lo, Fp + 248); (D, D + n0 + 1)])
      (AS : ashsafe [(lo, Fp + 248); (D, D + n0 + 1)])
      (AW1 : appW [(lo, bv_unsigned sp); (Fp, Fp + 232)])
      (GLO : AddrAU.img_hi <= lo)
      (Rq : 0 <= bv_unsigned sp < 2 ^ 64)
      (MU : munch [(lo, Fp + 248); (D, D + n0 + 1)] m m'')
      (WM : wmono asegs m m'')
      (LR : r = zlength (concat ps))
      (LR0 : 0 <= r)
      (junk junk0 : list byte)
      (RGsp : rng RNG lo (bv_unsigned sp + 48 + 248 - lo))
      (jB : list byte)
      (AP2 : rw_cells asegs m'' (bv_unsigned sp + -360) [C8 (Z_to_bv 64 VA)])
      (B : Z)
      (jb jn : list byte)
      (x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31 : word)
      (STc : stk asegs m'' lo (bv_unsigned sp + -368))
      (SSP1 : rw_cells asegs m'' (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)])
      (SSP2 : rw_cells asegs m'' AddrAU.d___stack_chk_guard [C8 canary])
      (x5' x6' x7' c1 c2 c3 c4 c5 c6 c7 x28' x29' x30' x31' mode' : word)
      (MIt : mem_inv asegs m'')
      (VFL : Z.of_nat (cells_size ([CB 168 jn; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 canary; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ++ icf)) = 320)
      (RBI : inreg rstk (Fp - 400) 648)
      (y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 : word)
      (Ft : bvmap 5 word)
      (fc' : bv 32)
      (apv : word)
      (m3 : mem)
      (MUc : munch [(lo, bv_unsigned sp + -368); (bv_unsigned sp + -368, bv_unsigned sp + -368 + 8); (Fp, Fp + 232); (Fp - 400, Fp - 400 + 648); (D, D + (n0 + 1))] m'' m3)
      (WMc : wmono asegs m'' m3)
      (MI3 : mem_inv asegs m3)
      (FRM' : frm0 fc')
      (FOK : forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      (ST3 : stk asegs m3 lo (bv_unsigned sp + -368))
      (SNK3 : SINK_sn Fp D n0 ([CB 168 jn; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 canary; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ++ icf) mode' m3 (concat ps))
      (SSP3 : ssp_cells m3 canary)
      (APC3 : rw_cells asegs m3 (bv_unsigned sp + -368) [C8 apv])
      (Hr : 0 <= r <= INT_MAX),
    evtF asegs RNG (vfprintf_snA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F Fp D n0 bufp icf r (concat ps) lo canary m) (MS (mkR (Z_to_bv 64 (addr! (AddrAU.f_vfprintf + 0x108))) (Z_to_bv 64 (bv_unsigned sp + -368)) gp tp y5 y6 y7 (Z_to_bv 64 Fp) (Z_to_bv 64 A) (Z_to_bv 64 r) d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 AddrAU.d___stack_chk_guard) (Z_to_bv 64 1) (Z_to_bv 64 bufp) (sx32 (Z_to_bv 64 0)) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) Ft (ret_pc (Z_to_bv 64 (addr! (AddrAU.f_vfprintf + 0x108)))) fc' None m3 (seg_rom asegs)).
  Proof.
    intros RNG rstk rfmt rpfx RDst ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Fp D n0 bufp A VA icf junkD fmt slots args ps r lo canary EFp m0 m2 m'' ICF ICFL PP LO KH FRM Hn0 Hbufp HD HDhi SEPD0 HVA VAHI SEPDV ENV RCS RSlo RShi RCF RFM RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRF RRP RRD AW AS AW1 GLO Rq MU WM LR LR0 junk junk0 RGsp jB AP2 B jb jn x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31 STc SSP1 SSP2 x5' x6' x7' c1 c2 c3 c4 c5 c6 c7 x28' x29' x30' x31' mode' MIt VFL RBI y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' apv m3 MUc WMc MI3 FRM' FOK ST3 SNK3 SSP3 APC3 Hr.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
  fix_ret.
  clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
  (* the sink after the run, back to cells *)
  destruct SNK3 as (flushed & buffered & junkB & junkD3 & Eo & RNGo & LBuf & FC3 & BUF3 & CKD3 & VF3 & VFL3 & _ & _ & _ & _ & _ & _).
  cbv zeta in CKD3. destruct CKD3 as [CK3 DST3]. unfold SNB, SNCK, SNB_OFF, VFREST in FC3, BUF3, CK3, DST3, VF3.
  (* the pinned bytes: vfprintf's frame top and the interceptor's frame *)
  lazymatch type of VF3 with rw_cells _ _ _ (?vfr ++ icf) =>
    apply (proj1 (rw_cells_app asegs _ _ vfr icf)) in VF3; destruct VF3 as [VFa VFb] end.
  replace (Fp - 320 + Z.of_nat (cells_size _))%Z with (bv_unsigned sp) in VFb by (cbn [cells_size csize Nat.add]; lia).
  replace (Fp - 320)%Z with (bv_unsigned sp + -272)%Z in VFa by lia.
  remember (Z.min (zlength flushed) n0) as k eqn:Ek.
  assert (Hk : 0 <= k <= n0 /\ k <= zlength flushed) by (unfold zlength in *; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
  pose proof (rw_cells_bound _ _ _ _ DST3) as BD3. cbn [cells_size csize Nat.add] in BD3.
  unfold zlength in LBuf, Hk, Ek.
  (*                (speed): k's Z.min equation hidden from the walk's lias until the end (Hk gives the bounds) *)
  match type of Ek with ?T => change T with (hideA T) in Ek end.
  unfold snfile_cells in FC3.
  (* ret = r; olderr & F_ERR; saved_buf != 0: f->write(f, 0, 0) through the FILE's write field = sn_write *)
  zs. zs. zs. if_cases Kb; zify_cond Kb. { exfalso. rewrite ?unsigned_lit in Kb by lia. clear -Kb Hbufp. lia. }
  zs. zs. zs. zs. zs.
  rewrite (ret_pc_even SN_WRITE) by (first [unfold SN_WRITE; lia | reflexivity]).
  (* the destination behind the k bytes already flushed: [NUL ++ junk] as one chunk *)
  apply (proj1 (rw_cells_app asegs _ _ [_] _)) in DST3. destruct DST3 as [DSTk DREST]. cbn [cells_size csize Nat.add] in DREST. rewrite Nat.add_0_r in DREST.
  rewrite Z2Nat.id in DREST by lia.
  assert (DREST1 : rw_cells asegs m3 (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD3)]).
  { change [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD3] with ([] ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD3] ++ []) in DREST.
    apply rw_cells_merge in DREST. cbn [cells_size cells_bytes csize cbytes app] in DREST. rewrite Nat.add_0_r, app_nil_r in DREST.
    replace (1 + Z.to_nat (n0 - k))%nat with (Datatypes.S (Z.to_nat (n0 - k))) in DREST by lia. exact DREST. }
  clear DREST.
  pose proof (rw_cells_bytes_at' _ _ _ _ (proj1 (proj1 (rw_cells_app asegs _ _ [_] _) BUF3))) as PEND. cbn [cells_bytes cbytes app] in PEND. rewrite app_nil_r in PEND.
  replace (Fp - 400 + Z.of_nat (length buffered))%Z with (Fp - 400 + zlength (zb buffered))%Z in FC3 by (unfold zlength; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length; lia).
  (* the interceptor kit's facts at m3 *)
  pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV3.
  pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS3. pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD3.
  eapply evtF_cut.
  { eapply (sn_write_specA RNG) with (Fp := Fp) (cs := D + k) (cn := n0 - k) (bufp := Fp - 400) (Sa := 0) (l := 0) (flags := Z_to_bv 64 0) (mode := mode')
                               (wend := Fp - 400 + 80) (bsz := 80) (pend := zb buffered) (bs := []) (junk := Z_to_bv 8 0 :: junkD3)
                               (dn := Datatypes.S (Z.to_nat (n0 - k))) (lo := lo)
                               (SLOb := r_lo rstk) (SHIb := r_hi rstk) (RLOb := r_rlo rstk) (RHIb := r_rhi rstk)
                               (SLOs := r_lo rstk) (SHIs := r_hi rstk) (RLOs := r_rlo rstk) (RHIs := r_rhi rstk)
                               (SLOd := r_lo RDst) (SHId := r_hi RDst) (RLOd := r_rlo RDst) (RHId := r_rhi RDst);
      unfold SNB_OFF, zlength; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length; rewrite ?unsigned_lit by lia.
    (*                (speed): the closing-by-name alternatives first, as their own sentence; the rest unchanged, in order *)
    all: try first [ reflexivity | (unfold snfile_cells; exact FC3) | exact CK3 | exact DREST1 | exact PEND | (left; reflexivity) | exact ST3
                   | exact KH | exact ENV3 | exact RGimg | exact RGD | exact RRS | exact RRD | assumption
                   | exact (rclean_shclean _ _ RCS3) | exact (rclean_shclean _ _ RCD3) | (unfold snw_src; left; reflexivity) ].
    all: first [ (clear - Hk Hn0 EFp LO Rq KH HD HDhi Hbufp LBuf GLO; lia)
               | (unfold snwW; repeat (apply ashsafe_cons_high; [unfold KHIGH in KH; lia|]); apply ashsafe_nil)
               | (unfold snwW; apply appW_cons; [right; exact KH|]; apply appW_cons; [right; unfold KHIGH in *; lia|];
                  apply appW_cons; [clear - AW Hk; inversion AW as [|? ? HA1 HA2]; subst; inversion HA2 as [|? ? HB1 HB2]; subst; cbn [fst snd] in *; lia|];
                  apply appW_cons; [right; unfold KHIGH in *; lia|]; apply appW_cons; [right; unfold KHIGH in *; lia|]; apply appW_nil)
               | (eapply rng_sub'; [exact RGstk | lia]) | (eapply rng_sub'; [exact RGD | lia])
               | (pose proof (rclean_lt _ _ RCS3); lia) | (pose proof (rclean_lt _ _ RCD3); unfold inreg in RDI; lia)
               | (unfold inreg in RDI; lia)
               | lia
               | match goal with |- ?g => idtac "SNW-OPEN:" g; fail 1 end ]. }
  cbv beta. intros ms' P.
  unfold sn_write_post in P. cbv zeta in P. unfold SNB_OFF in P. rewrite ?unsigned_lit in P by lia.
  destruct P as (z5 & z6 & z7 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & m4 & -> & MUc & WMc & MI4 & ST4 & FC4 & CK4 & DST4 & PEND4 & _).
  clear FC3 CK3 DREST1 PEND PEND4.
  unfold snwW in MUc.
  (*                (speed): the frame cells and the flushed destination carried across sn_write's window one by one,
     each separation by a lia over the few facts it reads (the engine's transport ran each over the whole context with
     SEPD0's case split: 5.4 s); only the literal-address cells are left to transport_after_call *)
  eapply rw_cells_transport in APC3;
    [ | exact MUc | exact WMc | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 EFp Hk LO Rq KH; lia) | lia ] ].
  eapply rw_cells_transport in AP2;
    [ | exact MUc | exact WMc | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 EFp Hk LO Rq KH; lia) | lia ] ].
  eapply rw_cells_transport in BUF3;
    [ | exact MUc | exact WMc | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 EFp Hk LO Rq KH LBuf; lia) | lia ] ].
  eapply rw_cells_transport in VFa;
    [ | exact MUc | exact WMc | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 EFp Hk LO Rq KH; lia) | lia ] ].
  eapply rw_cells_transport in VFb;
    [ | exact MUc | exact WMc | cbn [disjoint_from]; first [ (clear - SEPD0 EFp Hk LO Rq KH ICFL; lia) | lia ] ].
  eapply rw_cells_transport in DSTk;
    [ | exact MUc | exact WMc | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 EFp Hk LO Rq KH; lia) | lia ] ].
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
  fix_ret.
  unfold snfile_cells in FC4.
  (*                (speed): the walk below writes only the FILE: the two destination facts are carried ONCE across it
     (munch_refl over [lo, Fp + 248), transported back before the end) and hidden with SEPD0, their only separation, so
     the walk's lias see no disjunction *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(lo, Fp + 248)]%Z mm) as MUt; pose proof (wmono_refl asegs mm) as WMt end.
  match type of DST4 with ?T => change T with (hideA T) in DST4 end.
  match type of DSTk with ?T => change T with (hideA T) in DSTk end.
  match type of SEPD0 with ?T => change T with (hideA T) in SEPD0 end.
  (* if (!f->wpos) ret = -1 (wpos = the lent buffer, not 0); restore the FILE *)
  zs. zs. zs. zs. zs. zs. zs. zs. zs.
  (* if (ferror(f)) ret = -1 (flags = 0); f->flags |= olderr; no unlock *)
  zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
  replace (0 <? Fp - 400) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.land (bv_swrap 32 (Z.b2z true + -1)) 18446744073709551615)%Z with 0%Z by (vm_compute; reflexivity).
  replace (Z.land (bv_swrap 32 (Z.b2z (Z.land (bv_unsigned (sx32 (Z_to_bv 64 0))) 32 <? 1) + -1)) 18446744073709551615)%Z with 0%Z by (vm_compute; reflexivity).
  replace (Z.land r 18446744073709551615)%Z with r by (change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by (unfold INT_MAX in Hr; lia); reflexivity).
  rewrite !Z.lor_0_l.
  (* canary, epilogue *)
  zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
  zs. zs. zs. zs. zs. zs. zs. zs. zs.
  (* the frame back in one piece, released *)
  lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                      BU : rw_cells _ ?mm (Fp - 400)%Z [CB ?n1 ?bb1; CB ?n2 ?bb2], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
    assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB n1 bb1; CB n2 bb2] ++ rest));
    [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact A1|];
      apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact A2 | lia] |];
      apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact BU | lia] |];
      cbn [cells_size csize Nat.add app]; eapply rwc_eqA; [exact FR | lia]
    | clear A1 A2 BU FR ] end.
  cbn [app] in FALL.
  lazymatch goal with ST5 : stk _ _ lo (bv_unsigned sp + -368)%Z |- _ => release_frame FALL ST5 (bv_unsigned sp) end.
  (* the FILE's flags word: 0 | olderr = 0 *)
  lazymatch goal with H : rw_cells _ _ Fp (C4 (Z_to_bv 64 ?v) :: _) |- _ => replace v with 0%Z in H by (vm_compute; reflexivity); rename H into FC5 end.
  (* the cookie and the destination: k flushed before + K' flushed now = min |o| n0 *)
  unfold zlength in CK4, DST4. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length, ?Z.add_0_r in CK4. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length, ?Z.add_0_r, ?app_nil_r in DST4.
  unfold hideA in Ek.
  remember (Z.min (n0 - k) (Z.of_nat (length buffered))) as K' eqn:EK'.
  assert (HK' : 0 <= K' <= n0 - k /\ K' <= Z.of_nat (length buffered)) by (destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered))) as [[? E]|[? E]]; rewrite E in EK'; lia).
  assert (Ek' : Z.min (zlength (concat ps)) n0 = k + K').
  { rewrite Eo. unfold zlength. rewrite length_app, Nat2Z.inj_add.
    destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek;
    destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered))) as [[? E']|[? E']]; rewrite E' in EK';
    destruct (Z.min_spec (Z.of_nat (length flushed) + Z.of_nat (length buffered)) n0) as [[? E'']|[? E'']]; rewrite E''; lia. }
  unfold hideA in DST4, DSTk, SEPD0.
  eapply rw_cells_transport in DST4;
    [ | exact MUt | exact WMt | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 Hk HK'; lia) | lia ] ].
  eapply rw_cells_transport in DSTk;
    [ | exact MUt | exact WMt | cbn [disjoint_from cells_size csize Nat.add]; first [ (clear - SEPD0 Hk; lia) | lia ] ].
  clear MUt WMt.
  apply evtF_done. unfold vfprintf_snA_post. cbv zeta. rewrite Ek'.
  lazymatch goal with D4 : rw_cells _ ?mm (D + k) _ |- _ =>
    exists z5, z6, z7; eexists; eexists; eexists; eexists; eexists; eexists; eexists; exists z28, z29, z30, z31, Ft, fc', mode', (skipn (Z.to_nat K') junkD3), mm end.
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
  split; [assumption|].
  split; [split; [exact SSP1 | exact SSP2]|].
  split; [exact VFb|].
  split; [unfold snfile_cells; exact FC5|].
  split. { replace (D + (k + K'))%Z with (D + k + K')%Z by lia. replace (n0 - (k + K'))%Z with (n0 - k - K')%Z by lia. exact CK4. }
  (* the destination *)
  lazymatch goal with DK : rw_cells _ ?mm D [CB (Z.to_nat k) _] |- _ => rename DK into DSTk' end.
  replace (Z.to_nat (k + K')) with (Z.to_nat k + Z.to_nat K')%nat by lia.
  rewrite Eo. rewrite zb_firstnA, zb_app. rewrite (firstn_app_wholeA (Z.to_nat k) (Z.to_nat K') (zb flushed) (zb buffered)) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length; lia).
  lazymatch goal with |- rw_cells _ _ D (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
  replace (CB (Z.to_nat k + Z.to_nat K') (firstn (Z.to_nat k) (zb flushed) ++ firstn (Z.to_nat K') (zb buffered)))
    with (CB (cells_size [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered))])
             (cells_bytes [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered))]))
    by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
  apply rw_cells_merge. cbn [app].
  apply (proj2 (rw_cells_app asegs _ _ [_] _)). split; [rewrite <- zb_firstnA; exact DSTk'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
  replace (Z.to_nat (n0 - (k + K'))) with (Datatypes.S (Z.to_nat (n0 - k)) - Datatypes.S (Z.to_nat K'))%nat by (clear - Hk HK'; lia).
  replace (skipn (Z.to_nat K') junkD3) with (skipn (Datatypes.S (Z.to_nat K')) (Z_to_bv 8 0 :: junkD3)) by reflexivity.
  exact DST4.
  Qed.

Theorem vfprintf_snA_proof : vfprintf_snA_stmt.
Proof.
  unfold vfprintf_snA_stmt. intros until canary.
  intros -> EFp -> -> FC CKC DST ICF ICFL BY HF P1 VAA AOK PP FPC ST LO KH SSP MI FRM HA0 HA Hn0 Hbufp HD HDhi SEPD0 HVA VAHI SEPDV
    ENV RCS RSlo RShi RCF RFM RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRF RRP RRD.
  unfold VF_FRAME, IVF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, SNB_OFF, SNSPAN, VFPRINTF in *.
  (* the window facts for the interceptor kit *)
  pose proof (rclean_shclean _ _ RCD) as SHDc. pose proof (shclean_app_blk _ _ _ _ _ SHDc) as ABD. clear SHDc.
  assert (AW : appW [(lo, Fp + 248); (D, D + n0 + 1)]%Z).
  { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil].
    clear - ABD RDI. unfold app_blk, inreg in *. cbn [fst snd]. lia. }
  assert (AS : ashsafe [(lo, Fp + 248); (D, D + n0 + 1)]%Z).
  { apply ashsafe_cons_high; [unfold KHIGH in KH; lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
  assert (AW1 : appW [(lo, bv_unsigned sp); (Fp, Fp + 232)]%Z).
  { apply appW_cons; [right; exact KH|]. apply appW_cons; [right; unfold KHIGH in *; lia | apply appW_nil]. }
  clear ABD.
  assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
  match type of SEPDV with ?T => change T with (hideO T) in SEPDV end.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
  pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_printf_core_common.zb_length fmt) as LZB. rewrite LZB in AB.
  pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
  pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD.
  pose proof (rw_CB_lengthA _ _ _ _ (proj2 (proj1 (rw_cells_app asegs _ _ [_] _) DST))) as LJD.
  destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
  assert (RGfmt : rng RNG A (Z.of_nat (length fmt))) by (eapply rng_sub'; [exact RGimg | lia]).
  pose proof (munch_refl [(lo, Fp + 248); (D, D + n0 + 1)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp, Fp + 232)]%Z m) as MU1.
  unfold snfile_cells in FC.
  (* the model run on the memory sink *)
  assert (PCALL : forall Q ms, implAM RNG (printf_model OUT_sn OUTFP_sn fmt args) [] Q ms -> evtF asegs RNG (Q r (concat ps)) ms).
  { intros Q ms H. unfold implAM in H. rewrite (printf_model_sn fmt args ps r [] PP) in H. cbn [app] in H.
    change (evtF asegs RNG (ITreeAU2.epostF (postF RNG Q) (Ok (r, concat ps)) RNG) ms) in H.
    eapply evtF_mono; [exact H|]. intros ms' HQ. cbn in HQ. destruct HQ as [_ HQ]. exact HQ. }
  pose proof (printf_pieces_length _ _ _ _ PP) as LR. pose proof (zlength_nonneg (concat ps)) as LR0. rewrite <- LR in LR0.
  (* the 368-byte frame in the pieces the prologue touches *)
  carve_frame 104%nat ST. rename FR into FRhi.
  destruct (stk_split asegs _ lo (bv_unsigned sp + -352) (bv_unsigned sp + -104) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
  carve_frame 16%nat ST. rename FR into FRlo.
  (*                (speed): the stack's rng fact over sp, so the access checks of sp-relative cells find it first *)
  pose proof RGstk as RGsp. rewrite EFp in RGsp.
  zs. zs. zs. zs. zs. zs. zs.
  zs. zs. zs. zs. zs. zs. zs.
  zs. zs. zs. zs. zs. zs.
  zs. zs. zs. zs. zs. zs.
  lazymatch type of STP with stk _ ?mm _ _ =>
    destruct (stk_carve asegs mm (bv_unsigned sp + -352) (bv_unsigned sp + -104) 248 STP ltac:(lia)) as [_ [jB FRb]] end.
  clear STP.
  replace (bv_unsigned sp + -104 - Z.of_nat 248)%Z with (bv_unsigned sp + -352)%Z in FRb by lia.
  lazymatch type of FRlo with rw_cells _ ?mm _ ?cl => lazymatch type of FRhi with rw_cells _ _ _ ?ch =>
    assert (FR : rw_cells asegs mm (bv_unsigned sp + -368) (cl ++ ([CB 248 jB] ++ ch)))
      by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRlo|]; cbn [cells_size csize Nat.add];
          replace (bv_unsigned sp + -368 + Z.of_nat 16)%Z with (bv_unsigned sp + -352)%Z by lia;
          apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRb|]; cbn [cells_size csize Nat.add];
          replace (bv_unsigned sp + -352 + Z.of_nat 248)%Z with (bv_unsigned sp + -104)%Z by lia; exact FRhi) end end.
  cbn [app] in FR. clear FRlo FRb FRhi.
  (* pass 1 *)
  pose proof printf_core1_proof3 as PC1. unfold printf_core1_stmt3 in PC1.
  pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1.
  pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS1. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF1.
  eapply evtF_cut.
  { eapply (PC1 RNG rstk rfmt); rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength.
    all: first [ exact BY | exact HF | exact P1 | reflexivity | exact ST | exact KH | exact ENV1 | exact RCS1 | exact RCF1
               | exact RFM | exact RSlo | exact RGimg | exact RGfmt | exact RRS | exact RRF
               | (unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2]) | assumption
               | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "PC1-OPEN:" g; fail 1 end ]. }
  clear ENV1 RCS1 RCF1.
  cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
  rewrite !unsigned_lit in MUc, STc by lia.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
  fix_ret.
  clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
  (* FLOCK; olderr; flags &= ~F_ERR; buf_size == 0: lend the internal buffer; __towrite *)
  zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
  zs. zs. zs. zs. zs.
  zs. zs. zs. zs. zs.
  eapply evtF_cut.
  { eapply towrite_sn; rewrite ?unsigned_lit by lia.
    all: first [ (unfold snfile_cells; eassumption) | lia | assumption | (eapply rng_sub'; [exact RGstk | lia])
               | reflexivity | (vm_compute; reflexivity) | (rewrite unsigned_lit by lia; reflexivity)
               | match goal with |- ?g => idtac "TOWRITE-OPEN:" g; fail 1 end ]. }
  cbv beta. intros ms' P.
  destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
  rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
  replace (Z.land (bv_unsigned (sx32 (Z_to_bv 64 0))) 18446744073709551583)%Z with 0%Z in FCt by (vm_compute; reflexivity).
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
  fix_ret.
  zs. if_lit. do 6 zs.
  set (B := bv_unsigned sp + -352) in *.
  (* the frame: the va_list cell, the lent buffer, the rest *)
  match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
  apply (rw_cells_split_CB asegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
  apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
  apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
  apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
  replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by (unfold B; lia).
  replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
  replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
  match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
  match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
  pose proof (rw_CB_lengthA _ _ _ _ BUFc) as LJB.
  replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).
  (* the pinned bytes: the top of vfprintf's frame and the interceptor's frame *)
  lazymatch type of FRv with rw_cells _ ?mm _ ?vfr =>
    assert (ICFm : rw_cells asegs mm (bv_unsigned sp) icf) by (match goal with H : rw_cells _ mm (bv_unsigned sp) icf |- _ => exact H end);
    assert (VFR : rw_cells asegs mm (Fp - 320) (vfr ++ icf))
      by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split;
          [ replace (Fp - 320)%Z with (bv_unsigned sp + -272)%Z by lia; exact FRv
          | cbn [cells_size csize Nat.add]; replace (Fp - 320 + Z.of_nat _)%Z with (bv_unsigned sp)%Z by (cbn [cells_size csize Nat.add]; lia); exact ICFm ]);
    assert (VFL : Z.of_nat (cells_size (vfr ++ icf)) = 320)
      by (rewrite Cells.cells_size_app; rewrite Nat2Z.inj_add, ICFL; cbn [cells_size csize Nat.add]; lia);
    assert (SNK : SINK_sn Fp D n0 (vfr ++ icf) mode' mm [])
  end.
  { unfold SINK_sn. exists (@nil Z), (@nil Z), jb, junkD. unfold SNB, SNCK, SNB_OFF, VFREST, GLOBALS_TOP. unfold zlength.
    change (@length Z (@nil Z)) with 0%nat. change (Z.of_nat 0) with 0. change (80 - 0)%nat with 80%nat.
    change (zb (@nil Z)) with (@nil byte). rewrite (Z.min_l 0 n0) by lia. change (Z.to_nat 0) with 0%nat. change (firstn 0 (@nil Z)) with (@nil Z).
    change (zb (@nil Z)) with (@nil byte). rewrite ?Z.add_0_r, ?Z.sub_0_r.
    split; [reflexivity|]. split; [apply Forall_nil|]. split; [lia|].
    split. { replace (Fp - 400)%Z with B by (unfold B; lia). exact FCt. }
    split. { apply (proj2 (rw_cells_app asegs _ _ [CB 0 []] [CB 80 jb])). split; [apply rw_cells_CB0A; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. replace (Fp - 400)%Z with B by (unfold B; lia). exact BUFc. }
    split.
    { cbv zeta. split; [exact CKC|].
      apply (proj2 (rw_cells_app asegs _ _ [CB 0 []] _)). split; [apply rw_cells_CB0A; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. exact DST. }
    split. { exact VFR. }
    split; [exact VFL|]. lia. }
  (* pass 2: printf_core on the memory sink *)
  lazymatch type of SNK with SINK_sn _ _ _ ?vfr _ _ _ =>
    pose proof (printf_core_proof3 (list Z) Fp (SN_B Fp) SN_BS D (SN_DS n0) rstk RDst (SINK_sn Fp D n0 vfr mode') (TOPOK_sn Fp) OUT_sn OUTFP_sn
                  (sn_sink_frame Fp D n0 vfr mode') (sn_sink_flags Fp D n0 vfr mode') (sn_topok Fp) (sn_outA Fp D n0 vfr mode' rstk RDst)
                  strnlen_a_proof) as PC2
  end.
  unfold printf_core_stmt3 in PC2.
  pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2.
  pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2.
  pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2. pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2.
  assert (RBI : inreg rstk (Fp - 400) 648) by (unfold inreg; lia).
  eapply evtF_cut.
  { apply PCALL. eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (RNG := RNG) (rstk := rstk) (rfmt := rfmt) (rpfx := rpfx);
      clear PC2; rewrite ?unsigned_lit by lia;
      unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_sn, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF, VF_FRAME, IVF_FRAME, zlength.
    all: first [ exact SNK | exact BY | exact HF | reflexivity | exact APC | exact VAA | exact ENV2 | exact RCS2 | exact RCF2
               | exact RCP2 | exact RCD2 | exact RFM | exact RPF | exact RDI | exact RBI | exact RSlo | exact KH
               | exact RGimg | exact RGva | exact RGD | exact RGfmt | exact RRS | exact RRF | exact RRP | exact RRD
               | (cbn [skipn Z.to_nat]; replace (bv_unsigned sp + -368)%Z with (bv_unsigned sp - 368)%Z by lia;
                  eapply args_ok3_vfA; [exact AOK | lia | exact MU1 | exact WM | exact AW1])
               | (rewrite FPC; apply Forall_nil)
               | (match goal with H : stk _ _ ?l ?h |- stk _ _ ?l ?h => exact H end)
               | (split; [exact SSP1 | exact SSP2]) | exact FRM | assumption
               | (eapply rng_sub'; [exact RGstk | lia])
               | (right; lia)
               | (unfold hideO in SEPDV; lia)
               | lia
               | match goal with |- ?g => idtac "PC2-OPEN:" g; fail 1 end ]. }
  cbv beta. intros ms' P. clear PC2 PCALL MU1 VAA DST CKC AOK ENV2 RCS2 RCF2 RCP2 RCD2.
  (*                (speed): the format's facts and the bounds only the two printf_core calls read; BY would be carried by
     every later store *)
  clear BY HF P1 FPC RGfmt AB LZB LU BD LJD LJB HA0 HA.
  unfold printf_core_post3 in P. rewrite !unsigned_lit in P by lia.
  destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
  unfold SR3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF in MUc. cbn [app] in MUc.
  clear SNK APC BUFc FRv FCt VFR ICFm.
  clearbody B.
  exact (vf_snA_tail RNG rstk rfmt rpfx RDst ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Fp D n0 bufp A VA icf junkD fmt slots args ps r lo canary EFp m0 m2 m'' ICF ICFL PP LO KH FRM Hn0 Hbufp HD HDhi SEPD0 HVA VAHI SEPDV ENV RCS RSlo RShi RCF RFM RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRF RRP RRD AW AS AW1 GLO Rq MU WM LR LR0 junk junk0 RGsp jB AP2 B jb jn x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 x28 x29 x30 x31 STc SSP1 SSP2 x5' x6' x7' c1 c2 c3 c4 c5 c6 c7 x28' x29' x30' x31' mode' MIt VFL RBI y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' apv m3 MUc WMc MI3 FRM' FOK ST3 SNK3 SSP3 APC3 Hr).
Qed.

End CANSEC1.
