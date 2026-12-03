(*                        (              ,                    /       ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/D6A/CalleeSnp6a.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/D6A/CalleeSnp6a.v (            unreplayed edition, md5
   ecdd73f4ecbd74aa8759108b662f92a6) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET (           ,                    ;     by name): A6A_RO_HI = AddrAU.sec_text_lo (11-15: the .text start, the
   end of the read-only data; the placed AU PenvA's astr_memA bounds its table rows by AddrAU.sec_text_lo too, so its
   rows meet astr_ok; ed.1 of this port said seg0_hi, as the r2 ASan port, which PenvA's rows do not meet); astr_ok's floor = AddrAU.img_lo;
   A6A_PFX = AddrAU.a_printf_core_3 (musl's "-+   0X0x", the AU PenvA row sec_rodata_lo + 0x8e8 by content). *)
(* reloc14 65690fe350be020eabe648316b5b85ef *)
(* mmap-port (A-RT printf,            the statements now, the proofs in (d)): the call contracts of the program's
   vsnprintf(line, n, fmt, ap) (dsl_vnote_v's call at        ) and snprintf(line, n, fmt, ...) (target_run's summary
   call at        ) through ASan's interceptors, over the set-16 dsl ASan image, in the footprint form. Neither call
   has a model action (both only write the destination string), so the form is evtF asegs RNG, as        's leaf
   contracts. The machine path:
   - vsnprintf: __interceptor_trampoline_vsnprintf (one `j`) -> ___interceptor_vsnprintf (frame 2160): asan_inited,
     common_flags()->check_printf = 1, so printf_common read-checks the format and every %s argument; then
     REAL(vsnprintf) = musl's vsnprintf (frame 304: memset of its FILE through ASan's memset, then vfprintf through
     ASan's vfprintf interceptor, which runs printf_common again and calls REAL(vfprintf) = musl's vfprintf ->
     printf_core -> sn_write, whose copies go through ASan's memcpy); then the write check of
     [line, line + min(n, r + 1)).
   r2 (             ): the model premises (pass1_ok, printf_pieces, fp_calls) take the format with its NUL,
   fmt ++ [0]; astr_ok's fmt stays NUL-free (no fmt met both before).
   r3 (mmap-port       ): the destination lies above the image (AddrAU.img_hi <= D), so apart from ASan's runtime
   cells in .data; without it D =         (REAL(vfprintf)) met every premise and vsnprintf's `*c.s = 0` broke the
   interceptor's jump.
   r4 (mmap-port       ): pfx_ok, the shadow of musl's printf prefix string at         (printf_core copies a sign or
   a 0x prefix from it through ASan's memcpy, which checks it; without the premise its shadow could be poisoned and
   the run would report); and vsnprintf's va cells above its sp (printf_core's contract takes ap's cells above its
   frame).
   r5 (mmap-port, proving snprintf): snprintf's footprint takes the stack from lo through the caller's stack words
   as one range. The interceptor's va area (a3 .. a7 just below sp, then the stack words) is one range in
   vsnprintf's contract; the two ranges r4 gave meet at sp but do not make one (an access across sp is in neither).
   - snprintf: __interceptor_trampoline_snprintf -> ___interceptor_snprintf (frame 96: va_start over a3 .. a7 and the
     caller's stack words) -> ___interceptor_vsnprintf as above.
   The text is Common/PrintfL's printf_pieces, as DU/Pf/Pf_iface's vsnprintf_c_stmt / snprintf_c_stmt state it for
   the plain image; the post is theirs. What the ASan run adds is in the premises: the shadow of the destination,
   of the format and of every %s string (each read-checked), the stack shadow (the runtime's checks of musl's stack
   objects), the runtime cells (AsanW/Stdio_kit.ashenv), and the footprint. Statements only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep Arr FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

Abbreviation A6A_VSNPRINTF_TR := AddrAU.f___interceptor_trampoline_vsnprintf%Z.
Abbreviation A6A_SNPRINTF_TR := AddrAU.f___interceptor_trampoline_snprintf%Z.

(** the stack below the call's sp that vsnprintf may use: the interceptor's frame 2160, then the deeper of
    printf_common and musl's vsnprintf chain (304, ASan's vfprintf interceptor, musl's vfprintf 368, printf_core,
    __fwritex, sn_write 64 and ASan's memcpy with its AM_STK 4096), rounded up with room *)
Definition VSN6A_STK : Z := 16384.
(** snprintf: its interceptor's frame 96 on top *)
Definition SNP6A_STK : Z := 96 + VSN6A_STK.
(** the end of the image's first read-only segment (.rodata, .eh_frame); the R E segment follows it without a gap *)
Definition A6A_RO_HI : Z := AddrAU.sec_text_lo.

Section SNP. Context {rc : runConstT}.

Notation mem := (word -> option byte).

(** a format or a %s argument: a NUL-terminated string in the read-only image (with the aligned word after its NUL
    there too: musl's strnlen reads whole words), its bytes and NUL addressable (string literals are instrumented
    globals, so the granule holding the NUL may be partial), the 64-aligned window around it with writable shadow
    (Callee6a.asan_win: the region checks load aligned shadow words), and that shadow window in the footprint *)
Definition astr_ok (RNG : footprint) (m : mem) (a : Z) (s : list Z) : Prop :=
  bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ AddrAU.img_lo <= a /\ a + zlength s + 8 <= A6A_RO_HI
  /\ unpoisoned m a (a + zlength s + 1) /\ Callee6a.asan_win m a (zlength s + 1)
  /\ CalleeF6a.win_shad_rng RNG a (zlength s + 1).

(** musl's printf prefix string "-+   0X0x" (printf_core's out() of a sign or a 0x prefix copies from it, through
    ASan's memcpy): its 9 bytes addressable, its 64-aligned window with writable shadow, that window in the
    footprint (the bytes themselves are the image's: mem_inv) *)
Definition A6A_PFX : Z := AddrAU.a_printf_core_3.
Definition pfx_ok (RNG : footprint) (m : mem) : Prop :=
  unpoisoned m A6A_PFX (A6A_PFX + 9) /\ Callee6a.asan_win m A6A_PFX 9 /\ CalleeF6a.win_shad_rng RNG A6A_PFX 9.

(** the variadic arguments, one 8-byte slot each, in order (DU/Pf/Pf_iface.arg_static with astr_ok for %s) *)
Definition aarg_ok (RNG : footprint) (m : mem) (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => astr_ok RNG m (bv_unsigned w) s
  | PL.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PL.PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PL.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PL.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PL.PA_g _ => False
  end.
Fixpoint aargs_ok (RNG : footprint) (m : mem) (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => aarg_ok RNG m w a /\ aargs_ok RNG m slots' args'
                  end
  end.

(** returns r; the frame registers and the float registers but fa0 kept; the memory changes only in the stack
    window and the destination; the destination holds the first k = min(|o|, n - 1) bytes of the text, a NUL, and
    junk (DU/Pf/F_vsnprintf.vsnprintf_post) *)
Definition snp6a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32)
                    (junk' : list byte) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0];
                            CB (Z.to_nat (n - 1 - k)) junk'].

(** vsnprintf(D, n, fmt = A, ap = VA), 1 <= n < 2^31. Premises:
    - the destination: above the image, n writable bytes, shadow zero (ShadowA.shz) with an addressable window (Callee6a.asan_win),
      apart from the stack window;
    - the format (astr_ok, every conversion modelled: printf_pieces succeeds, no floating one), musl's prefix
      string (pfx_ok), and the va cells [slots] at VA (aargs_ok), above sp and apart from the destination;
    - the stack: the VSN6A_STK bytes below sp, writable, its shadow zero (StackA.stk_shz0) and its 64-aligned
      window addressable;
    - the runtime cells (ashenv), the stack-protector cells, mem_inv, frm0;
    - the footprint: the stack window and its shadow window, the image, the destination and its shadow window, the
      va cells (the shadow windows of the format and of the %s strings are in astr_ok) *)
Definition vsnprintf_run6a : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list PL.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAU.img_hi <= D ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz Segs6a.s6a_segs m D n -> Callee6a.asan_win m D n ->
    astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> pfx_ok RNG m ->
    bytes_at asegs m VA (u64s slots) -> aargs_ok RNG m slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - VSN6A_STK -> KHIGH <= lo -> bv_unsigned sp < 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 Segs6a.s6a_segs m (bv_unsigned sp) VSN6A_STK ->
    Callee6a.asan_win m (bv_unsigned sp - VSN6A_STK) VSN6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp <= D) ->
    0 <= VA -> VA + 8 * zlength slots <= 2^47 -> bv_unsigned sp <= VA ->
    (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> CalleeF6a.win_shad_rng RNG (bv_unsigned sp - VSN6A_STK) VSN6A_STK ->
    rng_aimg RNG -> rng RNG D n -> CalleeF6a.win_shad_rng RNG D n -> rng RNG VA (8 * zlength slots) ->
    evtF asegs RNG (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_VSNPRINTF_TR) fc None m (seg_rom asegs)).

(** snprintf(D, n, fmt = A, ...), 1 <= n < 2^31: the variadic arguments are a3 .. a7, then the caller's stack words
    [stw] at its sp (8 bytes each, as many as the format takes beyond five); the rest as vsnprintf_run6a, with the
    stack words in place of the va cells, and one footprint range from lo through the stack words (the
    interceptor's va area, a3 .. a7 just below sp and then the stack words, is one range for vsnprintf) *)
Definition snprintf_run6a : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list PL.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAU.img_hi <= D ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz Segs6a.s6a_segs m D n -> Callee6a.asan_win m D n ->
    astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> pfx_ok RNG m ->
    bytes_at asegs m (bv_unsigned sp) (u64s stw) -> aargs_ok RNG m ([a3; a4; a5; a6; a7] ++ stw) args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - SNP6A_STK -> KHIGH <= lo ->
    bv_unsigned sp + 8 * zlength stw < 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 Segs6a.s6a_segs m (bv_unsigned sp) SNP6A_STK ->
    Callee6a.asan_win m (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp + 8 * zlength stw <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> CalleeF6a.win_shad_rng RNG (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    rng RNG lo (bv_unsigned sp + 8 * zlength stw - lo) ->
    rng_aimg RNG -> rng RNG D n -> CalleeF6a.win_shad_rng RNG D n ->
    evtF asegs RNG (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_SNPRINTF_TR) fc None m (seg_rom asegs)).

End SNP.
