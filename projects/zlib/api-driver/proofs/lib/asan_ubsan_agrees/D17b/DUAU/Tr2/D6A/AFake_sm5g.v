(*                      (helper writer in               , owner          , released          ;                   ):
                                  = relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text
   D17b/DUA/Tr2/D6A/AFake_sm5g.v md5                                  (                  ): paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU
   by name. No value is changed. REVIEW decisions: REVIEW-DEC / REVIEW-HEX: VALUES of the ASan fake-stack layout, the same on
   both pins (class 5's frame-array / flag-array offsets, computed by the walked __asan_stack_malloc_5 from its own
   immediates, so the cold build checks them on the AU image; the shadow lengths / offsets, the shadow offset, the high-shadow
   bound):             rows by value. REVIEW-GOTREL: the .got cells spelled by AddrAU slot NAME (                   /       
   rule): sec_got_lo + 0x50 / + 0xb0 / + 0xd50 -> DTLS_on_tls_get_addr's _mm_1 / _mm_2 / _mm_3 (they hold the address of
   __sanitizer::common_flags_dont_use, the address of __sanitizer::current_verbosity, the TP offset of __sanitizer::dtls),
   + 0xd40 -> a___asan_stack_malloc_5_1 (the TLS descriptor of __asan::fake_stack_tls). Each name's AU value is
   sec_got_lo + that offset, and each slot holds the SAME symbol at the same offset on both pins (                 over both
   unstripped ELFs), not a label coincidence; each is read through AFake_arep.relro_word, whose rw_bytes_b premise
   vm_compute decides on the AU image, so a wrong cell fails the build.
   REVIEW-CODEBOUND (8): AddrAU.f___asan_stack_malloc_5 + 36 / + 148 are return pcs INSIDE the walked function, already AU
   code symbol + offset; the function's code is the same on both pins (relabel_au lists no REVIEW-DIFF for it) and the walk
   steps the AU image: kept. The 4 lemma statements that hold GOTREL cells are only respelled (addr! elaborates both
   spellings to the same literal): checked by Set Printing All Print dumps of all 11 names, raw relabel vs this text. The DUA text's own header follows. *)
(* reloc14 28fd7d7c104e848db232f1406dc2dd30 *)
(* mmap-port (A-RT, ASan line,           ): __asan_stack_malloc_5 (2048-byte frames, 512 slots) for ANY fake-stack
   state, generated from AFake_sm3g by                       The walk to the loop head is AFake_sm2's shape; the loop is
   an induction on the        left. Class 5's hint is the fake stack's sixth word (fs + 40), its flags start at
   fs + 35840, its frames at fs +        , the flag pointer is the frame's word at 2040, and its shadow is 32
   words. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg RtCells AProto ABase F_tryinit F_aunwind F_tlsga F_m2s_b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit FsKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFake_sm0g SmKit6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.

Lemma land_mask_mod5 : forall x, 0 <= x -> Z.land (x mod 18446744073709551616) 511 = Z.land x 511.
Proof.
  intros x Hx. change 511 with (Z.ones 9). rewrite !Z.land_ones by lia.
  symmetry. apply Znumtheory.Zmod_div_mod; [lia | lia | exists (2 ^ 55); reflexivity].
Qed.

Section CANSEC1. Context {rc : runConstT}.
Definition ASTKMALLOC5 : Z := AddrAU.f___asan_stack_malloc_5.

Definition sm5_Wg (sp fs flag F : Z) : list (Z * Z) :=
  [(sp - 208, sp); (fs + 40, fs + 48); (flag, flag + 1); (F + 24, F + 32); (F + 2040, F + 2048); (shad F, shad F + 256)].

Definition sm5_slots (m : amem) (fs : Z) : Prop :=
  forall pos, 0 <= pos < 512 ->
    (exists b, rw_cells asegs m (fs + 35840 + pos) [C1 b])
    /\ (exists j, rw_cells asegs m (fs + 5279744 + pos * 2048 + 24) [C8 j])
    /\ (exists j, rw_cells asegs m (fs + 5279744 + pos * 2048 + 2040) [C8 j])
    /\ (exists js : list word, length js = 32%nat /\ rw_cells asegs m (shad (fs + 5279744 + pos * 2048)) (map C8 js)).

Definition sm5_busy (m : amem) (fs h i : Z) : Prop :=
  forall j, 0 <= j < i -> exists b, m (wa (fs + 35840 + Z.land (h + j) 511)) = Some b /\ b <> Z_to_bv 8 0.

Definition sm5g_cpost (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (lo fs h : Z) (h0 h1 h2 h3 h4 : word) (hs : list byte) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ ((exists i, 0 <= i < 512 /\ sm5_busy m fs h i
          /\ a0 = Z_to_bv 64 (fs + 5279744 + Z.land (h + i) 511 * 2048)
          /\ rw_cells asegs m (fs + 35840 + Z.land (h + i) 511) [C1 (Z_to_bv 8 0)]
          /\ munch (sm5_Wg (bv_unsigned sp) fs (fs + 35840 + Z.land (h + i) 511) (fs + 5279744 + Z.land (h + i) 511 * 2048)) m m'
          /\ rw_cells asegs m' fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 (h + i + 1)); CB 40 hs]
          /\ rw_cells asegs m' (fs + 35840 + Z.land (h + i) 511) [C1 (Z_to_bv 8 1)]
          /\ rw_cells asegs m' (fs + 5279744 + Z.land (h + i) 511 * 2048 + 24) [C8 sp]
          /\ rw_cells asegs m' (fs + 5279744 + Z.land (h + i) 511 * 2048 + 2040) [C8 (Z_to_bv 64 (fs + 35840 + Z.land (h + i) 511))]
          /\ rw_cells asegs m' (shad (fs + 5279744 + Z.land (h + i) 511 * 2048)) (map C8 (repeat (Z_to_bv 64 0) 32)))
        \/ (a0 = Z_to_bv 64 0 /\ sm5_busy m fs h 512
            /\ munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 40, fs + 48)] m m'
            /\ rw_cells asegs m' fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 (h + 512)); CB 40 hs])).

(*           r2 speed (    , the Qed of stack_malloc5g_cspec, 3.97 s u): the found-slot branch of its LOOP induction
   is two segment lemmas, stated over the branch's whole proof context (printed by Show; image numerals refolded to
   AddrA forms that parse to the same literals; the ATOP bounds re-derived by atop_range): sm5g_found (the slot's
   frame set-up and the m2sb call) and sm5g_found_tail (the 32 shadow stores, the epilogue and the post). Their
   tactics are the original ones; stack_malloc5g_cspec's statement is unchanged. *)
(*           r2 speed (    ): sm5g_found_tail's Qed (2.56 s u) cut twice inside its 32 shadow stores, after the
   13th and the 26th, the same way (whole context by Show, refolded numerals, ATR re-derived): sm5g_found_tail2
   (stores 14..26) and sm5g_found_tail3 (stores 27..32, the epilogue and the post). *)
Lemma sm5g_found_tail3 :
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : amem),
    forall (lo ctx t B v fs h : Z),
    forall (h0 h1 h2 h3 h4 : word),
    forall (hs : list byte),
    forall (LO : lo <= bv_unsigned sp - 208),
    forall (CEIL : ATOP <= lo),
    forall (TP : tp = Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xc8))),
    forall (x13 : amem),
    forall (i flag F : Z),
    forall (m1 : amem),
    forall (INI : rt_inited m1),
    forall (TI : rw_cells asegs m1 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
    forall (TK : rw_cells asegs m1 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
    forall (T88 : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
    forall (TSD : rw_cells asegs m1 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 ctx)]),
    forall (REAL : rw_cells asegs m1 AddrAU.d__ZN14__interception19real___tls_get_addrE [C8 (Z_to_bv 64 ATLSGA)]),
    forall (DESC : rw_cells asegs m1 AddrAU.a___asan_stack_malloc_5_1 [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]),
    forall (DTVP : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0xc0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xe8))); C8 (Z_to_bv 64 fs)]),
    forall (DTV1 : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0xf0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0x8c8)))]),
    forall (G50 : rw_cells asegs m1 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_1 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
    forall (CF : rw_cells asegs m1 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89)) [C1 (Z_to_bv 8 1)]),
    forall (GB0 : rw_cells asegs m1 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer17current_verbosityE)]),
    forall (VERB : rw_cells asegs m1 AddrAU.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]),
    forall (G08 : rw_cells asegs m1 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 [C8 (Z_to_bv 64 8)]),
    forall (DV : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0xd0)) [C8 (Z_to_bv 64 B)]),
    forall (tb te : word),
    forall (SHB : rw_cells asegs m1 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]),
    forall (LAY : rw_cells asegs m1 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (CX0 : 0 < ctx),
    forall (CX1 : ctx + 4096 <= ATOP),
    forall (T0 : 0 < t),
    forall (T1 : t + 4096 <= ATOP),
    forall (BLO : iclr B 4096),
    forall (BHI : B + 4096 <= ATOP),
    forall (V : 0 < v < 2 ^ 64),
    forall (FLO : ablk fs (fs + 11571200)),
    forall (FHI : fs + 11571200 <= ATOP),
    forall (FAL : fs mod 4096 = 0),
    forall (HB : 0 <= h < 2 ^ 64),
    forall (LOG : rw_cells asegs m1 (fs + 88) [C8 (Z_to_bv 64 20)]),
    forall (NGC : rw_cells asegs m1 (fs + 96) [C1 (Z_to_bv 8 0)]),
    forall (SL : sm5_slots m fs),
    forall (RIMG : rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo))),
    forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
    forall (RCTX : rng RNG ctx 4096),
    forall (RT : rng RNG t 4096),
    forall (RB : rng RNG B 4096),
    forall (RFS : rng RNG fs 11571200),
    forall (RSH : rng RNG (shad fs) (shlen 11571200)),
    forall (FLOL : AddrAU.img_hi <= fs),
    forall (TC0 : tlsga_cells m t B v (Z_to_bv 64 fs)),
    forall (WM : wmono asegs m m1),
    forall (LO0 : 0 <= lo),
    forall (junk : list byte),
    forall (FR0 : rw_cells asegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI2 : mem_inv asegs m1),
    forall (ST : stk asegs m1 lo (bv_unsigned sp + -32)),
    forall (Ka : fs ≠ 0),
    forall (Kb : 0 = 0),
    forall (Kc0 : 0 < 512),
    forall (Kc1 : 512 < 9223372036854775808),
    forall (d : nat),
    forall (IH : ∀ (i : Z) (t0' a5' a7' : word), d = Z.to_nat (512 - i) → 0 <= i < 512 → sm5_busy m fs h i → evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (mkR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 36)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs) (Z_to_bv 64 (512 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 35840)) (Z_to_bv 64 511) a5' (Z_to_bv 64 (h + 512)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12) FR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 148)) fc None x13 (seg_rom asegs))),
    forall (t0' a5' a7' : word),
    forall (HD : S d = Z.to_nat (512 - i)),
    forall (HI : 0 <= i < 512),
    forall (BUSY : sm5_busy m fs h i),
    forall (pos : Z),
    forall (EPOS : pos = Z.land (h + i) 511),
    forall (PB : 0 <= pos < 512),
    forall (EFLAG : flag = fs + 35840 + pos),
    forall (FB : rw_cells asegs m flag [C1 (Z_to_bv 8 0)]),
    forall (j24 : word),
    forall (EF : F = fs + 5279744 + pos * 2048),
    forall (J24 : rw_cells asegs m (F + 24) [C8 j24]),
    forall (j504 : word),
    forall (J504 : rw_cells asegs m (F + 2040) [C8 j504]),
    forall (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 : word),
    forall (JL : 32%nat = 32%nat),
    forall (SH0 : rw_cells asegs m (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15; C8 q16; C8 q17; C8 q18; C8 q19; C8 q20; C8 q21; C8 q22; C8 q23; C8 q24; C8 q25; C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]),
    forall (Kd : bv_unsigned (Z_to_bv 8 0) = 0),
    forall (SHF : shad F = 0x7fff8000 + F / 8),
    forall (SHD : shad F + 256 <= fs ∨ fs + 11571200 <= shad F),
    forall (SHS : shad F + 256 <= bv_unsigned sp - 208),
    forall (MU : munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 40, fs + 48); (flag, flag + 1); (F + 24, F + 32); (F + 2040, F + 2048); (shad F, shad F + 256)] m m1),
    forall (HNT : rw_cells asegs m1 fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 (h + i + 1)); CB 40 hs]),
    forall (FB' : rw_cells asegs m1 flag [C1 (Z_to_bv 8 1)]),
    forall (J24' : rw_cells asegs m1 (F + 24) [C8 sp]),
    forall (J504' : rw_cells asegs m1 (F + 2040) [C8 (Z_to_bv 64 flag)]),
    forall (x14 x15 x16 x17 x18 x19 x20 x21 : word),
    forall (RSF : rng RNG (shad F) 256),
    forall (SH0' : rw_cells asegs m1 (shad F) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]),
    evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x19) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (shad F))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x14c)))) (TNode (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 F)) (TNode TEmpty (Some s9) TEmpty)) (Some x14) (TNode (TNode TEmpty (Some s5) TEmpty) (Some x17) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x20) TEmpty) (Some sp) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 20)) TEmpty) (Some (Z_to_bv 64 F)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x18) (TNode TEmpty (Some x11) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x1c0))) fc None m1 (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 i flag F m1 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 JL SH0 Kd SHF SHD SHS MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21 RSF SH0'.
      pose proof atop_range as ATR.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      do 6 zstep.
      lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
      release_frame FR0 ST9 (bv_unsigned sp).
      apply evtF_done. unfold sm5g_cpost.
      do 16 eexists. split; [reflexivity|].
      split; [exact WM|]. split; [exact MI2|]. split; [exact ST9|].
      left. exists i. split; [lia|]. split; [exact BUSY|].
      rewrite <- EPOS. replace (fs + 35840 + pos) with flag by lia. replace (fs + 5279744 + pos * 2048) with F by lia.
      split; [reflexivity|]. split; [exact FB|]. split; [exact MU|]. split; [exact HNT|].
      split; [exact FB'|]. split; [exact J24'|]. split; [exact J504'|]. exact SH0'.
Qed.

Lemma sm5g_found_tail2 :
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : amem),
    forall (lo ctx t B v fs h : Z),
    forall (h0 h1 h2 h3 h4 : word),
    forall (hs : list byte),
    forall (LO : lo <= bv_unsigned sp - 208),
    forall (CEIL : ATOP <= lo),
    forall (TP : tp = Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xc8))),
    forall (x13 : amem),
    forall (i flag F : Z),
    forall (m0 : amem),
    forall (INI : rt_inited m0),
    forall (TI : rw_cells asegs m0 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
    forall (TK : rw_cells asegs m0 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
    forall (T88 : rw_cells asegs m0 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
    forall (TSD : rw_cells asegs m0 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 ctx)]),
    forall (REAL : rw_cells asegs m0 AddrAU.d__ZN14__interception19real___tls_get_addrE [C8 (Z_to_bv 64 ATLSGA)]),
    forall (DESC : rw_cells asegs m0 AddrAU.a___asan_stack_malloc_5_1 [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]),
    forall (DTVP : rw_cells asegs m0 (addr! (AddrAU.d_builtin_tls + 0xc0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xe8))); C8 (Z_to_bv 64 fs)]),
    forall (DTV1 : rw_cells asegs m0 (addr! (AddrAU.d_builtin_tls + 0xf0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0x8c8)))]),
    forall (G50 : rw_cells asegs m0 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_1 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
    forall (CF : rw_cells asegs m0 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89)) [C1 (Z_to_bv 8 1)]),
    forall (GB0 : rw_cells asegs m0 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer17current_verbosityE)]),
    forall (VERB : rw_cells asegs m0 AddrAU.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]),
    forall (G08 : rw_cells asegs m0 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 [C8 (Z_to_bv 64 8)]),
    forall (DV : rw_cells asegs m0 (addr! (AddrAU.d_builtin_tls + 0xd0)) [C8 (Z_to_bv 64 B)]),
    forall (tb te : word),
    forall (SHB : rw_cells asegs m0 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]),
    forall (LAY : rw_cells asegs m0 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (CX0 : 0 < ctx),
    forall (CX1 : ctx + 4096 <= ATOP),
    forall (T0 : 0 < t),
    forall (T1 : t + 4096 <= ATOP),
    forall (BLO : iclr B 4096),
    forall (BHI : B + 4096 <= ATOP),
    forall (V : 0 < v < 2 ^ 64),
    forall (FLO : ablk fs (fs + 11571200)),
    forall (FHI : fs + 11571200 <= ATOP),
    forall (FAL : fs mod 4096 = 0),
    forall (HB : 0 <= h < 2 ^ 64),
    forall (LOG : rw_cells asegs m0 (fs + 88) [C8 (Z_to_bv 64 20)]),
    forall (NGC : rw_cells asegs m0 (fs + 96) [C1 (Z_to_bv 8 0)]),
    forall (SL : sm5_slots m fs),
    forall (RIMG : rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo))),
    forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
    forall (RCTX : rng RNG ctx 4096),
    forall (RT : rng RNG t 4096),
    forall (RB : rng RNG B 4096),
    forall (RFS : rng RNG fs 11571200),
    forall (RSH : rng RNG (shad fs) (shlen 11571200)),
    forall (FLOL : AddrAU.img_hi <= fs),
    forall (TC0 : tlsga_cells m t B v (Z_to_bv 64 fs)),
    forall (WM : wmono asegs m m0),
    forall (LO0 : 0 <= lo),
    forall (junk : list byte),
    forall (FR0 : rw_cells asegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI2 : mem_inv asegs m0),
    forall (ST : stk asegs m0 lo (bv_unsigned sp + -32)),
    forall (Ka : fs ≠ 0),
    forall (Kb : 0 = 0),
    forall (Kc0 : 0 < 512),
    forall (Kc1 : 512 < 9223372036854775808),
    forall (d : nat),
    forall (IH : ∀ (i : Z) (t0' a5' a7' : word), d = Z.to_nat (512 - i) → 0 <= i < 512 → sm5_busy m fs h i → evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (mkR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 36)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs) (Z_to_bv 64 (512 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 35840)) (Z_to_bv 64 511) a5' (Z_to_bv 64 (h + 512)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12) FR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 148)) fc None x13 (seg_rom asegs))),
    forall (t0' a5' a7' : word),
    forall (HD : S d = Z.to_nat (512 - i)),
    forall (HI : 0 <= i < 512),
    forall (BUSY : sm5_busy m fs h i),
    forall (pos : Z),
    forall (EPOS : pos = Z.land (h + i) 511),
    forall (PB : 0 <= pos < 512),
    forall (EFLAG : flag = fs + 35840 + pos),
    forall (FB : rw_cells asegs m flag [C1 (Z_to_bv 8 0)]),
    forall (j24 : word),
    forall (EF : F = fs + 5279744 + pos * 2048),
    forall (J24 : rw_cells asegs m (F + 24) [C8 j24]),
    forall (j504 : word),
    forall (J504 : rw_cells asegs m (F + 2040) [C8 j504]),
    forall (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 : word),
    forall (JL : 32%nat = 32%nat),
    forall (SH0 : rw_cells asegs m (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15; C8 q16; C8 q17; C8 q18; C8 q19; C8 q20; C8 q21; C8 q22; C8 q23; C8 q24; C8 q25; C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]),
    forall (Kd : bv_unsigned (Z_to_bv 8 0) = 0),
    forall (SHF : shad F = 0x7fff8000 + F / 8),
    forall (SHD : shad F + 256 <= fs ∨ fs + 11571200 <= shad F),
    forall (SHS : shad F + 256 <= bv_unsigned sp - 208),
    forall (MU : munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 40, fs + 48); (flag, flag + 1); (F + 24, F + 32); (F + 2040, F + 2048); (shad F, shad F + 256)] m m0),
    forall (HNT : rw_cells asegs m0 fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 (h + i + 1)); CB 40 hs]),
    forall (FB' : rw_cells asegs m0 flag [C1 (Z_to_bv 8 1)]),
    forall (J24' : rw_cells asegs m0 (F + 24) [C8 sp]),
    forall (J504' : rw_cells asegs m0 (F + 2040) [C8 (Z_to_bv 64 flag)]),
    forall (x14 x15 x16 x17 x18 x19 x20 x21 : word),
    forall (RSF : rng RNG (shad F) 256),
    forall (SH0' : rw_cells asegs m0 (shad F) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 q13; C8 q14; C8 q15; C8 q16; C8 q17; C8 q18; C8 q19; C8 q20; C8 q21; C8 q22; C8 q23; C8 q24; C8 q25; C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]),
    evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some x19) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (shad F))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x14c)))) (TNode (TNode (TNode TEmpty (Some x21) TEmpty) (Some (Z_to_bv 64 F)) (TNode TEmpty (Some s9) TEmpty)) (Some x14) (TNode (TNode TEmpty (Some s5) TEmpty) (Some x17) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x20) TEmpty) (Some sp) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 20)) TEmpty) (Some (Z_to_bv 64 F)) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some x18) (TNode TEmpty (Some x11) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x18c))) fc None m0 (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 i flag F m0 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 JL SH0 Kd SHF SHD SHS MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21 RSF SH0'.
      pose proof atop_range as ATR.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      exact (sm5g_found_tail3 RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 i flag F m1 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 JL SH0 Kd SHF SHD SHS MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21 RSF SH0').
Qed.

Lemma sm5g_found_tail :
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : amem),
    forall (lo ctx t B v fs h : Z),
    forall (h0 h1 h2 h3 h4 : word),
    forall (hs : list byte),
    forall (LO : lo <= bv_unsigned sp - 208),
    forall (CEIL : ATOP <= lo),
    forall (TP : tp = Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xc8))),
    forall (x13 : amem),
    forall (i flag F : Z),
    forall (m1 : amem),
    forall (INI : rt_inited m1),
    forall (TI : rw_cells asegs m1 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
    forall (TK : rw_cells asegs m1 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
    forall (T88 : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
    forall (TSD : rw_cells asegs m1 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 ctx)]),
    forall (REAL : rw_cells asegs m1 AddrAU.d__ZN14__interception19real___tls_get_addrE [C8 (Z_to_bv 64 ATLSGA)]),
    forall (DESC : rw_cells asegs m1 AddrAU.a___asan_stack_malloc_5_1 [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]),
    forall (DTVP : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0xc0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xe8))); C8 (Z_to_bv 64 fs)]),
    forall (DTV1 : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0xf0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0x8c8)))]),
    forall (G50 : rw_cells asegs m1 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_1 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
    forall (CF : rw_cells asegs m1 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89)) [C1 (Z_to_bv 8 1)]),
    forall (GB0 : rw_cells asegs m1 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer17current_verbosityE)]),
    forall (VERB : rw_cells asegs m1 AddrAU.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]),
    forall (G08 : rw_cells asegs m1 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 [C8 (Z_to_bv 64 8)]),
    forall (DV : rw_cells asegs m1 (addr! (AddrAU.d_builtin_tls + 0xd0)) [C8 (Z_to_bv 64 B)]),
    forall (tb te : word),
    forall (SHB : rw_cells asegs m1 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]),
    forall (LAY : rw_cells asegs m1 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (CX0 : 0 < ctx),
    forall (CX1 : ctx + 4096 <= ATOP),
    forall (T0 : 0 < t),
    forall (T1 : t + 4096 <= ATOP),
    forall (BLO : iclr B 4096),
    forall (BHI : B + 4096 <= ATOP),
    forall (V : 0 < v < 2 ^ 64),
    forall (FLO : ablk fs (fs + 11571200)),
    forall (FHI : fs + 11571200 <= ATOP),
    forall (FAL : fs mod 4096 = 0),
    forall (HB : 0 <= h < 2 ^ 64),
    forall (LOG : rw_cells asegs m1 (fs + 88) [C8 (Z_to_bv 64 20)]),
    forall (NGC : rw_cells asegs m1 (fs + 96) [C1 (Z_to_bv 8 0)]),
    forall (SL : sm5_slots m fs),
    forall (RIMG : rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo))),
    forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
    forall (RCTX : rng RNG ctx 4096),
    forall (RT : rng RNG t 4096),
    forall (RB : rng RNG B 4096),
    forall (RFS : rng RNG fs 11571200),
    forall (RSH : rng RNG (shad fs) (shlen 11571200)),
    forall (FLOL : AddrAU.img_hi <= fs),
    forall (TC0 : tlsga_cells m t B v (Z_to_bv 64 fs)),
    forall (WM : wmono asegs m m1),
    forall (LO0 : 0 <= lo),
    forall (junk : list byte),
    forall (FR0 : rw_cells asegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI2 : mem_inv asegs m1),
    forall (ST : stk asegs m1 lo (bv_unsigned sp + -32)),
    forall (Ka : fs ≠ 0),
    forall (Kb : 0 = 0),
    forall (Kc0 : 0 < 512),
    forall (Kc1 : 512 < 9223372036854775808),
    forall (d : nat),
    forall (IH : ∀ (i : Z) (t0' a5' a7' : word), d = Z.to_nat (512 - i) → 0 <= i < 512 → sm5_busy m fs h i → evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (mkR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 36)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs) (Z_to_bv 64 (512 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 35840)) (Z_to_bv 64 511) a5' (Z_to_bv 64 (h + 512)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12) FR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 148)) fc None x13 (seg_rom asegs))),
    forall (t0' a5' a7' : word),
    forall (HD : S d = Z.to_nat (512 - i)),
    forall (HI : 0 <= i < 512),
    forall (BUSY : sm5_busy m fs h i),
    forall (pos : Z),
    forall (EPOS : pos = Z.land (h + i) 511),
    forall (PB : 0 <= pos < 512),
    forall (EFLAG : flag = fs + 35840 + pos),
    forall (FB : rw_cells asegs m flag [C1 (Z_to_bv 8 0)]),
    forall (j24 : word),
    forall (EF : F = fs + 5279744 + pos * 2048),
    forall (J24 : rw_cells asegs m (F + 24) [C8 j24]),
    forall (j504 : word),
    forall (J504 : rw_cells asegs m (F + 2040) [C8 j504]),
    forall (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 : word),
    forall (JL : 32%nat = 32%nat),
    forall (SH0 : rw_cells asegs m (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15; C8 q16; C8 q17; C8 q18; C8 q19; C8 q20; C8 q21; C8 q22; C8 q23; C8 q24; C8 q25; C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]),
    forall (Kd : bv_unsigned (Z_to_bv 8 0) = 0),
    forall (SHF : shad F = 0x7fff8000 + F / 8),
    forall (SHD : shad F + 256 <= fs ∨ fs + 11571200 <= shad F),
    forall (SHS : shad F + 256 <= bv_unsigned sp - 208),
    forall (SH0' : rw_cells asegs m1 (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15; C8 q16; C8 q17; C8 q18; C8 q19; C8 q20; C8 q21; C8 q22; C8 q23; C8 q24; C8 q25; C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]),
    forall (MU : munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 40, fs + 48); (flag, flag + 1); (F + 24, F + 32); (F + 2040, F + 2048); (shad F, shad F + 256)] m m1),
    forall (HNT : rw_cells asegs m1 fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 (h + i + 1)); CB 40 hs]),
    forall (FB' : rw_cells asegs m1 flag [C1 (Z_to_bv 8 1)]),
    forall (J24' : rw_cells asegs m1 (F + 24) [C8 sp]),
    forall (J504' : rw_cells asegs m1 (F + 2040) [C8 (Z_to_bv 64 flag)]),
    forall (x14 x15 x16 x17 x18 x19 x20 x21 : word),
    evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (mkR (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x14c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp x14 x0 x1 sp (Z_to_bv 64 F) (Z_to_bv 64 (shad F)) x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12) FR (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x14c))) fc None m1 (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 i flag F m1 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 JL SH0 Kd SHF SHD SHS SH0' MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21.
      pose proof atop_range as ATR.
      zstep. zstep. zstep.
      assert (RSF : rng RNG (shad F) 256).
      { eapply rng_sub'; [exact RSH|]. rewrite SHF. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
        clear - FLOL FHI EF PB. Z.div_mod_to_equations. lia. }
      (*           r2 speed (    ): the 11-15 `do 32 zstep` split, one step per sentence *)
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      zstep.
      exact (sm5g_found_tail2 RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 i flag F m0 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 JL SH0 Kd SHF SHD SHS MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21 RSF SH0').
Qed.

Lemma sm5g_found :
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : amem),
    forall (lo ctx t B v fs h : Z),
    forall (h0 h1 h2 h3 h4 : word),
    forall (hs : list byte),
    forall (LO : lo <= bv_unsigned sp - 208),
    forall (CEIL : ATOP <= lo),
    forall (TP : tp = Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xc8))),
    forall (x13 : amem),
    forall (INI : rt_inited x13),
    forall (TI : rw_cells asegs x13 AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)]),
    forall (TK : rw_cells asegs x13 AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]),
    forall (T88 : rw_cells asegs x13 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 AddrAU.d___pthread_tsd_main)]),
    forall (TSD : rw_cells asegs x13 AddrAU.d___pthread_tsd_main [C8 (Z_to_bv 64 ctx)]),
    forall (CT : rw_cells asegs x13 (ctx + 152) [C8 (Z_to_bv 64 t)]),
    forall (REAL : rw_cells asegs x13 AddrAU.d__ZN14__interception19real___tls_get_addrE [C8 (Z_to_bv 64 ATLSGA)]),
    forall (DESC : rw_cells asegs x13 AddrAU.a___asan_stack_malloc_5_1 [C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 18446744073709549568)]),
    forall (DTVP : rw_cells asegs x13 (addr! (AddrAU.d_builtin_tls + 0xc0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0xe8))); C8 (Z_to_bv 64 fs)]),
    forall (DTV1 : rw_cells asegs x13 (addr! (AddrAU.d_builtin_tls + 0xf0)) [C8 (Z_to_bv 64 (addr! (AddrAU.d_builtin_tls + 0x8c8)))]),
    forall (G50 : rw_cells asegs x13 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_1 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]),
    forall (CF : rw_cells asegs x13 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89)) [C1 (Z_to_bv 8 1)]),
    forall (GB0 : rw_cells asegs x13 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_2 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer17current_verbosityE)]),
    forall (VERB : rw_cells asegs x13 AddrAU.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]),
    forall (G08 : rw_cells asegs x13 AddrAU.a__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_3 [C8 (Z_to_bv 64 8)]),
    forall (DV : rw_cells asegs x13 (addr! (AddrAU.d_builtin_tls + 0xd0)) [C8 (Z_to_bv 64 B)]),
    forall (BD : rw_cells asegs x13 (B + 24) [C8 (Z_to_bv 64 v)]),
    forall (tb te : word),
    forall (T48 : rw_cells asegs x13 (t + 48) [C8 tb; C8 te]),
    forall (SHB : rw_cells asegs x13 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]),
    forall (LAY : rw_cells asegs x13 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]),
    forall (CX0 : 0 < ctx),
    forall (CX1 : ctx + 4096 <= ATOP),
    forall (T0 : 0 < t),
    forall (T1 : t + 4096 <= ATOP),
    forall (BLO : iclr B 4096),
    forall (BHI : B + 4096 <= ATOP),
    forall (V : 0 < v < 2 ^ 64),
    forall (FLO : ablk fs (fs + 11571200)),
    forall (FHI : fs + 11571200 <= ATOP),
    forall (FAL : fs mod 4096 = 0),
    forall (HNT : rw_cells asegs x13 fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 h); CB 40 hs]),
    forall (HB : 0 <= h < 2 ^ 64),
    forall (LOG : rw_cells asegs x13 (fs + 88) [C8 (Z_to_bv 64 20)]),
    forall (NGC : rw_cells asegs x13 (fs + 96) [C1 (Z_to_bv 8 0)]),
    forall (SL : sm5_slots m fs),
    forall (RIMG : rng RNG AddrAU.img_lo (addr! (AddrAU.img_hi - AddrAU.img_lo))),
    forall (RSTK : rng RNG lo (bv_unsigned sp - lo)),
    forall (RCTX : rng RNG ctx 4096),
    forall (RT : rng RNG t 4096),
    forall (RB : rng RNG B 4096),
    forall (RFS : rng RNG fs 11571200),
    forall (RSH : rng RNG (shad fs) (shlen 11571200)),
    forall (FLOL : AddrAU.img_hi <= fs),
    forall (TC0 : tlsga_cells m t B v (Z_to_bv 64 fs)),
    forall (MU : munch [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 40, fs + 48)] m x13),
    forall (WM : wmono asegs m x13),
    forall (LO0 : 0 <= lo),
    forall (junk : list byte),
    forall (FR0 : rw_cells asegs x13 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word),
    forall (MI2 : mem_inv asegs x13),
    forall (ST : stk asegs x13 lo (bv_unsigned sp + -32)),
    forall (Ka : fs ≠ 0),
    forall (Kb : 0 = 0),
    forall (Kc0 : 0 < 512),
    forall (Kc1 : 512 < 9223372036854775808),
    forall (d : nat),
    forall (IH : ∀ (i : Z) (t0' a5' a7' : word), d = Z.to_nat (512 - i) → 0 <= i < 512 → sm5_busy m fs h i → evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (mkR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 36)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs) (Z_to_bv 64 (512 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 35840)) (Z_to_bv 64 511) a5' (Z_to_bv 64 (h + 512)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12) FR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 148)) fc None x13 (seg_rom asegs))),
    forall (i : Z),
    forall (t0' a5' a7' : word),
    forall (HD : S d = Z.to_nat (512 - i)),
    forall (HI : 0 <= i < 512),
    forall (BUSY : sm5_busy m fs h i),
    forall (pos : Z),
    forall (EPOS : pos = Z.land (h + i) 511),
    forall (PB : 0 <= pos < 512),
    forall (fb : byte),
    forall (flag : Z),
    forall (EFLAG : flag = fs + 35840 + pos),
    forall (FB : rw_cells asegs m flag [C1 fb]),
    forall (j24 : word),
    forall (J24 : rw_cells asegs m (fs + 5279744 + pos * 2048 + 24) [C8 j24]),
    forall (j504 : word),
    forall (J504 : rw_cells asegs m (fs + 5279744 + pos * 2048 + 2040) [C8 j504]),
    forall (js : list word),
    forall (JL : length js = 32%nat),
    forall (SH0 : rw_cells asegs m (shad (fs + 5279744 + pos * 2048)) (map C8 js)),
    forall (FB' : rw_cells asegs x13 flag [C1 fb]),
    forall (Kd : bv_unsigned fb = 0),
    evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x12) TEmpty) (Some (Z_to_bv 64 flag)) TEmpty) (Some x1) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 (fs + 4096))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x24)))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 pos)) TEmpty) (Some (Z_to_bv 64 fs)) (TNode TEmpty (Some s9) TEmpty)) (Some (Z_to_bv 64 (bv_unsigned fb))) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (fs + 35840))) (TNode TEmpty (Some x10) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 (h + 512))) TEmpty) (Some sp) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (h + i))) (TNode TEmpty (Some x9) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -32))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 20)) TEmpty) (Some (Z_to_bv 64 (512 - i))) (TNode TEmpty (Some s10) TEmpty)) (Some x0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 511)) (TNode TEmpty (Some x11) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrAU.f___asan_stack_malloc_5 + 0x10c))) fc None x13 (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 INI TI TK T88 TSD CT REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV BD tb te T48 SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HNT HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 MU WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH i t0' a5' a7' HD HI BUSY pos EPOS PB fb flag EFLAG FB j24 J24 j504 J504 js JL SH0 FB' Kd.
      pose proof atop_range as ATR.
      assert (FB0 : fb = Z_to_bv 8 0).
      { apply bv_eq. rewrite Kd. reflexivity. }
      subst fb.
      remember (fs + 5279744 + pos * 2048) as F eqn:EF.
      assert (J24' : rw_cells asegs x13 (F + 24) [C8 j24]).
      { eapply rw_cells_transport; [subst F; exact J24 | exact MU | exact WM | cbn; lia]. }
      assert (J504' : rw_cells asegs x13 (F + 2040) [C8 j504]).
      { eapply rw_cells_transport; [subst F; exact J504 | exact MU | exact WM | cbn; lia]. }
      assert (SHF : shad F = 0x7fff8000 + F / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      assert (SHD : shad F + 256 <= fs \/ fs + 11571200 <= shad F).
      { pose proof FLO as FLOB. unfold ablk, AIMG_HI, KLS in FLOB. rewrite SHF. subst F. clear - FLOB FHI PB ATR. lia. }
      assert (SHS : shad F + 256 <= bv_unsigned sp - 208).
      { rewrite SHF. clear - ATR CEIL LO FHI PB EF. Z.div_mod_to_equations. lia. }
      destruct js as [|q0 [|q1 [|q2 [|q3 [|q4 [|q5 [|q6 [|q7 [|q8 [|q9 [|q10 [|q11 [|q12 [|q13 [|q14 [|q15 [|q16 [|q17 [|q18 [|q19 [|q20 [|q21 [|q22 [|q23 [|q24 [|q25 [|q26 [|q27 [|q28 [|q29 [|q30 [|q31 [|q32 js]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; cbn [length] in JL; try discriminate JL. cbn [map] in SH0.
      (*           r2 speed (    , the Qed): the 33 impossible lengths close by discriminate (a constructor clash), not lia *)
      assert (SH0' : rw_cells asegs x13 (shad F) [C8 q0; C8 q1; C8 q2; C8 q3; C8 q4; C8 q5; C8 q6; C8 q7; C8 q8; C8 q9; C8 q10; C8 q11; C8 q12; C8 q13; C8 q14; C8 q15; C8 q16; C8 q17; C8 q18; C8 q19; C8 q20; C8 q21; C8 q22; C8 q23; C8 q24; C8 q25; C8 q26; C8 q27; C8 q28; C8 q29; C8 q30; C8 q31]).
      { eapply rw_cells_transport; [subst F; exact SH0 | exact MU | exact WM | cbn; lia]. }
      assert (MU2 : munch (sm5_Wg (bv_unsigned sp) fs flag F) m x13).
      { eapply munch_weaken; [| exact MU]. intros y Hy. unfold sm5_Wg in Hy. cbn in Hy |- *. tauto. }
      clear MU. rename MU2 into MU. unfold sm5_Wg in MU.
      zstep. zstep. zstep.
      zstep.
      zstep.
      zstep. zstep. zstep. zstep.
      zstep. zstep. zstep.
      match goal with |- context [Z_to_bv 64 (fs + 36864 + (5242880 + Z.shiftl pos 11))] =>
        replace (fs + 36864 + (5242880 + Z.shiftl pos 11)) with F by (rewrite Z.shiftl_mul_pow2 by lia; change (2^11) with 2048; lia) end.
      zstep. zstep.
      zstep.
      zstep. call m2sb_spec;
        first [ eassumption
              | (pose proof FLO as FLOB; unfold ablk, AIMG_HI, KLS in FLOB; rewrite unsigned_lit by (atop_facts; lia); unfold KLOW, KHIGH, KEND;
                 destruct FLOB as [FLOB|FLOB]; [left|right]; atop_facts; clear - FLOB FHI EF PB; lia)
              | idtac ].
      rewrite unsigned_lit by lia.
      exact (sm5g_found_tail RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 i flag F m1 INI TI TK T88 TSD REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV tb te SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH t0' a5' a7' HD HI BUSY pos EPOS PB EFLAG FB j24 EF J24 j504 J504 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 JL SH0 Kd SHF SHD SHS SH0' MU HNT FB' J24' J504' x14 x15 x16 x17 x18 x19 x20 x21).
Qed.

Lemma stack_malloc5g_cspec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (FR : bvmap 5 word) fc (m : amem) (lo ctx t B v fs h : Z) (h0 h1 h2 h3 h4 : word) (hs : list byte),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 208 -> ATOP <= lo ->
  tp = Z_to_bv 64 ATP ->
  rt_inited m ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  tlsga_cells m t B v (Z_to_bv 64 fs) ->
  rt_shbase m -> rt_layout m ->
  0 < ctx -> ctx + 4096 <= ATOP -> 0 < t -> t + 4096 <= ATOP -> iclr B 4096 -> B + 4096 <= ATOP -> 0 < v < 2^64 ->
  ablk fs (fs + 11571200) -> fs + 11571200 <= ATOP -> fs mod 4096 = 0 ->
  rw_cells asegs m fs [C8 h0; C8 h1; C8 h2; C8 h3; C8 h4; C8 (Z_to_bv 64 h); CB 40 hs] -> 0 <= h < 2^64 ->
  rw_cells asegs m (fs + 88) [C8 (Z_to_bv 64 20)] -> rw_cells asegs m (fs + 96) [C1 (Z_to_bv 8 0)] ->
  sm5_slots m fs ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG B 4096 ->
  rng RNG fs 11571200 -> rng RNG (shad fs) (shlen 11571200) ->
  evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 ASTKMALLOC5) fc None m (seg_rom asegs)).
Proof.
  intros until hs.
  intros MI ST LO CEIL TP INI TI TK T88 TSD CT TC SHB LAY CX0 CX1 T0 T1 BLO BHI V
         FLO FHI FAL HNT HB LOG NGC SL
         RIMG RSTK RCTX RT RB RFS RSH.
  pose proof (ablk_lin _ _ FLO) as (FLOL & _ & _ & _). unfold AIMG_HI in FLOL.
  pose proof TC as TC0. destruct TC as (REAL & DESC & DTVP & DTV1 & G50 & CF & GB0 & VERB & G08 & DV & BD & (tb & te & T48)).
  pose proof (munch_refl [(bv_unsigned sp - 208, bv_unsigned sp); (fs + 40, fs + 48)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold AIMG_HI, AREAL_TLSGA, AFSDESC, ATP, ADTV, GOT_CFLAGS, ACFLAGS, ACF137, AVERB, ADTLSV, ATSDI, ATSDK, ATP88, ATSD, ASTKMALLOC5 in *.
  lit_in DTVP; lit_in DTV1.
  carve_frame 32%nat ST.
  do 5 zstep.
  zstep.
  zstep. zstep.
  zstep.
  zstep.
  box RCTX; box RT; box RB.
  call_sp tlsga_icpt_spec;
    first [ exact MI | exact ST | exact TP | reflexivity | exact INI | exact TI | exact TK | exact T88 | exact TSD | exact CT
          | (unfold tlsga_cells; repeat lazymatch goal with |- _ /\ _ => split end; first [eassumption | do 2 eexists; eassumption])
          | exact RIMG | (unbox RCTX; exact RCTX) | (unbox RT; exact RT) | (unbox RB; exact RB) | exact BLO
          | lia | solve_rng | idtac ].
  unbox RCTX; unbox RT; unbox RB.
  rename POST into ST. unfold ATP.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI2 end.
  zstep.
  zstep. if_cases Ka; zify_cond Ka; [exfalso; clear - Ka FLOL; lia|].
  zstep; rewrite zxb_lit by lia.
  zstep.
  zstep. if_cases Kb; zify_cond Kb; [| exfalso; clear - Kb; lia].
  zstep. zstep. zstep.
  zstep; lits.
  zstep. if_cases Kc; zify_cond Kc; [exfalso; clear - Kc; lia|].
  zstep. zstep. zstep. zstep. zstep.
  zstep.
  do 9 zstep.
  (* the loop head [a1115], after i         a0 =        left, a2 = h + i *)
  assert (LOOP : forall (d : nat) (i : Z) (t0' a5' a7' : word),
    d = Z.to_nat (512 - i) -> 0 <= i < 512 -> sm5_busy m fs h i ->
    evtF asegs RNG (sm5g_cpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo fs h h0 h1 h2 h3 h4 hs m)
      (MS (mkR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 0x24)) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' x0 x1 sp (Z_to_bv 64 fs)
               (Z_to_bv 64 (512 - i)) (Z_to_bv 64 (fs + 4096)) (Z_to_bv 64 (h + i)) (Z_to_bv 64 (fs + 35840))
               (Z_to_bv 64 511) a5' (Z_to_bv 64 (h + 512)) a7' (Z_to_bv 64 20) s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x10 x11 x12)
          FR (Z_to_bv 64 (AddrAU.f___asan_stack_malloc_5 + 0x94)) fc None x13 (seg_rom asegs))).
  { intros d. induction d as [|d IH]; intros i t0' a5' a7' HD HI BUSY; [lia|].
    zstep. zstep.
    rewrite (land_mask_mod5 (h + i)) by lia.
    remember (Z.land (h + i) 511) as pos eqn:EPOS.
    assert (PB : 0 <= pos < 512) by (subst pos; change 511 with (Z.ones 9); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    destruct (SL pos PB) as ((fb & FB) & (j24 & J24) & (j504 & J504) & (js & JL & SH0)).
    remember (fs + 35840 + pos) as flag eqn:EFLAG.
    assert (FB' : rw_cells asegs x13 flag [C1 fb]).
    { eapply rw_cells_transport; [exact FB | exact MU | exact WM | cbn; lia]. }
    zstep.
    pose proof atop_range as ATR.
    zstep. if_cases Kd.
    { (* the flag is 0: take slot pos *)
      zify_cond Kd.
      exact (sm5g_found RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo ctx t B v fs h h0 h1 h2 h3 h4 hs LO CEIL TP x13 INI TI TK T88 TSD CT REAL DESC DTVP DTV1 G50 CF GB0 VERB G08 DV BD tb te T48 SHB LAY CX0 CX1 T0 T1 BLO BHI V FLO FHI FAL HNT HB LOG NGC SL RIMG RSTK RCTX RT RB RFS RSH FLOL TC0 MU WM LO0 junk FR0 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 MI2 ST Ka Kb Kc0 Kc1 d IH i t0' a5' a7' HD HI BUSY pos EPOS PB fb flag EFLAG FB j24 J24 j504 J504 js JL SH0 FB' Kd). }
    { (* the flag is set: next      , or none left *)
      zify_cond Kd.
      assert (BUSY' : sm5_busy m fs h (i + 1)).
      { intros j Hj. destruct (Z.eq_dec j i) as [->|NE]; [| apply BUSY; lia].
        exists fb. split; [| intros E; apply Kd; rewrite E; reflexivity].
        rewrite <- EPOS, <- EFLAG. apply (rw_C1_high m flag fb FB). lia. }
      zstep. zstep.
      rewrite sm_swrap32_small by lia.
      zstep. if_cases Ke; zify_cond Ke.
      { (*        left: back to the loop head *)
        replace (h + i + 1) with (h + (i + 1)) by lia.
        replace (512 - i + -1) with (512 - (i + 1)) by lia.
        try rewrite Z.mod_small in Ke by lia.
        eapply (IH (i + 1)); [lia | lia | exact BUSY']. }
      { (* every slot busy: the hint moves past them all, return 0 *)
        try rewrite Z.mod_small in Ke by lia.
        assert (I16 : i = 511) by lia. subst i.
        zstep. zstep.
        do 6 zstep.
        lazymatch goal with H : stk asegs _ lo _ |- _ => rename H into ST9 end.
        lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI9 end.
        release_frame FR0 ST9 (bv_unsigned sp).
        apply evtF_done. unfold sm5g_cpost.
        do 16 eexists. split; [reflexivity|].
        split; [exact WM|]. split; [exact MI9|]. split; [exact ST9|].
        right. split; [reflexivity|]. split; [exact BUSY'|]. split; [exact MU| exact HNT]. } } }
  replace (Z_to_bv 64 h) with (Z_to_bv 64 (h + 0)) by (f_equal; lia).
  eapply (LOOP (Z.to_nat 512) 0); [reflexivity | lia | intros j Hj; lia].
Qed.

End CANSEC1.
