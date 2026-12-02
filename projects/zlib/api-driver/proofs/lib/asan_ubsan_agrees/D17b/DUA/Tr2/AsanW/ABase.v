(*                               r2 retarget (ASan pin         ) of 11-15 D17b/AsanW/ABase.v (                                                 md5                                 ), base            relabel e3. Hand rows: see                                            *)
(* reloc14 620a8705ceea8ed4a24b08508a3fc82e *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation amem := (word -> option byte).

(* [comment removed for export] *)
(* [comment removed for export] *)

Definition AMALLOC_SYM : Z := AddrA.f___interceptor_trampoline_malloc.    (* [comment removed for export] *)
Definition AFREE_SYM : Z := AddrA.f___interceptor_trampoline_free.      (* [comment removed for export] *)
Definition AMALLOC_PC : Z := (AddrA.f____interceptor_malloc + 0xc8).     (* [comment removed for export] *)
Definition AFREE_PC : Z := (AddrA.f____interceptor_free + 0x138).       (* [comment removed for export] *)
Definition AMALLOC_STACK : Z := 4096.     (* [comment removed for export] *)
Definition AFREE_STACK : Z := 8192.
(* r2: the thread pointer musl's __init_tls sets: builtin_tls + 200 (sizeof struct pthread); r2's __init_tls computes
   tls_size / td / dtv as 11-15's (only builtin_tls's size and its overflow path changed: AsanW/EVID-init_tls.diff), and
   r2's PT_TLS is 11-15's (memsz 0x14, align 8). Start-up value:            to confirm on the PT_TLS path. *)
Definition ATP : Z := addr! (AddrA.d_builtin_tls + 0xc8).           (* [comment removed for export] *)
(* [comment removed for export] *)      (* [comment removed for export] *)
Definition AREQMAX : Z := 2^29 - 2^16.    (* [comment removed for export] *)
Definition UDEPTH : nat := 28%nat.        (* [comment removed for export] *)

(* [comment removed for export] *)
Definition AIMG_LO : Z := AddrA.img_lo.
Definition AIMG_HI : Z := AddrA.img_hi.
(* zlib 1.4 (      ): the 1.4 link's GNU_RELRO is [[a1115], [a1115]) (readelf -l: LOAD [a1115] filesz 0x1548 memsz
   0x21e0; .init_array [a1115], .fini_array [a1115], .data.rel.ro [a1115], .got [a1115]), so its pages are
   [[a1115], [a1115]) (the loaded segment ([a1115], 0x3000)); it was [[a1115], [a1115]) at 1.3.1. exit reads the
   .fini_array at [a1115] *)
(* r2: GNU_RELRO is the RW1 LOAD (readelf -l), pages [seg2_lo, seg2_hi), 0x2000 long *)
Definition ARELRO_LO : Z := AddrA.seg2_lo.
Definition ARELRO_HI : Z := AddrA.seg2_hi.
(* [comment removed for export] *)

(* [comment removed for export] *)
(* ASan runtime layout (not image addresses), spelled through LibA.Shadow (KLOW = the shadow offset, KHIGH = the
   high-memory start); r2's ASan runtime code is 11-15's up to relocation (                    0 DIFF among 608
   asan_*/sanitizer_* functions), so the 11-15 values stand. KLS = KLOW - one page (the shadow reservation's start). *)
Definition KLS : Z := addr! (KLOW - 4096).
Definition sclr (a n : Z) : Prop := a + n <= KLS \/ (addr! KHIGH) <= a.
Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
Section ABLK. Context {rc : runConstT}.
Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ ((addr! KHIGH) <= lo /\ hi <= ATOP).

Lemma ablk_sub : forall lo hi lo' hi', ablk lo hi -> lo <= lo' -> hi' <= hi -> ablk lo' hi'.
Proof. intros lo hi lo' hi' H A B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
(* [comment removed for export] *)
Lemma ablk_lin : forall lo hi, ablk lo hi -> AIMG_HI <= lo /\ 0 <= lo /\ hi <= ATOP /\ hi + 8 <= 2^47.
Proof. intros lo hi H. atop_facts. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ablk_app_blk : forall lo hi, ablk lo hi -> lo <= hi -> app_blk lo hi.
Proof. intros lo hi H LE. atop_facts. unfold ablk, app_blk, AIMG_HI, KLS, KLOW, KHIGH, KEND in *. lia. Qed.
(* [comment removed for export] *)
Lemma ablk_clear_band : forall lo hi a, ablk lo hi -> KLS <= a < (addr! KHIGH) -> ~ (lo <= a < hi).
Proof. intros lo hi a H B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
Lemma ablk_disj_band : forall lo hi, ablk lo hi -> hi <= KLS \/ (addr! KHIGH) <= lo.
Proof. intros lo hi H. unfold ablk in H. lia. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wclr (iv : Z * Z) : Prop := AIMG_HI <= fst iv /\ sclr (fst iv) (snd iv - fst iv).
Lemma wclr_high : forall lo hi, (addr! KHIGH) <= lo -> wclr (lo, hi).
Proof. intros lo hi H. unfold wclr, sclr, AIMG_HI. cbn [fst snd]. lia. Qed.
Lemma wclr_ablk : forall lo hi a b, ablk lo hi -> lo <= a -> b <= hi -> wclr (a, b).
Proof. intros lo hi a b H A B. unfold wclr, sclr, ablk, AIMG_HI, KLS in *. cbn [fst snd]. lia. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wclr_disjoint_band : forall W a n, Forall wclr W -> KLS <= a -> a + n <= (addr! KHIGH) -> disjoint_from W a n.
Proof.
  intros W a n FW H1 H2. induction W as [|[lo hi] W IH]; [exact I|]. inversion FW as [|y l F1 F2]; subst.
  unfold wclr, sclr in F1. cbn [fst snd] in F1. cbn. split; [lia| apply IH; exact F2].
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma shad_in_band : forall a, 0 <= a < 2^47 -> KLS + 4096 <= shad a < (addr! KHIGH).
Proof. intros a H. rewrite shad_div. unfold KLS, ASHOFF. Z.div_mod_to_equations. lia. Qed.
End ABLK.

(**           fix3: the shadow of the RELRO page [[a1115], [a1115]) (shad [a1115] = [a1115], 1024 bytes): 0, but
    over the five RELRO globals [[a1115], [a1115]), 0 over each one's bytes and 0xf9 (kAsanGlobalRedzoneMagic) over
    its redzone (every size is a multiple of 8); nothing else in the page is ever poisoned *)
Definition ARELRO_SH_BYTES : list byte :=
  map (Z_to_bv 8)
    (repeat 0 92                       (* [[a1115], [a1115]) (S17: the five globals moved +0x1c0, 280 -> 336; S18: +0x160, 336 -> 380; zlib 1.4 (      ): the five globals are at [[a1115], [a1115]), 380 -> 92) *)
     ++ repeat 0 20 ++ repeat 0xf9 4   (* configuration_table: 160 bytes, size_with_redzone 192 *)
     ++ repeat 0 4 ++ repeat 0xf9 4    (* static_l_desc: 32 / 64 *)
     ++ repeat 0 4 ++ repeat 0xf9 4    (* static_d_desc: 32 / 64 *)
     ++ repeat 0 4 ++ repeat 0xf9 4    (* static_bl_desc: 32 / 64 *)
     ++ repeat 0 10 ++ repeat 0xf9 6   (* z_errmsg: 80 / 128 *)
     ++ repeat 0 868).                 (* [[a1115], [a1115]), musl's stdout pointer among it (S17: 680 -> 624; S18: 624 -> 580; zlib 1.4: 580 -> 868) *)

(* [comment removed for export] *)
(* r2 start-up value: to confirm (          ). The 11-15 values are kept for the cells the ASan runtime writes at
   start-up: __asan_shadow_memory_dynamic_address (KLOW), __asan_option_detect_stack_use_after_return (1), asan_inited
   and its neighbour (1, 1), kHighMemEnd / kMidMemBeg / kMidMemEnd (2^47 - 1, 0, 0), can_poison_memory (1),
   malloc_context_size (30), PageSizeCached (4096), common_flags +0x20 / +0x50 / +0x78 / +0xf8, asan_flags +0x60 (1),
   current_verbosity (0). Ground: the runtime's code is 11-15's up to relocation. The RELRO shadow block is what
   __asan_register_globals writes from r2's asan_globals table (checked against the ELF, see its comment below).
   Load-time values checked against the r2 ELF: the .got slots (            ) and the REAL() slots in .data. *)
Definition artcells (m : amem) : Prop :=
     rw_cells asegs m (addr! (AddrA.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer14PageSizeCachedE)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrA.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address);
                                C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan11kHighMemEndE)]   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrA.sec_got_lo + 0xbc8)) [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrA.f_memcpy); C8 (Z_to_bv 64 AddrA.f_memset)]         (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 (addr! KLOW))]                                (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d___asan_option_detect_stack_use_after_return [C4 (Z_to_bv 64 1)]                                          (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]                         (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 (addr! (2^47 - 1))); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]                                           (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN6__asanL19malloc_context_sizeE [C4 (Z_to_bv 64 30)]                                         (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]                                       (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x20) [C8 (Z_to_bv 64 (addr! (30 * 2^32 + 2^16)))]                               (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64 18446744073709551615)]                                    (* [comment removed for export] *)
  (* [comment removed for export] *)
  (*           fix1 (          ): REAL(vfprintf) = vfprintf [a1115], REAL(vsnprintf) = vsnprintf [a1115], the set-16
     ELF's .data (the relocated [[a1115]; [a1115]] named the u2 link's slot order; no run held it) *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception13real_vfprintfE [C8 (Z_to_bv 64 AddrA.f_vfprintf); C8 (Z_to_bv 64 AddrA.f_vsnprintf)]
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrA.f_memchr)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception9real_readE [C8 (Z_to_bv 64 AddrA.f_read)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 AddrA.f_fwrite)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64 AddrA.f_strnlen)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrA.f_memchr)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x50) [C8 (Z_to_bv 64 4294967296)]                                 (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) [C8 (Z_to_bv 64 (addr! (Z.ones 64 / 255)))]                          (* [comment removed for export] *)
  (* [comment removed for export] *)
  /\ rw_cells asegs m (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x60) [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m AddrA.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]
  (*           fix2 (          ): REAL(strlen) = strlen [a1115], the set-16 ELF's .data (the strlen interceptor's
     CalleeI6a.rt_real_slots;        's RTSL) *)
  /\ rw_cells asegs m AddrA.d__ZN14__interception11real_strlenE [C8 (Z_to_bv 64 AddrA.f_strlen)]
  (*           fix3 (          ): the RELRO page's shadow as registration left it (the five RELRO globals'
     redzones; musl's stdout pointer's byte): no client address, so only the heap invariant carries it (note
     defect1220) *)
  (* r2: the block starts 92 granules below configuration_table, as in 11-15; r2 keeps the five globals contiguous with
     11-15's sizes (asan_globals records 157..161: 160/192, 32/64 x3, 80/128) and musl's stdout pointer at the same
     place, and asan_globals registers nothing else in the block's 8192 bytes (its last 0x300 lie past RELRO, below .data) *)
  /\ rw_cells asegs m (addr! (shad (AddrA.d_configuration_table - 92 * 8))) [CB 1024 ARELRO_SH_BYTES].

(* [comment removed for export] *)
Definition in_ranges (l : list (Z * Z)) (a : Z) : Prop := exists iv, In iv l /\ fst iv <= a < snd iv.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition AINSTANCE : Z := AddrA.d__ZN6__asanL8instanceE.     (* [comment removed for export] *)
Definition AFLAGS : Z := AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE.        (* [comment removed for export] *)
Definition ACFLAGS : Z := AddrA.d__ZN11__sanitizer21common_flags_dont_useE.       (* [comment removed for export] *)
Definition AINITED : Z := AddrA.d__ZN6__asanL11asan_initedE.       (* [comment removed for export] *)
Definition ACANPOISON : Z := AddrA.d__ZN6__asanL17can_poison_memoryE.    (* [comment removed for export] *)
(* [comment removed for export] *)      (* [comment removed for export] *)
(* [comment removed for export] *)      (* [comment removed for export] *)
(* [comment removed for export] *)      (* [comment removed for export] *)
(* [comment removed for export] *)      (* [comment removed for export] *)
(* [comment removed for export] *)     (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)Definition APGSZ : Z := AddrA.d__ZN11__sanitizer14PageSizeCachedE.         (* [comment removed for export] *)
Definition ATSDI : Z := AddrA.d__ZN6__asanL14tsd_key_initedE.         (* [comment removed for export] *)
Definition ATSDK : Z := AddrA.d__ZN6__asanL7tsd_keyE.         (* [comment removed for export] *)
Definition ATP88 : Z := addr! (ATP - 88).       (* [comment removed for export] *)
Definition ATSD : Z := AddrA.d___pthread_tsd_main.          (* [comment removed for export] *)
(* [comment removed for export] *)
(* r2 .got slots found by content (            ): +0x40 holds &PageSizeCached, +0x50.. the six runtime-layout pointers *)
Definition GOT_PGSZ : Z := addr! (AddrA.sec_got_lo + 0x40).      (* [comment removed for export] *)
Definition GOT_CFLAGS : Z := addr! (AddrA.sec_got_lo + 0x50).    (* [comment removed for export] *)
(* [comment removed for export] *)    (* [comment removed for export] *)
(* [comment removed for export] *)   (* [comment removed for export] *)
(* [comment removed for export] *)   (* [comment removed for export] *)
(* [comment removed for export] *)   (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Record alayout := mkALayout {
  al_V : nat -> Z;            (* [comment removed for export] *)
  al_w : bool;                (* [comment removed for export] *)
  al_U : list (list Z)        (* [comment removed for export] *)
}.
(* [comment removed for export] *)
Definition al_sp0 (L : alayout) : Z := 32768 * al_V L 0%nat + 16 * al_V L 6%nat.       (* [comment removed for export] *)
Definition al_top (L : alayout) : Z := page_round_up_Z (al_sp0 L - 0xa0).              (* [comment removed for export] *)
Definition al_bot (L : alayout) : Z := al_top L - 8388608.                            (* [comment removed for export] *)
Definition al_t (L : alayout) : Z := 4096 * al_V L 240%nat.                             (* [comment removed for export] *)
Definition al_ctx (L : alayout) : Z := 4096 * al_V L 241%nat.                           (* [comment removed for export] *)
Definition al_space_beg (L : alayout) : Z := 4096 * (al_V L 221%nat - al_V L 222%nat) + 65536.
Definition al_ptr_array (L : alayout) : Z := 4096 * al_V L 239%nat.
Definition al_nodes (L : alayout) : Z := 4096 * al_V L 485%nat.                         (* [comment removed for export] *)
Definition al_store (L : alayout) : Z := 4096 * al_V L 486%nat.                         (* [comment removed for export] *)
Definition al_fake (L : alayout) : Z := 4096 * al_V L 406%nat.                          (* [comment removed for export] *)
Definition AUMAX : Z := 4096.                                                           (* [comment removed for export] *)

Inductive abkind := ABHeap (p : aptr) | ABFake (cls : Z).
Record ablock := mkABlock { ab_kind : abkind; ab_addr : Z; ab_size : Z }.
Notation HB p A n := (mkABlock (ABHeap p) A n).

Definition in_block (LB : list ablock) (a : Z) : Prop :=
  exists b, In b LB /\ ab_addr b <= a < ab_addr b + ab_size b.
Definition in_fake (LB : list ablock) (a : Z) : Prop :=
  exists cls A n, In (mkABlock (ABFake cls) A n) LB /\ A <= a < A + n.

Definition abkind_eqb (k k' : abkind) : bool :=
  match k, k' with
  | ABHeap p, ABHeap p' => (p =? p')%N
  | ABFake c, ABFake c' => c =? c'
  | _, _ => false
  end.
Definition lb_remove (p : aptr) (LB : list ablock) : list ablock :=
  filter (fun b => negb (abkind_eqb (ab_kind b) (ABHeap p))) LB.
(* [comment removed for export] *)
Definition hb_ids (LB : list ablock) : list aptr :=
  flat_map (fun b => match ab_kind b with ABHeap p => [p] | ABFake _ => [] end) LB.

(* [comment removed for export] *)
Definition ablock_range {rc : runConstT} (A n : Z) : Prop :=
  ablk A (A + n) /\ 0 <= n /\ A + n <= ATOP /\ A mod 16 = 0.     (* [comment removed for export] *)

(* [comment removed for export] *)
Definition ablock_shadow (m : amem) (A n : Z) : Prop :=
  forall g, 0 <= g -> 8 * g < n ->
    m (wa (shad A + g)) = Some (Z_to_bv 8 (if 8 * g + 8 <=? n then 0 else n - 8 * g)).

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Inductive uchain (m : amem) (top pc : Z) : Z -> Z -> nat -> list Z -> Prop :=
| uc_stop : forall prev frame k,
    ~ (prev < frame /\ frame < top - 16 /\ frame mod 8 = 0 /\ (0 < k)%nat) ->
    uchain m top pc prev frame k []
| uc_lowpc : forall prev frame k fp ra,
    prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
    bytes_at asegs m (frame - 16) (le8 (Z_to_bv 64 fp)) ->
    bytes_at asegs m (frame - 8) (le8 (Z_to_bv 64 ra)) ->
    0 <= ra < 4096 ->
    uchain m top pc prev frame k []
| uc_step : forall prev frame k fp ra tr,
    prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
    bytes_at asegs m (frame - 16) (le8 (Z_to_bv 64 fp)) ->
    bytes_at asegs m (frame - 8) (le8 (Z_to_bv 64 ra)) ->
    4096 <= ra < 2^64 -> 0 <= fp < 2^64 ->
    uchain m top pc frame fp (if ra =? pc then k else Nat.pred k) tr ->
    uchain m top pc prev frame k ((if ra =? pc then [] else [ra]) ++ tr).

(* [comment removed for export] *)
Lemma uchain_frame : forall m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr ->
  (forall a, frame - 16 <= a < top -> m' (wa a) = m (wa a)) ->
  uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H. induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra | prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; intros HM.
  - apply uc_stop. exact Hn.
  - eapply uc_lowpc; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
  - eapply uc_step; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd. rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct (Z_lt_le_dec frame fp) as [LT|GE].
      * apply IH. intros a Ha. apply HM. lia.
      * (* [comment removed for export] *)
        inversion HC; subst; [apply uc_stop; assumption | exfalso; lia | exfalso; lia].
Qed.

