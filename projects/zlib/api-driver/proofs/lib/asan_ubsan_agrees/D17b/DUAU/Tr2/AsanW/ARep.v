(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* RETARGET (         ,            ,            's        assignment):                (            + symbol rows: every
   11-15 object + offset -> the same AU object + offset; .got slots by            's checked rows) and by hand:
   - the two .got slots retarget_r1 left: &real_memset -> sec_got_lo + 0x80, lsan's TLS-offset slot (datum 0x10) ->
     sec_got_lo + 0xcb8 (                       on the AU pin: the same .got offsets and data as 11-15);
   - SecondaryAllocatorName's datum, the address of the .rodata string "LargeMmapAllocator" (no symbol): sec_rodata_lo +
     0x92ad on the AU pin (                          );
   - the RELRO page's shadow (an 11-15 literal) -> ASHOFF + AddrAU.seg2_lo / 8, as the AU ABase.artcells writes it;
   - Lib.AddrEval imported for addr!. ASan layout / data constants keep their 11-15 hex form (            rows). *)
(* reloc17b 955709f2c52895e6c5e5d1bc9cf059de *)
(* reloc14 ae33f55290b4df0d26664f8f8a5223df *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* RETARGET (         ): addr! for the AU symbol + offset forms, as AU ABase / AImg *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition AMAGIC : Z := 0xCC6E96B9CC6E96B9.  (* [comment removed for export] *)
Definition ARI_STRIDE : Z := 128.         (* [comment removed for export] *)
Definition ASTATS_WORDS : nat := 46%nat.  (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Inductive bstate :=
| BLive (p : aptr)       (* [comment removed for export] *)
| BQuar                  (* [comment removed for export] *)
| BBatch.                (* [comment removed for export] *)

Record xbusy := mkXBusy {
  xb_class : Z;          (* [comment removed for export] *)
  xb_slot : Z;           (* [comment removed for export] *)
  xb_n : Z;              (* [comment removed for export] *)
  xb_st : bstate;
  xb_b1 : Z;             (* [comment removed for export] *)
  xb_ctx : Z             (* [comment removed for export] *)
}.

Record xclass := mkXClass {
  xc_free : list Z;      (* [comment removed for export] *)
  xc_cache : list Z      (* [comment removed for export] *)
}.

(* [comment removed for export] *)
Record aconc := mkAConc {
  x_cls : Z -> xclass;
  x_busy : list xbusy
}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition aregion (L : alayout) (c : Z) : Z := al_space_beg L + c * K_REGION.
Definition aslot_addr (L : alayout) (c k : Z) : Z := aregion L c + k * size_of_class c.
Definition afreearr (L : alayout) (c : Z) : Z := aregion L c + K_FREEARR_OFF.
Definition aregion_info (L : alayout) (c : Z) : Z := al_space_beg L + K_SPACE_SIZE + c * ARI_STRIDE.
Definition acompact (c k : Z) : Z := k * (size_of_class c / 16).
(* [comment removed for export] *)
Definition xb_alloc (L : alayout) (b : xbusy) : Z := aslot_addr L (xb_class b) (xb_slot b).
Definition xb_user (L : alayout) (b : xbusy) : Z := xb_alloc L b + rz_size (xb_n b).
Definition xb_hdr (L : alayout) (b : xbusy) : Z := xb_user L b - 16.
(* [comment removed for export] *)
Definition ndist (st : astate) (c : Z) : Z := c_allocated_user (get_cls st c) / size_of_class c.

(* [comment removed for export] *)
Definition busy_of (X : aconc) (c k : Z) : option xbusy :=
  List.find (fun b => (xb_class b =? c) && (xb_slot b =? k)) (x_busy X).
Definition busy_slots (X : aconc) (c : Z) : list Z :=
  List.map xb_slot (List.filter (fun b => xb_class b =? c) (x_busy X)).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition junk_at (m : amem) (A len : Z) : Prop :=
  exists bs, rw_cells asegs m A [CB (Z.to_nat len) bs].
(* [comment removed for export] *)
Definition fill_at (m : amem) (A len v : Z) : Prop :=
  rw_cells asegs m A [CB (Z.to_nat len) (repeat (Z_to_bv 8 v) (Z.to_nat len))].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition arep_rt (L : alayout) (m : amem) : Prop :=
     rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x50)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address);
                                C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrAU.d__ZN6__asan11kHighMemEndE)]
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x80)) [C8 (Z_to_bv 64 AddrAU.d__ZN14__interception11real_memsetE)]                                   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0xbc8)) [C8 (Z_to_bv 64 AddrAU.d__ZN6__asan21replace_intrin_cachedE)]
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0xcb8)) [C8 (Z_to_bv 64 0x10)]                                       (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrAU.f_memcpy); C8 (Z_to_bv 64 AddrAU.f_memset)]         (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xe20)) [C8 (Z_to_bv 64 (2^40)); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048); C1 (Z_to_bv 8 1)]
                                                                                            (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE [C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 256); C4 (Z_to_bv 64 1024); C4 (Z_to_bv 64 16); C4 (Z_to_bv 64 2048)]
                                                                                            (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c)) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x55)) [C1 (Z_to_bv 8 1)]                                           (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]                                 (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]                                           (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]                         (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]   (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL19malloc_context_sizeE [C4 (Z_to_bv 64 30)]                                         (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizerL23allocator_out_of_memoryE [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0)]        (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]                                       (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizerL7MFHooksE [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]                       (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x20)) [C8 (Z_to_bv 64 0x1e00010000)]                               (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x22)) [C1 (Z_to_bv 8 1)]                                           (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x78)) [C8 (Z_to_bv 64 18446744073709551615)]                                    (* [comment removed for export] *)
  /\ rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells asegs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d_builtin_tls + 0xd8)) [C4 (Z_to_bv 64 0)]                                          (* [comment removed for export] *)
  /\ rw_cells asegs m (al_ctx L + 8) [C4 (Z_to_bv 64 0)]                                    (* [comment removed for export] *)
  /\ rw_cells asegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))].                          (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ainstance (L : alayout) (st : astate) (m : amem) : Prop :=
     rw_cells asegs m (AINSTANCE + 32) [C8 (Z_to_bv 64 (al_space_beg L))]                  (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 48) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]   (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 64) [C8 (Z_to_bv 64 4096)]                              (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 72) [C8 (Z_to_bv 64 (al_ptr_array L))]                  (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 112) [C8 (Z_to_bv 64 (a_nres st)); C8 (Z_to_bv 64 (a_nsec st))]   (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0)]                                (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 984) [C1 (Z_to_bv 8 0)]                                (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 40) [C4 (Z_to_bv 64 4294967295)]                        (* [comment removed for export] *)
  /\ rw_cells asegs m (AINSTANCE + 56) [C1 (Z_to_bv 8 0)].                                (* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition acache_addr (L : alayout) (c : Z) : Z := al_t L + 208 + c * 80.
Definition acache_cells (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let xc := x_cls X c in
  exists tail : list word,
     rw_cells asegs m (acache_addr L c)
       [C4 (Z_to_bv 64 (c_count (get_cls st c))); C4 (Z_to_bv 64 (max_count st c));
        C8 (Z_to_bv 64 (if a_cinit st then size_of_class c else 0))]
  /\ u32arr asegs m (acache_addr L c + 16) (map (fun k => Z_to_bv 64 (acompact c k)) (xc_cache xc) ++ tail)
  /\ (length (xc_cache xc) + length tail = 16)%nat.

(* [comment removed for export] *)
Definition athread (L : alayout) (st : astate) (X : aconc) (m : amem) : Prop :=
     rw_cells asegs m (al_t L) [C8 (Z_to_bv 64 (al_ctx L)); C8 (Z_to_bv 64 (al_top L)); C8 (Z_to_bv 64 (al_bot L))]
  /\ rw_cells asegs m (al_t L + 40) [C1 (Z_to_bv 8 0)]                 (* [comment removed for export] *)
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> acache_cells L st X m c)
  /\ junk_at m (al_t L + 2768) 32                                       (* [comment removed for export] *)
  /\ (exists sj, u64arr asegs m (al_t L + 2800) sj /\ length sj = ASTATS_WORDS)   (* [comment removed for export] *)
  /\ rw_cells asegs m (al_t L + 3168) [C1 (Z_to_bv 8 0)]               (* [comment removed for export] *)
  (* mmap-port (hnr_env_a,           ): AsanThread::fake_stack_ (D6A/ThreadA.thread_hnrA's cell: 0 before the first fake
     frame, the fake region after), and the stack's shadow above ATOP, writable, which __asan_handle_no_return reads and
     unpoisons *)
  /\ (exists fs, rw_cells asegs m (al_t L + 72) [C8 (Z_to_bv 64 fs)] /\ (fs = 0 \/ fs = al_fake L))
  /\ wr_at asegs m (shad ATOP) (shlen (al_top L - ATOP)).

(* [comment removed for export] *)
Definition aregion_cells (L : alayout) (st : astate) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in
     rw_cells asegs m (aregion_info L c) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]            (* [comment removed for export] *)
  /\ rw_cells asegs m (aregion_info L c + 16)
       [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 (c_mapped_free_array r));
        C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0) (* [comment removed for export] *);
        C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0) (* [comment removed for export] *)]
  /\ junk_at m (aregion_info L c + 64) 4                                                    (* [comment removed for export] *)
  /\ rw_cells asegs m (aregion_info L c + 68) [C1 (Z_to_bv 8 0)]                            (* [comment removed for export] *)
  /\ junk_at m (aregion_info L c + 72) 56.                                                  (* [comment removed for export] *)

(* [comment removed for export] *)
Definition afreearray (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in let xc := x_cls X c in
     u32arr asegs m (afreearr L c) (map (fun k => Z_to_bv 64 (acompact c k)) (xc_free xc))
  /\ junk_at m (afreearr L c + 4 * c_num_freed r) (c_mapped_free_array r - 4 * c_num_freed r)
  /\ junk_at m (shad (afreearr L c)) (shlen (c_mapped_free_array r)).        (* [comment removed for export] *)

(* [comment removed for export] *)
Definition bstate_byte (s : bstate) : option Z :=
  match s with BLive _ => Some 2 | BQuar => Some 3 | BBatch => None end.

Definition aslot_busy (L : alayout) (m : amem) (b : xbusy) : Prop :=
  let c := xb_class b in let S := size_of_class c in
  let AB := xb_alloc L b in let n := xb_n b in let rz := rz_size n in let UB := AB + rz in let HB := UB - 16 in
  match xb_st b with
  | BBatch => junk_at m AB S    (* [comment removed for export] *)
  | s =>
       (16 < rz -> rw_cells asegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 HB)] /\ junk_at m (AB + 16) (rz - 32))
    /\ (exists stb, bstate_byte s = Some stb /\
           rw_cells asegs m HB [C1 (Z_to_bv 8 stb); C1 (Z_to_bv 8 (xb_b1 b)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 (xb_ctx b))])
    /\ junk_at m UB (S - rz)
  end.

Definition aslots (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
     (forall k, 0 <= k < ndist st c ->
        match busy_of X c k with
        | None => junk_at m (aslot_addr L c k) S
        | Some b => aslot_busy L m b
        end)
  /\ junk_at m (aregion L c + c_allocated_user r) (c_mapped_user r - c_allocated_user r).

(* [comment removed for export] *)
Definition granules (n : Z) : Z := shlen (n + 7).      (* [comment removed for export] *)
Definition block_shadow_bytes (n : Z) : list byte :=
  repeat (Z_to_bv 8 0) (Z.to_nat (shlen n)) ++
  (if n mod 8 =? 0 then [] else [Z_to_bv 8 (n mod 8)]).
Definition slot_shadow_bytes (S : Z) (b : option xbusy) : list byte :=
  match b with
  | None => repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen S))
  | Some b =>
      let n := xb_n b in let rz := rz_size n in
      let mid := match xb_st b with
                 | BLive _ => block_shadow_bytes n
                 | BQuar => repeat (Z_to_bv 8 0xfd) (Z.to_nat (granules n))
                 | BBatch => repeat (Z_to_bv 8 0xfa) (Z.to_nat (granules n))
                 end in
      repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen rz)) ++ mid
      ++ repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen S - shlen rz - granules n))
  end.
Definition aslot_shadow (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
     (forall k, 0 <= k < ndist st c ->
        rw_cells asegs m (shad (aslot_addr L c k)) [CB (Z.to_nat (shlen S)) (slot_shadow_bytes S (busy_of X c k))])
  /\ fill_at m (shad (aregion L c + c_allocated_user r)) (shlen (c_mapped_user r - c_allocated_user r)) 0xfa.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition awf (L : alayout) (st : astate) (X : aconc) : Prop :=
     a_space_beg st = al_space_beg L /\ a_ptr_array st = al_ptr_array L
  /\ al_space_beg L mod K_ALIGN = 0 /\ 0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP
  (* [comment removed for export] *)
  /\ (forall c, 1 <= c < K_NUM_CLASSES ->
        let r := get_cls st c in let xc := x_cls X c in let S := size_of_class c in
           0 <= c_allocated_user r <= c_mapped_user r /\ (c_mapped_user r <= K_FREEARR_OFF /\ c_mapped_user r + 64 <= UWIN)   (* [comment removed for export] *)
        /\ c_allocated_user r mod S = 0 /\ c_mapped_user r mod K_USER_MAP = 0
        /\ 0 <= c_num_freed r /\ 4 * c_num_freed r <= c_mapped_free_array r <= K_FREEARR_MAX /\ c_mapped_free_array r mod K_FREEARR_MAP = 0
        /\ Z.of_nat (length (xc_free xc)) = c_num_freed r
        /\ Z.of_nat (length (xc_cache xc)) = c_count r /\ 0 <= c_count r <= max_count st c
        /\ List.NoDup (xc_free xc ++ xc_cache xc ++ busy_slots X c)
        /\ (forall k, In k (xc_free xc ++ xc_cache xc ++ busy_slots X c) -> 0 <= k < ndist st c))
  (* [comment removed for export] *)
  /\ (forall c, ~ (1 <= c < K_NUM_CLASSES) -> get_cls st c = aclass0)
  (* [comment removed for export] *)
  /\ (forall b, In b (x_busy X) ->
        1 <= xb_class b < K_NUM_CLASSES
        /\ match xb_st b with
           | BLive p => 1 <= xb_n b <= AREQMAX /\ rounded_size (xb_n b) + rz_size (xb_n b) <= size_of_class (xb_class b)
                        /\ 0 <= xb_b1 b < 256 /\ Z.land (xb_b1 b) 3 = 1 (* [comment removed for export] *)
                        /\ 0 <= xb_ctx b < 2^31
                        /\ (a_live st) !! p = Some (CPrim (xb_class b) (xb_n b))
           | BQuar => 1 <= xb_n b <= AREQMAX /\ rounded_size (xb_n b) + rz_size (xb_n b) <= size_of_class (xb_class b)
                        /\ 0 <= xb_b1 b < 256 /\ Z.land (xb_b1 b) 3 = 1 /\ 0 <= xb_ctx b < 2^31      (* [comment removed for export] *)
           | BBatch => xb_class b = K_BATCH_CLASS                           (* [comment removed for export] *)
           end)
  /\ (forall p c n, (a_live st) !! p = Some (CPrim c n) -> exists b, In b (x_busy X) /\ xb_st b = BLive p /\ xb_class b = c /\ xb_n b = n)
  /\ (forall p ch, (a_live st) !! p = Some ch -> (p < a_next st)%N)           (* [comment removed for export] *)
  /\ (forall b1 b2, In b1 (x_busy X) -> In b2 (x_busy X) -> xb_st b1 = xb_st b2 -> (exists p, xb_st b1 = BLive p) -> b1 = b2)
  (* mmap-port (         , AFreeRec's (A)): the thread cache is initialized once anything is busy. Every busy
     entry (a live or quarantined primary chunk, or a batch slot) came from a cache allocation, which runs
     InitCache first, and nothing clears a_cinit *)
  /\ (x_busy X <> [] -> a_cinit st = true).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Record aholes := mkAHoles {
  ah_quar : alayout -> astate -> aconc -> amem -> Prop;
  ah_sec : alayout -> astate -> aconc -> amem -> Prop;
  ah_depot : alayout -> amem -> Prop;
  ah_fake : alayout -> list ablock -> amem -> Prop     (* [comment removed for export] *)
}.

(* [comment removed for export] *)
Definition arelro (m : amem) : Prop := forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None.

(* [comment removed for export] *)
Definition azero (m : amem) (A n : Z) : Prop :=
  (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) /\ wr_at asegs m A n.
Definition ashadow_avail (L : alayout) (st : astate) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in
     azero m (shad (aregion L c + c_mapped_user r)) (shlen (K_FREEARR_OFF - c_mapped_user r))
  /\ azero m (shad (afreearr L c + c_mapped_free_array r)) (shlen (K_FREEARR_MAX - c_mapped_free_array r)).

(* [comment removed for export] *)
Definition arep_rt2 (m : amem) : Prop :=
     rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) [C1 (Z_to_bv 8 0)]          (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) [C8 (Z_to_bv 64 0)]         (* [comment removed for export] *)
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrAU.f_memchr)]. (* [comment removed for export] *)

(* [comment removed for export] *)
Definition arep_rt3 (m : amem) : Prop :=
     (*           fix1 (          ): REAL(vfprintf) / REAL(vsnprintf) at the ELF's values (an older set's two literals before) *)
     rw_cells asegs m AddrAU.d__ZN14__interception13real_vfprintfE [C8 (Z_to_bv 64 AddrAU.f_vfprintf); C8 (Z_to_bv 64 AddrAU.f_vsnprintf)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception9real_readE [C8 (Z_to_bv 64 AddrAU.f_read)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 AddrAU.f_fwrite)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64 AddrAU.f_strnlen)]
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 AddrAU.f_memchr)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8)) [C8 (Z_to_bv 64 0x101010101010101)]
  /\ rw_cells asegs m AddrAU.d___asan_option_detect_stack_use_after_return [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x60)) [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]
  (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE); C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE)]
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE [C8 (Z_to_bv 64 (addr! (AddrAU.sec_rodata_lo + 0x92ad)))]   (* the .data cell holds the address of the .rodata string "LargeMmapAllocator" (no symbol of its own; AU: .rodata + 0x92ad, read off the AU pin by                           ) *)
  /\ rw_cells asegs m AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xd8)) [C8 (Z_to_bv 64 0x10101000100)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf0)) [C8 (Z_to_bv 64 0x101000100000000)]
  /\ (exists cb : list byte, rw_cells asegs m AddrAU.d___stack_chk_guard [CB 8 cb])   (* [comment removed for export] *)
  /\ rw_cells asegs m (addr! (AddrAU.d___libc + 0x30)) [C8 (Z_to_bv 64 4096)]
  (*           fix2 (          ): REAL(strlen) = f_strlen (the ELF's .data), for ABase.artcells *)
  /\ rw_cells asegs m AddrAU.d__ZN14__interception11real_strlenE [C8 (Z_to_bv 64 AddrAU.f_strlen)]
  (*           fix3 (          ): the RELRO page's shadow as registration left it, for ABase.artcells *)
  /\ rw_cells asegs m (addr! (ASHOFF + AddrAU.seg2_lo / 8)) [CB 1024 ARELRO_SH_BYTES].

Definition AREP (H : aholes) (L : alayout) (st : astate) (X : aconc) (m : amem) : Prop :=
     awf L st X
  /\ arep_rt L m
  /\ ainstance L st m
  /\ athread L st X m
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> aregion_cells L st m c /\ afreearray L st X m c /\ aslots L st X m c /\ aslot_shadow L st X m c)
  /\ ah_quar H L st X m /\ ah_sec H L st X m /\ ah_depot H L m
  /\ arelro m
  /\ arep_rt2 m
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> ashadow_avail L st m c)
  /\ arep_rt3 m.                                       (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section KitStatements.
Variable H : aholes.

(* [comment removed for export] *)
Definition kit_cache_pop_stmt : Prop :=
  forall L st X m c cnt, AREP H L st X m -> 1 <= c < K_NUM_CLASSES ->
  c_count (get_cls st c) = cnt -> 0 < cnt ->
  exists k chunks,
       nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k
    /\ busy_of X c k = None /\ 0 <= k < ndist st c
    /\ rw_cells asegs m (acache_addr L c)
         [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 (max_count st c)); C8 (Z_to_bv 64 (size_of_class c))]
    /\ u32arr asegs m (acache_addr L c + 16) chunks /\ length chunks = 16%nat
    /\ nth_error chunks (Z.to_nat (cnt - 1)) = Some (Z_to_bv 64 (acompact c k))
    /\ junk_at m (aslot_addr L c k) (size_of_class c)
    /\ fill_at m (shad (aslot_addr L c k)) (shlen (size_of_class c)) 0xfa.

(* [comment removed for export] *)
Definition kit_malloc_fast_stmt : Prop :=
  forall L st X m m' c k n (p : aptr) b1 ctx,
  AREP H L st X m -> 1 <= c < K_NUM_CLASSES -> is_primary n = true -> class_id (needed_size n) = c ->
  0 < c_count (get_cls st c) ->
  nth_error (xc_cache (x_cls X c)) (Z.to_nat (c_count (get_cls st c) - 1)) = Some k ->
  (a_live st) !! p = None -> 0 <= b1 < 0x80 -> 0 <= ctx < 2^31 ->
  let b := mkXBusy c k n (BLive p) b1 ctx in
  let st' := set_next (N.succ (a_next st)) (set_live (<[p := CPrim c n]> (a_live st))
               (put_cls c (cls_set_count (c_count (get_cls st c) - 1) (get_cls st c)) st)) in
  (* [comment removed for export] *)
  (m' = m -> False) ->
  AREP H L st' (mkAConc (x_cls X) (b :: x_busy X)) m'.

(* [comment removed for export] *)
(* [comment removed for export] *)End KitStatements.
End CANSEC1.
(* [comment removed for export] *)
