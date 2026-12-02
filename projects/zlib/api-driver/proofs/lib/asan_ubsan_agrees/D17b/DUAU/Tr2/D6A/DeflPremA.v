(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                                ,                 11-15 ASan+UBSan text                           (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder: Both/D6A/X ->
   DUAU/Tr2/D6A/X; AddrA -> AddrAU, DAImg -> DAUImg), 11-15 addresses in comments shown as [a1115].
   RETARGET r1: no address literal in the code. The configuration table and the three deflate functions are AddrAU names
   (d_configuration_table, f_deflate_stored / f_deflate_fast / f_deflate_slow), the RELRO bounds AsanW/ABase's ARELRO_LO /
   ARELRO_HI; the one number left, 65535, is the 16-bit mask of gzh_extra_len (not an address). The ROM lemma
   cfg_func_cellA is re-checked by its own proof over the r2 AU image (DAUImg.psegs). *)
(* reloc14 ca6abc76c8819b6d8a65a4b8b473e84d *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan deflate(), r1             + got_tabs_cellA, the .got cells of the trees tables (              ), and
   relro_rdnA; r0           ;           item 2 =        's        item 5): the two premises of deflate()'s
   ASan contract that no stage group owns.
   (1) The configuration_table cell G4's `jalr` reads (+0x21b0 .. +0x2200): `ld a2, 8(table + 16 * level)` after a
       shadow check of that 8-byte field. The table (AddrAU.d_configuration_table, 10 entries of 16 bytes plus ASan's
       32-byte redzone) lies in the RELRO page, which the heap interface keeps unwritten (AMalloc_iface.AI_relro), so
       its bytes are the ROM's ([cfg_func_cellA], by vm_compute, the twin of U's Defl6u_4.cfg6u_func_cell); its
       shadow over the 160 bytes of the entries is zero ([dcfg_okA]).
   (2) The gzip header record (s->gzhead, riscv64 LP64: 80 bytes) and the three buffers its pointers name (extra
       [0, extra_len & 0xffff), name and comment up to and with their NUL), which G2 / G3 read through shadow-checked
       loads and copy with __asan_memcpy: each is a slice the ASan runtime accepts ([aslice_okA]: its shadow, the
       memcpy window, the footprint and the footprint of its shadow window) -- exactly what A_ksiteA.blk_factsK gives
       for any slice of a live heap block. On U, W1's gzx_cells / gzx_apart carry the cells and the apartness; these
       are the ASan additions ([gzx_shA]).
   Definitions and the ROM lemma only.
   r2 (          , unit-d       ): gzx_shA gains ONE conjunct, LAST: a non-NULL extra pointer is in the footprint
   even when the field is empty (`rng RNG E 0`), which __asan_memcpy's contract asks for its size-0 copy. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the table, and the function each level's entry names (zlib 1.3.1, not FASTEST: 0 stored, 1-3 fast, 4-9 slow) *)
Definition CFG_TBL_A : Z := AddrAU.d_configuration_table.
Definition cfg_funcA (l : Z) : Z :=
  if l =? 0 then AddrAU.f_deflate_stored else if l <=? 3 then AddrAU.f_deflate_fast else AddrAU.f_deflate_slow.

(** the RELRO page unwritten (AI_relro's form) *)
Definition relro_noneA (m : word -> option byte) : Prop :=
  forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI ->
    m (Mem.wa i) = None.

Section P. Context {rc : runConstT}.
  (** (1): the table's bytes are the ROM's, and its entries' shadow is zero *)
  Definition dcfg_okA (m : word -> option byte) : Prop := relro_noneA m /\ shz0 psegs m CFG_TBL_A 160.

  (** an 8-byte read inside the RELRO page reads the ROM *)
  Lemma relro_rdnA : forall m a, relro_noneA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= a ->
    a + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI ->
    rdn s6a_segs m (zw a) 8 = rdn s6a_segs (fun _ => None) (zw a) 8.
  Proof.
    intros m a HR A1 A2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in *.
    apply PropExec.rdn_ext; [rewrite u_zw_small by lia; lia|].
    intros x Hx. rewrite u_zw_small in Hx by lia.
    rewrite <- (Z_to_bv_bv_unsigned x). apply (HR (bv_unsigned x)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI. lia.
  Qed.

  (** zlib 1.4 (                 ): r1's got_tabs_cellA and its two .got constants are REMOVED. The 1.4 link
      has no .got cells for _length_code / _dist_code: the 1.4 code takes both addresses pc-relative
      (auipc + addi, 9 sites), so the tally sites read no cell. *)

  Lemma cfg_func_cellA : forall m l, 0 <= l <= 9 -> relro_noneA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m (CFG_TBL_A + 16 * l + 8) 8 (cfg_funcA l).
  Proof.
    intros m l Hl HR.
    pose proof (relro_rdnA m) as E.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell. unfold CFG_TBL_A.
    rewrite E by (exact HR || (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI; lia)).
    assert (Hl' : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
    destruct Hl' as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
      (etransitivity; [vm_compute; reflexivity|]); f_equal;
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.STower.bytes_eq_of_unsigned'; vm_compute; reflexivity.
  Qed.

  (** (2): a slice the ASan runtime accepts (A_ksiteA.blk_factsK's conclusion) *)
  Definition aslice_okA (m : word -> option byte) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (P n : Z) : Prop :=
    shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.

  (** a string field's bytes before its first NUL (U's D6U/Defl6x_1.nul_len, restated) *)
  Fixpoint nul_lenA (l : list Z) : nat :=
    match l with [] => O | b :: l' => if b =? 0 then O else Datatypes.S (nul_lenA l') end.

  (** the record at [G] and its buffers [E] / [N] / [C] (as U's gzx_cells names them) *)
  Definition gzx_shA (m : word -> option byte) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (G E N C : Z) (h : gz_header) : Prop :=
    aslice_okA m RNG G 80
    /\ (E <> 0 -> 0 < Z.land (gzh_extra_len h) 65535 -> aslice_okA m RNG E (Z.land (gzh_extra_len h) 65535))
    /\ (forall l, gzh_name h = Some l -> aslice_okA m RNG N (Z.of_nat (nul_lenA l) + 1))
    /\ (forall l, gzh_comment h = Some l -> aslice_okA m RNG C (Z.of_nat (nul_lenA l) + 1))
    (* r2: the extra pointer in the footprint even for an empty field (__asan_memcpy of size 0) *)
    /\ (E <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG E 0).
End P.
