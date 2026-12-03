(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessProP — LLVMFuzzerTestOneInput's prologue on gzio_fuzzer's PATCHED ASan build: the machine
    stretches

    The patched harness (patches/gzio_fuzzer 01-03; the ASan build, entry 0x862f0): a 256-byte frame with
    s0 as frame pointer and sp aligned to 32, a fake-stack frame of class 1 ([__asan_stack_malloc_1], the UAR flag
    being 1, so the real-stack fallback at 0x86370 is never taken), the frame's descriptor and shadow (F1 F1 F1 F1
    00 04 F2 F2 F8 F3 F3 F3: the template's 12 bytes at f + 32, the use-after-scope cell at f + 64), the template
    copied by __asan_memcpy, the sealed mkstemp and its close, the mode cell (a VLA poisoned by
    __asan_alloca_poison, zero-filled by __asan_memset (patch 03), the input's prefix copied by __asan_memcpy, the
    NUL), and gzopen.  The walks follow GzB/PGzgetcB (gzgetc's prologue and fake frame); sp is 16-aligned,
    so its 32-alignment is one of two cases. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The compress_fuzzer proof's store and shadow-load hooks (A/Zg_fastA_lit), as GzB/PGzgetcB has them. *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The stepper leaves closed arithmetic on literals unevaluated (the VLA size's computation from the literal
    mode size); [zfold] evaluates every closed [Z.b2z] / [Z.land] / [mod] / [Z.opp] / [+] subterm of the goal. *)
Ltac zground t :=
  lazymatch t with
  | Z0 => idtac
  | Zpos ?p => is_ground p
  | Zneg ?p => is_ground p
  | Z.add ?a ?b => zground a; zground b
  | Z.sub ?a ?b => zground a; zground b
  | Z.mul ?a ?b => zground a; zground b
  | Z.opp ?a => zground a
  | Z.modulo ?a ?b => zground a; zground b
  | Z.land ?a ?b => zground a; zground b
  | Z.lor ?a ?b => zground a; zground b
  | Z.b2z (Z.ltb ?a ?b) => zground a; zground b
  | Z.b2z (Z.eqb ?a ?b) => zground a; zground b
  end.
Ltac zfold1 t := zground t; let v := eval vm_compute in t in change t with v.
Ltac zfold :=
  repeat match goal with
  | |- context [Z.b2z ?c] => zfold1 (Z.b2z c)
  | |- context [Z.land ?a ?b] => zfold1 (Z.land a b)
  | |- context [Z.modulo ?a ?b] => zfold1 (Z.modulo a b)
  | |- context [Z.opp ?a] => lazymatch a with Zpos _ => zfold1 (Z.opp a) | _ => fail end
  | |- context [Z.add ?a ?b] => zfold1 (Z.add a b)
  end.
Ltac zs1 := zstep; zfold.

(** A branch on a register holding [wz p] (A/R_allocate3's [ifF_p]). *)
Ltac ifF_p p := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; unfold_cond; fold_lit_ux; rewrite (unsigned_lit p) by lia; solve_cond_rec] end.

(** The harness's entry, and its return points from the calls of the prologue (the patched build's). *)
Definition HW_ENTRY : Z := 0x865d0.
Definition HW_RA_SM : Z := 0x8664c.     (* after __asan_stack_malloc_1 *)
Definition HW_RA_TPL : Z := 0x8672c.    (* after __asan_memcpy of the template *)
Definition HW_RA_MK : Z := 0x86738.     (* after __wrap_mkstemp *)
Definition HW_RA_CL : Z := 0x86744.     (* after close *)
Definition HW_RA_AP : Z := 0x867fc.     (* after __asan_alloca_poison *)
Definition HW_RA_MS : Z := 0x86810.     (* after __asan_memset of the mode cell (patch 03) *)
Definition HW_RA_CP : Z := 0x8682c.     (* after __asan_memcpy of the input's prefix into the mode cell *)
Definition HW_RA_GO : Z := 0x86864.     (* after gzopen *)

(** The callees the prologue reaches that A/RT_iface does not name (the patched build moves those after the harness
    by +344). *)
Definition HW_MKSTEMP : Z := 0xb1774.          (* __wrap_mkstemp *)
Definition HW_CLOSE : Z := 0xc7168.            (* musl's close *)
Definition HW_GZOPEN : Z := 0x87934.           (* gzopen *)
Definition HW_ALLOCA_POISON : Z := 0x424dc.    (* __asan_alloca_poison *)

(** The template "gzio.XXXXXX" with its NUL in .rodata, and the frame description string the descriptor points at. *)
Definition HW_TPL : Z := 0x21000.
Definition HW_STR : Z := 0x17632.

(** The fake frame's descriptor (the magic, the description string, the function's pc) and its shadow.  On the
    both image the frame has THREE variables (description string "3 32 12 8 fname:31 64 20 10 whences:86 128 4 10
    errnum:194" at HW_STR; 160 bytes, fake-stack class 2), so its shadow has 20 bytes: the left redzone (F1 x 4),
    the template's 12 bytes at f + 32 (00 04), a redzone (F2 x 2), whences' 20 bytes at f + 64 out of scope
    (F8 x 3), a redzone (F2 x 5), the use-after-scope cell errnum at f + 128 (F8), the right redzone (F3 x 3). *)
Definition hw_hd : list cell := [C8 (wz 0x41b58ab3); C8 (wz HW_STR); C8 (wz HW_ENTRY)].
Definition hw_sh : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-8));
   C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** The saved registers, as the prologue stores them from [sp0 - 104] up. *)
Definition hw_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The prologue for a 32-aligned sp: the frame and its probe store, the saved registers, the GOT reads, the UAR
    flag (1), the slot at sp1 + 128 cleared, the shadow base (read into a5 on the both image) kept at sp1 + 80, up
    to the jal to __asan_stack_malloc_2 (a0 = 160).  The input's address goes to s4 and its size to s5. *)
Lemma hwp_pro0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 256 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (j1 j3 j2 : list byte),
      ms = entry_st (wz HW_RA_SM) (wz (usp + -256)) gp tp t0 t1 t2 (wz usp) (wz (usp + -256))
             (wz 160) (wz 1) a2 a3 a4 (wz SHB) a6 a7 s2 s3 a0 a1 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 256, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -256)
      /\ rw_cells bsegs m1 (usp + -256) ([C8 (wz 0); CB 72 j1; C8 (wz SHB); CB 40 j3; C8 (wz 0); CB 16 j2]
                                         ++ hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc HW_ENTRY m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, HW_ENTRY, HW_RA_SM, hw_saved, g_GOT_shadow_offset_cell,
    g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 256%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 256 _ [] [8; 72; 8; 40; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat)
    in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 16 lstep.
  lstep. rewrite (land_m32 (usp + -256)) by lia.
  replace (32 * ((usp + -256) / 32)) with (usp + -256) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.
  lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2.
  lstep. lstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The same for an sp 16 above a 32-aligned address: the aligned sp1 is 16 below the frame's bottom. *)
Lemma hwp_pro16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 272 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (jg j1 j3 j2 : list byte),
      ms = entry_st (wz HW_RA_SM) (wz (usp + -272)) gp tp t0 t1 t2 (wz usp) (wz (usp + -272))
             (wz 160) (wz 1) a2 a3 a4 (wz SHB) a6 a7 s2 s3 a0 a1 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 2) m1
      /\ munch [(usp - 272, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -272)
      /\ rw_cells bsegs m1 (usp + -272) ([CB 16 jg; C8 (wz 0); CB 56 j1; C8 (wz SHB); CB 40 j3; C8 (wz 0); CB 32 j2]
                                         ++ hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc HW_ENTRY m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, HW_ENTRY, HW_RA_SM, hw_saved, g_GOT_shadow_offset_cell,
    g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 272%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 272 _ []
           [16; 8; 56; 8; 40; 8; 32; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat)
    in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 16 lstep.
  lstep. rewrite (land_m32 (usp + -256)) by lia.
  replace (32 * ((usp + -256) / 32)) with (usp + -272) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.
  lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2.
  lstep. lstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** After __asan_stack_malloc_2 returns the fake frame [f] (never 0, so the real-stack fallback is not taken): the
    shadow base reloaded into a5 from sp1 + 80, f in s3 and s6, its slot at sp1 + 120, the template's address
    f + 32 in s7, the descriptor, the 20 shadow bytes (the use-after-scope byte -8 from s8, which keeps it for
    the epilogue), up to the jal to __asan_memcpy(f + 32, "gzio.XXXXXX", 12). *)
Lemma hwp_fr : forall (sp1 usp f : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jx jh js : list byte),
  0 < f -> f mod 64 = 0 -> f + 256 < 2 ^ 47 -> sp1 mod 32 = 0 -> 0 < sp1 -> sp1 + 128 <= usp -> usp < 2 ^ 47 ->
  f + 256 <= sp1 -> 0x7fff7f800000 <= sp1 -> (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m (sp1 + 80) [C8 (wz 2147450880)] ->
  rw_cells bsegs m (sp1 + 120) [CB 8 jx] -> rw_cells bsegs m f [CB 24 jh] ->
  rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 20 js] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz HW_TPL) (wz 12)
             (wz (-14)) (wz (-15)) (wz 2147450880) a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) (wz (f + 32))
             (wz (-8)) s9 s10 s11 t3 t4 t5 t6 F fc e_asan_memcpy m'
      /\ munch [(sp1 + 120, sp1 + 128); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 20)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 80) [C8 (wz 2147450880)]
      /\ rw_cells bsegs m' (sp1 + 120) [C8 (wz f)] /\ rw_cells bsegs m' f hw_hd
      /\ rw_cells bsegs m' (f ≫ 3 + 2147450880) hw_sh)
    (MS (mkR (wz HW_RA_SM) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz f) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_SM) fc None m (seg_rom bsegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hs32 Hs0 Hsu Hu47 Hfs Hsl Hfr H80 HX HD HS MI.
  unfold entry_st, e_asan_memcpy, HW_RA_SM, HW_RA_TPL, HW_TPL, hw_hd, hw_sh, HW_STR, HW_ENTRY.
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HD; [| reflexivity]. cbn [mk_CB_cells app] in HD.
  apply (rw_cells_split_CB bsegs _ _ [] 20 _ []
           [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(sp1 + 120, sp1 + 128); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 20)] m)
    as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  lstep. zstep. zstep. zstep. zstep. br K0.
  do 43 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450900) with (f ≫ 3 + 2147450880 + 20) by lia; exact MU|]. split; [exact WM|].
  split; [exact MI|]. split; [exact H80|]. split; [exact HX|]. split; [exact HD| exact HS].
Qed.

(** After the template's copy: the name's address f + 32 kept at sp1 + 64 (the both image reads it back there
    before gzopen), then __wrap_mkstemp(f + 32). *)
Lemma hwp_tplret : forall (sp1 usp f : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (j64 : list byte),
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells bsegs m (sp1 + 64) [CB 8 j64] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) a1 a2 a3 a4 a5 a6 a7
             (wz f) s3 s4 s5 (wz f) (wz (f + 32)) s8 s9 s10 s11 t3 t4 t5 t6 F fc HW_MKSTEMP m'
      /\ munch [(sp1 + 64, sp1 + 72)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 64) [C8 (wz (f + 32))])
    (MS (mkR (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 (wz f)
             (wz (f + 32)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_TPL) fc None m (seg_rom bsegs)).
Proof.
  intros until j64. intros Hs32 Hsl Hsu Hu47 H64 MI. unfold entry_st, HW_RA_MK, HW_RA_TPL, HW_MKSTEMP.
  pose proof (munch_refl [(sp1 + 64, sp1 + 72)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  lstep. zstep. zstep. apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact H64].
Qed.

(** After mkstemp, with its fd [fd >= 0] in a0: [bltz a0] is not taken, the fake frame's address is kept at
    sp1 + 48, then close(fd). *)
Lemma hwp_mkret : forall (sp1 usp f fd : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem) (j48 : list byte),
  0 <= fd < 2 ^ 63 ->
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells bsegs m (sp1 + 48) [CB 8 j48] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz fd) a1 a2 a3 a4 a5 a6 a7
             (wz f) s3 s4 s5 (wz f) (wz (f + 32)) s8 s9 s10 s11 t3 t4 t5 t6 F fc HW_CLOSE m'
      /\ munch [(sp1 + 48, sp1 + 56)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 48) [C8 (wz f)])
    (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz fd) a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5
             (wz f) (wz (f + 32)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_MK) fc None m (seg_rom bsegs)).
Proof.
  intros until j48. intros FD Hs32 Hsl Hsu Hu47 H48 MI. unfold entry_st, HW_RA_MK, HW_RA_CL, HW_CLOSE.
  pose proof (munch_refl [(sp1 + 48, sp1 + 56)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; try (exfalso; lia).
  lstep. zstep. apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact H48].
Qed.

(** The early return: mkstemp refused (-1 in a0), so [bltz a0] is taken to 0x86784, whose
    [li s10, 0; j 0x87670] enters the epilogue's frame-release tail (HarnessEpiP) with 0 in s10 (the result
    register of the both image), before the mode cell's VLA (the slot at sp1 + 128 still 0) and with no handle. *)
Definition HW_EPI_T : Z := 0x87670.
Lemma hwp_mkfail : forall (sp1 usp f : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt bsegs (eq (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                       (wz f) s3 s4 s5 (wz f) (wz (f + 32)) s8 s9 (wz 0) s11 t3 t4 t5 t6) F (wz HW_EPI_T) fc None m
                    (seg_rom bsegs)))
    (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5
             (wz f) (wz (f + 32)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_MK) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold HW_RA_MK, HW_EPI_T.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; try (exfalso; lia).
  zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After close, for an empty input (size 0 in s5): the mode cell's size 8 (s7), the input pointer copied to s9,
    the old sp kept at sp1 + 32, whences' address f + 64 at sp1 + 56, the use-after-scope cell's address f + 128
    at sp1 + 24, the VLA's 96 bytes (its stack probe at sp1 - 4096), f kept at sp1 + 40, up to the jal to
    __asan_alloca_poison(sp1 - 64, 8).  (On the both image f + 32 and f are already at sp1 + 64 and sp1 + 48.) *)
Lemma hwp_mode0 : forall (sp1 usp f lo : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (j24 j32 j40 j56 : list byte),
  0 < f -> f + 256 <= sp1 -> sp1 mod 32 = 0 -> sp1 + 128 <= usp -> usp < 2 ^ 47 -> 0x7fff7f800000 <= lo ->
  lo + 4096 <= sp1 -> stk bsegs m lo sp1 ->
  rw_cells bsegs m (sp1 + 24) [CB 8 j24] -> rw_cells bsegs m (sp1 + 32) [CB 8 j32] ->
  rw_cells bsegs m (sp1 + 40) [CB 8 j40] -> rw_cells bsegs m (sp1 + 56) [CB 8 j56] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz 8)
             a2 a3 a4 a5 a6 a7 (wz (sp1 + -96)) s3 s4 (wz 0) (wz (sp1 + -64)) (wz 8) s8 s4 s10 s11
             t3 t4 t5 t6 F fc HW_ALLOCA_POISON m'
      /\ munch [(sp1 + -4096, sp1); (sp1 + 24, sp1 + 48); (sp1 + 56, sp1 + 64)] m m' /\ wmono bsegs m m'
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 + -4096)
      /\ rw_cells bsegs m' (sp1 + -4096) [C8 (wz 0); CB 4088 jp]
      /\ rw_cells bsegs m' (sp1 + 24) [C8 (wz (f + 128))] /\ rw_cells bsegs m' (sp1 + 32) [C8 (wz sp1)]
      /\ rw_cells bsegs m' (sp1 + 40) [C8 (wz f)] /\ rw_cells bsegs m' (sp1 + 56) [C8 (wz (f + 64))])
    (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f)
             s3 s4 (wz 0) (wz f) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_CL) fc None m
        (seg_rom bsegs)).
Proof.
  intros until j56. intros Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST H24 H32 H40 H56 MI.
  unfold entry_st, HW_RA_CL, HW_RA_AP, HW_ALLOCA_POISON.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 + -4096, sp1); (sp1 + 24, sp1 + 48); (sp1 + 56, sp1 + 64)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zstep. if_true.
  zstep. zstep. lstep. zstep. lstep. zstep. lstep.
  do 11 zs1.
  rewrite (land_m32 (sp1 + -96)) by lia.
  replace (32 * ((sp1 + -96) / 32)) with (sp1 + -96) by (Z.div_mod_to_equations; lia).
  zstep. zs1. lstep. zstep. ifF_s.
  lstep. do 5 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  split; [exact FR|]. split; [exact H24|]. split; [exact H32|]. split; [exact H40| exact H56].
Qed.

(** The mode cell's size [(b & 13) + 2] takes eight values. *)
Lemma msz_cases : forall c0, 0 <= c0 < 256 -> In (Z.land c0 13 + 2) [2; 3; 6; 7; 10; 11; 14; 15].
Proof.
  intros c0 Hc.
  assert (Hall : forallb (fun k => existsb (Z.eqb (Z.land k 13 + 2)) [2; 3; 6; 7; 10; 11; 14; 15])
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In c0 (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat c0). split; [lia|]. apply in_seq. lia. }
  specialize (Hall c0 Hk). apply existsb_exists in Hall as (v & Hv & E). apply Z.eqb_eq in E. rewrite E. exact Hv.
Qed.

Local Set Default Goal Selector "all".

(** After close, for an input of [n >= 1] bytes at [Data] (s4; its size in s5): the both image first advances the
    input pointer into s9 under a UBSan pointer-overflow check ([1 <u Data + 1], else the trap at 0x877b8), then
    the first byte's shadow check with the shadow base read from sp1 + 80 (its granule's shadow byte [bsh] is 0, or
    a partial count above Data's offset in the granule, which the slow path at 0x877cc accepts), the mode size
    [msz = (c0 & 13) + 2] from the first byte [c0] (s7), the size left (s5), and the VLA as for an empty input. *)
Lemma hwp_mode1 : forall (sp1 usp f lo Data n c0 msz : Z) (bsh : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem)
    (j24 j32 j40 j56 : list byte),
  0 < f -> f + 256 <= sp1 -> sp1 mod 32 = 0 -> sp1 + 128 <= usp -> usp < 2 ^ 47 -> 0x7fff7f800000 <= lo ->
  lo + 4096 <= sp1 -> stk bsegs m lo sp1 -> 1 <= n < 2 ^ 31 -> 0 < Data -> Data + n <= lo ->
  0 <= c0 < 256 -> bytes_at bsegs m Data [Z_to_bv 8 c0] -> Z.land c0 13 + 2 = msz ->
  bytes_at bsegs m (shad Data) [bsh] -> sh_ok bsh Data ->
  rw_cells bsegs m (sp1 + 80) [C8 (wz 2147450880)] ->
  rw_cells bsegs m (sp1 + 24) [CB 8 j24] -> rw_cells bsegs m (sp1 + 32) [CB 8 j32] ->
  rw_cells bsegs m (sp1 + 40) [CB 8 j40] -> rw_cells bsegs m (sp1 + 56) [CB 8 j56] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz msz)
             a2 a3 a4 a5 a6 a7 (wz (sp1 + -96)) s3 (wz Data) (wz (n - 1)) (wz (sp1 + -64)) (wz msz) s8
             (wz (Data + 1)) s10 s11 t3 t4 t5 t6 F fc HW_ALLOCA_POISON m'
      /\ munch [(sp1 + -4096, sp1); (sp1 + 24, sp1 + 48); (sp1 + 56, sp1 + 64)] m m' /\ wmono bsegs m m'
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 + -4096)
      /\ rw_cells bsegs m' (sp1 + -4096) [C8 (wz 0); CB 4088 jp]
      /\ rw_cells bsegs m' (sp1 + 24) [C8 (wz (f + 128))] /\ rw_cells bsegs m' (sp1 + 32) [C8 (wz sp1)]
      /\ rw_cells bsegs m' (sp1 + 40) [C8 (wz f)] /\ rw_cells bsegs m' (sp1 + 56) [C8 (wz (f + 64))])
    (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f)
             s3 (wz Data) (wz n) (wz f) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz HW_RA_CL) fc None m
        (seg_rom bsegs)).
Proof.
  intros until j56. intros Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST Hn HD0 HDL Hc0 BY Hm SHB0 SHOK H80 H24 H32 H40 H56 MI.
  pose proof (msz_cases c0 Hc0) as HM. rewrite Hm in HM.
  unfold entry_st, HW_RA_CL, HW_RA_AP, HW_ALLOCA_POISON.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 + -4096, sp1); (sp1 + 24, sp1 + 48); (sp1 + 56, sp1 + 64)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (E3 : Data ≫ 3 = Data / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  (* the stepper reads cells: the input's first byte and its shadow byte as read-only cells *)
  assert (SR : ro_cells bsegs m (Data / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells bsegs m Data [C1 (Z_to_bv 8 c0)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EC : bv_unsigned (Z_to_bv 8 c0) = c0) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land Data 7 = Data mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound Data 8 ltac:(lia)) as RB8.
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  destruct HM as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
  zstep. ifF_p n.
  (* the both image: the advanced pointer and its UBSan check, the shadow base from sp1 + 80 *)
  zstep. zstep. lstep. zstep. ifT_s.
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  (* a zero shadow byte branches to 0x86770; a nonzero one falls to the jump to the slow path at 0x877cc *)
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_true | ifF; zstep; zstep; rewrite EL; zstep; ifF_s; zstep].
  zstep. zstep. zstep. zstep. rewrite !EC, Hm. zstep.
  lstep. zstep. lstep. zstep. lstep.
  do 11 zs1.
  rewrite (land_m32 (sp1 + -96)) by lia.
  replace (32 * ((sp1 + -96) / 32)) with (sp1 + -96) by (Z.div_mod_to_equations; lia).
  zstep. zs1. lstep. zstep. ifF_s.
  lstep. do 5 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  split; [exact FR|]. split; [exact H24|]. split; [exact H32|]. split; [exact H40| exact H56].
Qed.

(** After __asan_alloca_poison: the VLA's base kept at sp1 + 128, and __asan_memset(sp1 - 64, 0, msz) zero-fills the
    mode cell (patch 03). *)
Lemma hwp_apret : forall (sp1 usp msz r5 : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  2 <= msz <= 15 -> 0 <= r5 < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells bsegs m (sp1 + 128) [C8 (wz 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz HW_RA_MS) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz 0) (wz msz)
             a3 a4 a5 a6 a7 (wz (sp1 + -96)) s3 s4 (wz r5) (wz (sp1 + -64)) (wz msz) s8 s9 s10 s11
             t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 128) [C8 (wz (sp1 + -96))])
    (MS (mkR (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (sp1 + -96)) s3 s4 (wz r5) (wz (sp1 + -64)) (wz msz) s8 s9 s10 s11
             t3 t4 t5 t6) F (wz HW_RA_AP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hm Hr Hs32 Hsl Hsu Hu47 H128 MI.
  unfold entry_st, e_asan_memset, HW_RA_AP, HW_RA_MS.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact H128].
Qed.

(** After the mode cell's zero-fill: __asan_memcpy(sp1 - 64, s9, k) of the input's next [k = min(r5, msz - 1)]
    bytes into the mode cell ([r5] being what is left of the input; s9 the advanced input pointer). *)
Lemma hwp_msret : forall (sp1 usp msz r5 : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  2 <= msz <= 15 -> 0 <= r5 < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> usp < 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz HW_RA_CP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) s9
                   (wz (if r5 <? msz then r5 else msz - 1)) a3 a4 a5 a6 a7 (wz (msz - 1)) s3
                   s4 (wz r5) (wz (sp1 + -64)) (wz msz) s8 s9 s10 s11 t3 t4 t5 t6 F fc
                   e_asan_memcpy m))
    (MS (mkR (wz HW_RA_MS) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (wz r5) (wz (sp1 + -64)) (wz msz) s8 s9
             s10 s11 t3 t4 t5 t6) F (wz HW_RA_MS) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hm Hr Hs32 Hsl Hu47.
  unfold entry_st, e_asan_memcpy, HW_RA_MS, HW_RA_CP.
  destruct (Z.ltb_spec r5 msz) as [LT|GE];
    [ zstep; zstep; zstep; ifT_s
    | zstep; zstep; zstep; ifF_s; zstep ];
  zstep; zstep; zstep;
  apply evt_done; reflexivity.
Qed.

(** [not] on a 64-bit value, as the stepper leaves it (the both image's UBSan pointer-overflow checks compare
    [~p] with an offset). *)
Lemma lxor_ones64 : forall x, 0 <= x < 2 ^ 64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  assert (D0 : Z.ldiff x (Z.ones 64) = 0).
  { rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite (Z.div_small x) by lia.
    apply Z.shiftl_0_l. }
  pose proof (Z.sub_nocarry_ldiff (Z.ones 64) x D0) as E0.
  assert (L0 : Z.land x (Z.ldiff (Z.ones 64) x) = 0).
  { rewrite Z.ldiff_land, (Z.land_comm (Z.ones 64)), Z.land_assoc, Z.land_lnot_diag. apply Z.land_0_l. }
  pose proof (Z.add_nocarry_lxor x (Z.ldiff (Z.ones 64) x) L0) as E1.
  rewrite <- E0 in E1.
  replace (x + (Z.ones 64 - x)) with (Z.ones 64) in E1 by lia.
  rewrite E1 at 1.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.

(** After the prefix's copy: the both image's UBSan pointer-overflow check of [sp1 - 64 + (msz - 1)] ([~(sp1 - 64)
    >=u msz - 1], else the trap at 0x877b8), the shadow base read from sp1 + 80, the shadow check of the mode
    cell's last byte [p = sp1 - 64 + msz - 1] (its granule's shadow byte [kb] is 0, or a partial count above p's
    offset in the granule, which the slow path at 0x877bc accepts), the NUL at p, the name f + 32 read back from
    sp1 + 64, and gzopen(f + 32, sp1 - 64). *)
Lemma hwp_cpret : forall (sp1 usp f msz r5 p : Z) (kb bn : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  2 <= msz <= 15 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  sp1 + -64 + (msz - 1) = p ->
  bytes_at bsegs m (shad p) [kb] -> sh_ok kb p ->
  rw_cells bsegs m (sp1 + 80) [C8 (wz 2147450880)] -> rw_cells bsegs m (sp1 + 64) [C8 (wz (f + 32))] ->
  rw_cells bsegs m p [C1 bn] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a2' : word),
      ms = entry_st (wz HW_RA_GO) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz (sp1 + -64))
             a2' a3 a4 a5 a6 a7 (wz (msz - 1)) s3 s4 (wz r5) (wz (sp1 + -64)) (wz msz) s8 s9 s10 s11
             t3 t4 t5 t6 F fc HW_GZOPEN m'
      /\ munch [(p, p + 1)] m m' /\ wmono bsegs m m'
      /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' p [C1 (Z_to_bv 8 0)])
    (MS (mkR (wz HW_RA_CP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (msz - 1)) s3 s4 (wz r5) (wz (sp1 + -64)) (wz msz) s8 s9
             s10 s11 t3 t4 t5 t6) F (wz HW_RA_CP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hm Hs32 Hsl Hsu Hu47 Hp SHB0 SHOK H80 H64 HN MI.
  unfold entry_st, HW_RA_CP, HW_RA_GO, HW_GZOPEN.
  assert (E3 : p ≫ 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (P8 : 8 * (p / 8) <= p < 8 * (p / 8) + 8) by (Z.div_mod_to_equations; lia).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m (p / 8 + 2147450880) [C1 kb]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  clear SHB0.
  assert (BB : bv_unsigned kb < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land p 7 = p mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)) as RB8.
  pose proof (munch_refl [(p, p + 1)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  (* the both image: the pointer-overflow check, with the shadow base read from sp1 + 80 *)
  assert (EX : Z.lxor (sp1 + -64) 18446744073709551615 = 18446744073709551615 - (sp1 + -64))
    by (apply lxor_ones64; lia).
  zstep. lstep. zstep. rewrite EX. ifT_s.
  zstep. rewrite Hp. zstep. rewrite E3. zstep. zstep. rewrite (sxb_small kb) by lia. clear SR. zstep.
  (* a zero shadow byte branches to 0x86854; a nonzero one falls to the jump to the slow path at 0x877bc *)
  destruct SHOK as [H0 | (H1 & H2)]; [rewrite H0; if_true | ifF; zstep; zstep; rewrite EL; zstep; ifF_s; zstep].
  ls. lstep. zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact HN].
Qed.
