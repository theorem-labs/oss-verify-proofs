(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessProP — LLVMFuzzerTestOneInput's prologue on gzio_fuzzer's PATCHED ASan build: the machine
    stretches

    The patched harness (patches/gzio_fuzzer 01-03; the ASan build, entry 0x862f0): a 256-byte frame with
    s0 as frame pointer and sp aligned to 32, a fake-stack frame of class 1 ([__asan_stack_malloc_1], the UAR flag
    being 1, so the real-stack fallback at 0x86370 is never taken), the frame's descriptor and shadow (F1 F1 F1 F1
    00 04 F2 F2 F8 F3 F3 F3: the template's 12 bytes at f + 32, the use-after-scope cell at f + 64), the template
    copied by __asan_memcpy, the sealed mkstemp and its close, the mode cell (a VLA poisoned by
    __asan_alloca_poison, zero-filled by __asan_memset (patch 03), the input's prefix copied by __asan_memcpy, the
    NUL), and gzopen.  The walks follow GzA/PGzgetcA (gzgetc's prologue and fake frame); sp is 16-aligned,
    so its 32-alignment is one of two cases. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift Zh_kit ZA_kit R_cache_defs
  R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The compress_fuzzer proof's store and shadow-load hooks (A/Zg_fastA_lit), as GzA/PGzgetcA has them. *)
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
Definition HW_ENTRY : Z := 0x863cc.
Definition HW_RA_SM : Z := 0x86444.     (* after __asan_stack_malloc_1 *)
Definition HW_RA_TPL : Z := 0x86500.    (* after __asan_memcpy of the template *)
Definition HW_RA_MK : Z := 0x86508.     (* after __wrap_mkstemp *)
Definition HW_RA_CL : Z := 0x86510.     (* after close *)
Definition HW_RA_AP : Z := 0x865b4.     (* after __asan_alloca_poison *)
Definition HW_RA_MS : Z := 0x865c8.     (* after __asan_memset of the mode cell (patch 03) *)
Definition HW_RA_CP : Z := 0x865e4.     (* after __asan_memcpy of the input's prefix into the mode cell *)
Definition HW_RA_GO : Z := 0x86610.     (* after gzopen *)

(** The callees the prologue reaches that A/RT_iface does not name (the patched build moves those after the harness
    by +344). *)
Definition HW_MKSTEMP : Z := 0xaee6c.          (* __wrap_mkstemp *)
Definition HW_CLOSE : Z := 0xc4860.            (* musl's close *)
Definition HW_GZOPEN : Z := 0x875b4.           (* gzopen *)
Definition HW_ALLOCA_POISON : Z := 0x422d8.    (* __asan_alloca_poison *)

(** The template "gzio.XXXXXX" with its NUL in .rodata, and the frame description string the descriptor points at. *)
Definition HW_TPL : Z := 0x21000.
Definition HW_STR : Z := 0x1f176.   (* g14a: the description string moved (P: 0x206e7); auipc a1 + add a1,a1,-778 *)

(** The fake frame's descriptor (the magic, the description string, the function's pc) and its shadow: the
    template's 12 bytes at f + 32 (00 04), the use-after-scope cell at f + 64 (F8), the redzones (F1, F2, F3). *)
Definition hw_hd : list cell := [C8 (wz 0x41b58ab3); C8 (wz HW_STR); C8 (wz HW_ENTRY)].
Definition hw_sh : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13));
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** The saved registers, as the prologue stores them from [sp0 - 104] up. *)
Definition hw_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The prologue for a 32-aligned sp: the frame and its probe store, the saved registers, the GOT reads, the UAR
    flag (1), the slot at sp1 + 128 cleared, up to the jal to __asan_stack_malloc_1 (a0 = 96). *)
Lemma hwp_pro0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo usp -> lo <= usp - 256 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (j1 j2 : list byte),
      ms = entry_st (wz HW_RA_SM) (wz (usp + -256)) gp tp t0 t1 t2 (wz usp) (wz (usp + -256))
             (wz 96) (wz 1) a2 a3 a4 a5 a6 a7 s2 s3 a1 s5 s6 s7 a0 s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 1) m1
      /\ munch [(usp - 256, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -256)
      /\ rw_cells asegs m1 (usp + -256) ([C8 (wz 0); CB 120 j1; C8 (wz 0); CB 16 j2]
                                         ++ hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc HW_ENTRY m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, HW_ENTRY, HW_RA_SM, hw_saved, g_GOT_shadow_offset_cell,
    g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 256, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 256%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 256 _ [] [8; 120; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 16 lstep.
  lstep. rewrite (land_m32 (usp + -256)) by lia.
  replace (32 * ((usp + -256) / 32)) with (usp + -256) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.
  lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2.
  lstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The same for an sp 16 above a 32-aligned address: the aligned sp1 is 16 below the frame's bottom. *)
Lemma hwp_pro16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo usp -> lo <= usp - 272 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (jg j1 j2 : list byte),
      ms = entry_st (wz HW_RA_SM) (wz (usp + -272)) gp tp t0 t1 t2 (wz usp) (wz (usp + -272))
             (wz 96) (wz 1) a2 a3 a4 a5 a6 a7 s2 s3 a1 s5 s6 s7 a0 s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 1) m1
      /\ munch [(usp - 272, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -272)
      /\ rw_cells asegs m1 (usp + -272) ([CB 16 jg; C8 (wz 0); CB 104 j1; C8 (wz 0); CB 32 j2]
                                         ++ hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc HW_ENTRY m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, HW_ENTRY, HW_RA_SM, hw_saved, g_GOT_shadow_offset_cell,
    g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 272%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 272 _ [] [16; 8; 104; 8; 32; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat)
    in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 16 lstep.
  lstep. rewrite (land_m32 (usp + -256)) by lia.
  replace (32 * ((usp + -256) / 32)) with (usp + -272) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.
  lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2.
  lstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** After __asan_stack_malloc_1 returns the fake frame [f] (never 0, so the real-stack fallback at 0x86370 is not
    taken): f in s2 and s7 (g14a; s3 on the old build), its slot at sp1 + 120, the template's address f + 32 in s9, the descriptor, the
    shadow (its use-after-scope byte -8 from s5, which keeps it for the epilogue), up to the jal to
    __asan_memcpy(f + 32, "gzio.XXXXXX", 12). *)
Lemma hwp_fr : forall (sp1 usp f : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
    F fc (m : mem) (jx jh js : list byte),
  0 < f -> f mod 64 = 0 -> f + 128 < 2 ^ 47 -> sp1 mod 32 = 0 -> 0 < sp1 -> sp1 + 128 <= usp -> usp < 2 ^ 47 ->
  f + 128 <= sp1 -> 0x7fff7f800000 <= sp1 -> (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells asegs m (sp1 + 120) [CB 8 jx] -> rw_cells asegs m f [CB 24 jh] ->
  rw_cells asegs m (f ≫ 3 + 2147450880) [CB 12 js] -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz HW_TPL) (wz 12)
             (wz (-14)) (wz (-15)) a5 a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) s4 (wz (-8)) s6 (wz f) s8 (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6 F fc e_asan_memcpy m'
      /\ munch [(sp1 + 120, sp1 + 128); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 12)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 120) [C8 (wz f)] /\ rw_cells asegs m' f hw_hd
      /\ rw_cells asegs m' (f ≫ 3 + 2147450880) hw_sh)
    (MS (mkR (wz HW_RA_SM) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz f) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_SM) fc None m (seg_rom asegs)).
Proof.
  intros until js. intros Hf0 Hf64 Hfh Hs32 Hs0 Hsu Hu47 Hfs Hsl Hfr HX HD HS MI.
  unfold entry_st, e_asan_memcpy, HW_RA_SM, HW_RA_TPL, HW_TPL, hw_hd, hw_sh, HW_STR, HW_ENTRY.
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HD; [| reflexivity]. cbn [mk_CB_cells app] in HD.
  apply (rw_cells_split_CB asegs _ _ [] 12 _ [] [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(sp1 + 120, sp1 + 128); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 12)] m)
    as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. br K0.
  do 35 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450892) with (f ≫ 3 + 2147450880 + 12) by lia; exact MU|]. split; [exact WM|].
  split; [exact MI|]. split; [exact HX|]. split; [exact HD| exact HS].
Qed.

(** After the template's copy: __wrap_mkstemp(f + 32). *)
Lemma hwp_tplret : forall (sp1 usp f : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt asegs (eq (entry_st (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) a1 a2 a3 a4 a5 a6 a7
                   (wz f) s3 s4 s5 s6 (wz f) s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc HW_MKSTEMP m))
    (MS (mkR (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6 (wz f) s8
             (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_TPL) fc None m (seg_rom asegs)).
Proof.
  intros. unfold entry_st, HW_RA_MK, HW_RA_TPL, HW_MKSTEMP.
  zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After mkstemp, with its fd [fd >= 0] in a0: harness patch 05's [bgez a0] is taken, then close(fd). *)
Lemma hwp_mkret : forall (sp1 usp f fd : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= fd < 2 ^ 63 ->
  evt asegs (eq (entry_st (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz fd) a1 a2 a3 a4 a5 a6 a7
                   (wz f) s3 s4 s5 s6 (wz f) s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc HW_CLOSE m))
    (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz fd) a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6
             (wz f) s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_MK) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FD. unfold entry_st, HW_RA_MK, HW_RA_CL, HW_CLOSE.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; try (exfalso; lia).
  zstep. apply evt_done. reflexivity.
Qed.

(** Harness patch 05's early return: mkstemp refused (-1 in a0). On the g14a build [bltz a0] is taken to
    [li s9, 0; j HW_EPI_T], which enters the epilogue's frame-release tail (HarnessEpiP: its first `sb s5,4(s3)`) with
    0 in s9, before the mode cell's VLA (the slot at sp1 + 128 still 0) and with no handle. *)
Definition HW_EPI_T : Z := 0x8734c.
Lemma hwp_mkfail : forall (sp1 usp f : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt asegs (eq (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                       (wz f) s3 s4 s5 s6 (wz f) s8 (wz 0) s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_EPI_T) fc None m
                    (seg_rom asegs)))
    (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6
             (wz f) s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_MK) fc None m (seg_rom asegs)).
Proof.
  intros. unfold HW_RA_MK, HW_EPI_T.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; try (exfalso; lia).
  zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After close, for an empty input (size 0): f kept at sp1 + 64 and sp1 + 56 (g14a: the fake frame's shadow stays
    in s3, sp1 + 72 is not written here), the mode cell's size 8, the use-after-scope
    cell's address f + 64 kept at sp1 + 32, the VLA's 96 bytes (its stack probe at sp1 - 4096), up to the jal to
    __asan_alloca_poison(sp1 - 64, 8). *)
Lemma hwp_mode0 : forall (sp1 usp f lo : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s8 s10 t3 t4 t5 t6 : word)
    F fc (m : mem) (j64 j72 j56 j32 : list byte),
  0 < f -> f + 128 <= sp1 -> sp1 mod 32 = 0 -> sp1 + 128 <= usp -> usp < 2 ^ 47 -> 0x7fff7f800000 <= lo ->
  lo + 4096 <= sp1 -> stk asegs m lo sp1 ->
  rw_cells asegs m (sp1 + 64) [CB 8 j64] -> rw_cells asegs m (sp1 + 72) [CB 8 j72] ->
  rw_cells asegs m (sp1 + 56) [CB 8 j56] -> rw_cells asegs m (sp1 + 32) [CB 8 j32] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz 8)
             a2 a3 a4 a5 a6 a7 (wz (sp1 + -96)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz 0) (wz 8) (wz (sp1 + -64))
             s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc HW_ALLOCA_POISON m'
      /\ munch [(sp1 + -4096, sp1); (sp1 + 32, sp1 + 40); (sp1 + 56, sp1 + 80)] m m' /\ wmono asegs m m'
      /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 + -4096)
      /\ rw_cells asegs m' (sp1 + -4096) [C8 (wz 0); CB 4088 jp]
      /\ rw_cells asegs m' (sp1 + 64) [C8 (wz f)] /\ rw_cells asegs m' (sp1 + 72) [CB 8 j72]
      /\ rw_cells asegs m' (sp1 + 56) [C8 (wz f)] /\ rw_cells asegs m' (sp1 + 32) [C8 (wz (f + 64))])
    (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f)
             (wz (f ≫ 3 + 2147450880)) (wz 0) s5 s6 (wz f) s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6) F
        (wz HW_RA_CL) fc None m (seg_rom asegs)).
Proof.
  intros until j32. intros Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST H64 H72 H56 H32 MI.
  unfold entry_st, HW_RA_CL, HW_RA_AP, HW_ALLOCA_POISON.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 + -4096, sp1); (sp1 + 32, sp1 + 40); (sp1 + 56, sp1 + 80)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  lstep. zstep. if_true.
  do 3 zstep. lstep. zstep. lstep.
  do 11 zs1.
  rewrite (land_m32 (sp1 + -96)) by lia.
  replace (32 * ((sp1 + -96) / 32)) with (sp1 + -96) by (Z.div_mod_to_equations; lia).
  zstep. zs1. lstep. zstep. ifF_s.
  do 5 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  split; [exact FR|]. split; [exact H64|]. split; [exact H72|]. split; [exact H56| exact H32].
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

(** After close, for an input of [n >= 1] bytes at [Data]: the first byte's shadow check (its granule's shadow byte
    [bsh] is 0, or a partial count above Data's offset in the granule, which the slow path at 0x87380 accepts), the
    mode size [msz = (c0 & 13) + 2] from the first byte [c0], the input advanced by one byte, and the VLA as for an
    empty input. *)
Lemma hwp_mode1 : forall (sp1 usp f lo Data n c0 msz : Z) (bsh : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s10 t3 t4 t5 t6 : word) F fc (m : mem) (j64 j72 j56 j32 : list byte),
  0 < f -> f + 128 <= sp1 -> sp1 mod 32 = 0 -> sp1 + 128 <= usp -> usp < 2 ^ 47 -> 0x7fff7f800000 <= lo ->
  lo + 4096 <= sp1 -> stk asegs m lo sp1 -> 1 <= n < 2 ^ 31 -> 0 < Data -> Data + n <= lo ->
  0 <= c0 < 256 -> bytes_at asegs m Data [Z_to_bv 8 c0] -> Z.land c0 13 + 2 = msz ->
  bytes_at asegs m (shad Data) [bsh] -> sh_ok bsh Data ->
  rw_cells asegs m (sp1 + 64) [CB 8 j64] -> rw_cells asegs m (sp1 + 72) [CB 8 j72] ->
  rw_cells asegs m (sp1 + 56) [CB 8 j56] -> rw_cells asegs m (sp1 + 32) [CB 8 j32] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz msz)
             a2 a3 a4 a5 a6 a7 (wz (sp1 + -96)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz (n - 1)) (wz msz)
             (wz (sp1 + -64)) (wz (Data + 1)) (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc HW_ALLOCA_POISON m'
      /\ munch [(sp1 + -4096, sp1); (sp1 + 32, sp1 + 40); (sp1 + 56, sp1 + 80)] m m' /\ wmono asegs m m'
      /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 + -4096)
      /\ rw_cells asegs m' (sp1 + -4096) [C8 (wz 0); CB 4088 jp]
      /\ rw_cells asegs m' (sp1 + 64) [C8 (wz f)] /\ rw_cells asegs m' (sp1 + 72) [CB 8 j72]
      /\ rw_cells asegs m' (sp1 + 56) [C8 (wz f)] /\ rw_cells asegs m' (sp1 + 32) [C8 (wz (f + 64))])
    (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz f)
             (wz (f ≫ 3 + 2147450880)) (wz n) s5 s6 (wz f) (wz Data) (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6) F
        (wz HW_RA_CL) fc None m (seg_rom asegs)).
Proof.
  intros until j32. intros Hf0 Hfs Hs32 Hsu Hu47 LOS LO ST Hn HD0 HDL Hc0 BY Hm SHB0 SHOK H64 H72 H56 H32 MI.
  pose proof (msz_cases c0 Hc0) as HM. rewrite Hm in HM.
  unfold entry_st, HW_RA_CL, HW_RA_AP, HW_ALLOCA_POISON.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 + -4096, sp1); (sp1 + 32, sp1 + 40); (sp1 + 56, sp1 + 80)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (E3 : Data ≫ 3 = Data / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  (* the stepper reads cells: the input's first byte and its shadow byte as read-only cells *)
  assert (SR : ro_cells asegs m (Data / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells asegs m Data [C1 (Z_to_bv 8 c0)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EC : bv_unsigned (Z_to_bv 8 c0) = c0) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land Data 7 = Data mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound Data 8 ltac:(lia)) as RB8.
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  destruct HM as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
  lstep. zstep. ifF_p n.
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  (* patched layout: a zero shadow byte branches to 0x86454; a nonzero one falls to the jump to the slow path *)
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_true | ifF; zstep; zstep; rewrite EL; zstep; ifF_s; zstep].
  zstep. zstep. zstep. zstep. zstep. rewrite !EC, Hm. zstep.
  zstep. lstep. zstep. lstep.
  do 11 zs1.
  rewrite (land_m32 (sp1 + -96)) by lia.
  replace (32 * ((sp1 + -96) / 32)) with (sp1 + -96) by (Z.div_mod_to_equations; lia).
  zstep. zs1. lstep. zstep. ifF_s.
  do 5 zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  split; [exact FR|]. split; [exact H64|]. split; [exact H72|]. split; [exact H56| exact H32].
Qed.

(** After __asan_alloca_poison: the VLA's base kept at sp1 + 128, and __asan_memset(sp1 - 64, 0, msz) zero-fills the
    mode cell (patch 03). *)
Lemma hwp_apret : forall (sp1 usp f msz r5 : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 : word)
    F fc (m : mem),
  2 <= msz <= 15 -> 0 <= r5 < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells asegs m (sp1 + 128) [C8 (wz 0)] -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz HW_RA_MS) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) (wz 0) (wz msz)
             a3 a4 a5 a6 a7 (wz (sp1 + -96)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz r5) (wz msz) (wz (sp1 + -64)) s8
             (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz (sp1 + -96))])
    (MS (mkR (wz HW_RA_AP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (sp1 + -96)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz r5) (wz msz) (wz (sp1 + -64)) s8 (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_AP) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hm Hr Hs32 Hsl Hsu Hu47 H128 MI.
  unfold entry_st, e_asan_memset, HW_RA_AP, HW_RA_MS.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact H128].
Qed.

(** After the mode cell's zero-fill: __asan_memcpy(sp1 - 64, s8, k) of the input's next [k = min(r5, msz - 1)]
    bytes into the mode cell ([r5] being what is left of the input). *)
Lemma hwp_msret : forall (sp1 usp f msz r5 : Z) (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s10 t3 t4 t5 t6 : word)
    F fc (m : mem),
  2 <= msz <= 15 -> 0 <= r5 < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> usp < 2 ^ 47 ->
  evt asegs (eq (entry_st (wz HW_RA_CP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 + -64)) s8
                   (wz (if r5 <? msz then r5 else msz - 1)) a3 a4 a5 a6 a7 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880))
                   (wz sp1) (wz r5) (wz msz) (wz (sp1 + -64)) s8 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc
                   e_asan_memcpy m))
    (MS (mkR (wz HW_RA_MS) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             s2 (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz r5) (wz msz) (wz (sp1 + -64)) s8 (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_MS) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hm Hr Hs32 Hsl Hu47.
  unfold entry_st, e_asan_memcpy, HW_RA_MS, HW_RA_CP.
  destruct (Z.ltb_spec r5 msz) as [LT|GE];
    [ zstep; zstep; zstep; ifT_s
    | zstep; zstep; zstep; ifF_s; zstep ];
  zstep; zstep; zstep;
  apply evt_done; reflexivity.
Qed.

(** After the prefix's copy: the shadow check of the mode cell's last byte [p = sp1 - 64 + msz - 1] (its granule's
    shadow byte [kb] is 0, or a partial count above p's offset in the granule, which the slow path at 0x8731c
    accepts), the old sp kept at sp1 + 40, the NUL at p, the name f + 32 kept at sp1 + 48, and
    gzopen(f + 32, sp1 - 64). *)
Lemma hwp_cpret : forall (sp1 usp f msz r5 p : Z) (kb bn : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 : word) F fc (m : mem) (j40 j48 : list byte),
  2 <= msz <= 15 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  sp1 + -64 + (msz - 1) = p ->
  bytes_at asegs m (shad p) [kb] -> sh_ok kb p ->
  rw_cells asegs m (sp1 + 40) [CB 8 j40] -> rw_cells asegs m (sp1 + 48) [CB 8 j48] ->
  rw_cells asegs m p [C1 bn] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (a2' : word),
      ms = entry_st (wz HW_RA_GO) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz (sp1 + -64))
             a2' a3 a4 a5 a6 a7 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz r5) (wz msz) (wz (sp1 + -64)) s8
             (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc HW_GZOPEN m'
      /\ munch [(sp1 + 40, sp1 + 56); (p, p + 1)] m m' /\ wmono asegs m m'
      /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 40) [C8 (wz sp1)] /\ rw_cells asegs m' (sp1 + 48) [C8 (wz (f + 32))]
      /\ rw_cells asegs m' p [C1 (Z_to_bv 8 0)])
    (MS (mkR (wz HW_RA_CP) (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz r5) (wz msz) (wz (sp1 + -64)) s8 (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6) F (wz HW_RA_CP) fc None m (seg_rom asegs)).
Proof.
  intros until j48. intros Hm Hs32 Hsl Hsu Hu47 Hp SHB0 SHOK H40 H48 HN MI.
  unfold entry_st, HW_RA_CP, HW_RA_GO, HW_GZOPEN.
  assert (E3 : p ≫ 3 = p / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (P8 : 8 * (p / 8) <= p < 8 * (p / 8) + 8) by (Z.div_mod_to_equations; lia).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m (p / 8 + 2147450880) [C1 kb]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  clear SHB0.
  assert (BB : bv_unsigned kb < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land p 7 = p mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)) as RB8.
  pose proof (munch_refl [(sp1 + 40, sp1 + 56); (p, p + 1)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  zstep. rewrite Hp. zstep. rewrite E3. zstep. zstep. rewrite (sxb_small kb) by lia. clear SR. zstep.
  destruct SHOK as [H0 | (H1 & H2)]; [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifT_s].
  lstep. ls. lstep. zstep. zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact H40|]. split; [exact H48| exact HN].
Qed.
