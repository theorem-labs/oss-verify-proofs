(* SPDX-License-Identifier: MIT *)
(** * GzBInstP.GzEpiTailB — the harness epilogue's tail on gzio_fuzzer's combined ASan+UBSan harness

    From remove's return (0x87650) to LLVMFuzzerTestOneInput's return, the machine code is:
    - [tl_w1]: a0 := vb (the frame's last-VLA cell at sp1 + 128), s3 := sp1 (the cell at sp1 + 32),
      __asan_allocas_unpoison(vb, sp1);
    - [tl_w2a]: sp := sp1, f from the cells at sp1 + 48 and sp1 + 40 into s3 and s6, s8 := -8, to 0x87670 (the fake
      frame's shadow address stays in s2: this image does not reload it);
    - [tl_w2b] (from 0x87670, where the early return after a refused mkstemp enters too): two shadow bytes of the
      fake frame := 0xf8, __asan_allocas_unpoison(vb, sp1 + 128);
    - [tl_w3a]: [f] := 0x45e0360e (f in s6), f in s3 (not 0: the branch at 0x87690 to the no-fake-frame arm is shown
      not taken), the fake frame's 32 shadow bytes := 0xf5;
    - [tl_w3b]: the flag byte [[f + 248]] := 0, a0 := s10, the 13 saved registers back from usp - 104, sp := usp,
      ret.
    The tail has no shadow check, no UBSan check and no branch to a report or to the trap.
    The runtime: the two calls by [allocas_unpoison_contract], ART across the inline stores by [ART_of_munch], the
    fake frame's release by [af_frame_release].  The model side is [h_vla_close] then [gret]: no model node, so the
    proof is generic over [nstep] ([epi_tail_n]).  The early return ([epi_tail_e]) has no VLA: the slot at sp1 + 128
    is still 0, so its unpoison returns at once ([tl_u0], walked), and its model side is [gret 0].

    [epi_tailA_u] is HarnessEpiP's [epi_tailA] (both ends), whose entry ceiling is at the harness's entry sp
    ([usp <= rt_ceil Σ0], fuzz_gz's premise): the second unpoison clears the shadow up to sp1 + 128, so with only
    [sp1 <= rt_ceil Σ0] the caller's stack shadow may lose poisoned bytes.
    The unpoison contract also drops the leading zero bytes of the entry's stack shadow ([I_alloca.dropz]); the
    hypothesis [RENORM] puts them back (same memory), and RTA proves it by ArtSS's [ART_ss_update]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessPreP HarnessAfterP
  HarnessEpiP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Definition TL_RA1 : Z := 0x87660.   (* after the first __asan_allocas_unpoison *)
Definition TL_RA2 : Z := 0x87684.   (* after the second *)
Definition TL_FL : Z := 0x87718.    (* ld a0,248(s3): the fake frame's flag pointer *)

(** The frame's cells the tail reads: hcellsP's first run (the tail reads the slots +32, +40 and +48). *)
Definition tl_frame (sp1 f file : Z) (j0 j16 j1 : list byte) (w8 : word) : list cell :=
  [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f); C8 (wz (f + 64));
   C8 (wz (f + 32)); C8 (wz file); C8 (wz 2147450880); CB 32 j1; C8 (wz f)].

(** From remove's return: vb from sp1 + 128, s3 := sp1 from sp1 + 32, __asan_allocas_unpoison(vb, sp1). *)
Lemma tl_w1 : forall (usp sp1 f file vb : Z) (j0 j16 j1 : list byte) (w8 : word)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m sp1 (tl_frame sp1 f file j0 j16 j1 w8) -> rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] ->
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz TL_RA1) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz vb) (wz sp1) a2 a3 a4 a5 a6
                   a7 (wz sp1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz HW_RA_ER) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz HW_RA_ER)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF HV S0 SPH.
  unfold tl_frame in HF.
  replace (ret_pc (wz HW_RA_ER)) with (wz HW_RA_ER) by (symmetry; apply ret_pc_even; unfold HW_RA_ER; lia).
  unfold entry_st, HW_RA_ER, TL_RA1, e_aunpoison.
  zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the first unpoison: sp := sp1, f from sp1 + 48 and sp1 + 40 into s3 and s6, -8 into s8, to the tail's
    shared part at 0x87670 (where the early return enters).  s2 keeps the fake frame's shadow address. *)
Lemma tl_w2a : forall (usp sp1 f file : Z) (j0 j16 j1 : list byte) (w8 : word)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m sp1 (tl_frame sp1 f file j0 j16 j1 w8) ->
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (MS (mkR (wz TL_RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                       (wz f) s3 s4 s5 (wz f) s7 (wz (-8)) s9 s10 s11 t3 t4 t5 t6)
                    F (wz HW_EPI_T) fc None m (seg_rom bsegs)))
    (MS (mkR (wz TL_RA1) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz sp1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz TL_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF S0 SPH.
  unfold tl_frame in HF.
  unfold TL_RA1, HW_EPI_T.
  zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** At 0x87670: the fake frame's shadow bytes 4 and 5 := 0xf8 (through s2), vb from sp1 + 128,
    __asan_allocas_unpoison(vb, sp1 + 128). *)
Lemma tl_w2b : forall (usp sp1 f vb : Z) (js : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] ->
  rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 32 js] -> mem_inv bsegs m ->
  0 <= f ≫ 3 < 2 ^ 44 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz TL_RA2) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz vb) (wz (sp1 + 128)) a2 a3 a4 a5 a6 a7
             s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 (wz (-8)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m'
      /\ munch [(f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 32)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 128) [C8 (wz vb)])
    (MS (mkR ra (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 (wz (-8)) s9 s10 s11 t3 t4 t5 t6)
        F (wz HW_EPI_T) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HV HS MI Hsh S0 SPH.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ []
           [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS;
    [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 32)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st, HW_EPI_T, TL_RA2, e_aunpoison.
  ls. ls. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [first [exact MU | replace (f ≫ 3 + 2147450912) with (f ≫ 3 + 2147450880 + 32) by lia; exact MU]|].
  split; [exact WM|]. split; [exact MI| exact HV].
Qed.

(** The early return's second unpoison: __asan_allocas_unpoison(0, top) returns at once (its first test at 0x42604,
    0 - 1 >= top unsigned, to the ret at 0x42658). *)
Lemma tl_u0 : forall (top : Z) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= top < 2 ^ 64 - 1 ->
  evt bsegs (fun ms => exists a2' : word,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz top) a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom bsegs))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz top) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc e_aunpoison m).
Proof.
  intros until m. intros Ht.
  unfold entry_st, e_aunpoison.
  zstep. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; try (exfalso; lia).
  zstep. apply evt_done. eexists. reflexivity.
Qed.

(** After the second unpoison: [f] := kRetiredStackFrameMagic (f in s6), f in s3 (not 0: the fake-frame path; the
    branch at 0x87690 is not taken), the fake frame's 32 shadow bytes := 0xf5 (through s2), to the flag pointer's
    load. *)
Lemma tl_w3a : forall (usp sp1 f : Z) (jh js : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m f [CB 8 jh] ->
  rw_cells bsegs m (f ≫ 3 + 2147450880) [CB 32 js] -> mem_inv bsegs m ->
  0 < f -> f mod 64 = 0 -> f + 256 <= sp1 -> (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  0x7fff7f800000 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR (wz TL_RA2) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-11)) a1 a2 a3 a4 a5 a6 a7
                   (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz TL_FL) fc None m' (seg_rom bsegs)
      /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 32)] m m' /\ wmono bsegs m m'
      /\ mem_inv bsegs m')
    (MS (mkR (wz TL_RA2) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz TL_RA2) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HD HS MI Hf0 Hf64 FS FPL S0 SPH.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ []
           [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS;
    [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 32)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (EF : bv_unsigned (wz f) = f) by (apply unsigned_lit; lia).
  unfold TL_RA2, TL_FL.
  zstep. zstep. ls. zstep. br K0.
  zstep. do 32 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [first [exact MU | replace (f ≫ 3 + 2147450912) with (f ≫ 3 + 2147450880 + 32) by lia; exact MU]|].
  split; [exact WM| exact MI].
Qed.

(** The flag byte cleared through the frame's flag pointer (at f + 248, f in s3), the result from s10, the saved
    registers (from s0 - 256 + 152 = usp - 104 up), the return. *)
Lemma tl_w3b : forall (usp f fl : Z) (r ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem)
    (b : byte),
  0 < f -> f + 256 < 2 ^ 47 -> 0 < fl -> fl + 1 <= usp - 256 -> usp < 2 ^ 47 ->
  ro_cells bsegs m (f + 248) [C8 (wz fl)] -> rw_cells bsegs m fl [C1 b] ->
  rw_cells bsegs m (usp + -104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra0 (wz usp) gp tp t0 t1 t2 s0o s1o r a1 a2 a3 a4 a5 a6 a7 s2o s3o s4o s5o s6o s7o s8o s9o s10o
                   s11o t3 t4 t5 t6) F (ret_pc ra0) fc None m' (seg_rom bsegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' fl [C1 (Z_to_bv 8 0)]
      /\ rw_cells bsegs m' (usp + -104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6 s7 s8 s9 r s11 t3 t4 t5 t6)
        F (wz TL_FL) fc None m (seg_rom bsegs)).
Proof.
  intros until b. intros Hf0 Hfh Hl0 Hlu Hu47 RF HF HSV MI.
  unfold rsav_ofP in HSV |- *. cbn [map] in HSV |- *.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EF : bv_unsigned (wz f) = f) by (apply unsigned_lit; lia).
  unfold TL_FL.
  zstep. ls. zstep. zstep. zstep.
  do 13 zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HF| exact HSV].
Qed.

(** ** The stack shadow across the two unpoisons *)

Lemma tl_dropz_zrun : forall k v, dropz (zrun k ++ v) = dropz v.
Proof.
  intros k v. unfold zrun. induction (Z.to_nat k) as [|n IH]; [reflexivity|].
  cbn [repeat app dropz]. replace (Z.eqb (bv_unsigned z8) 0) with true by reflexivity. exact IH.
Qed.

Lemma tl_dropz_idem : forall v, dropz (dropz v) = dropz v.
Proof.
  induction v as [|b v IH]; [reflexivity|]. cbn [dropz].
  destruct (Z.eqb (bv_unsigned b) 0) eqn:E; [exact IH|]. cbn [dropz]. rewrite E. reflexivity.
Qed.

(** The first unpoison, from the mode cell's base [B - 96] to [B] = sp1: the 12 bytes of the mode cell's shadow
    and the zeros under them go, then the entry's leading zeros. *)
Lemma tl_vsh1 : forall (vsh v : list byte) (k B : Z), length vsh = 12%nat ->
  aunpois_vsh B (B - 96) (vsh ++ zrun k ++ v) = dropz v.
Proof.
  intros vsh v k B L. unfold aunpois_vsh.
  replace (Z.to_nat ((B - (B - 96)) / 8)) with (length vsh)
    by (rewrite L; replace (B - (B - 96)) with 96 by lia; reflexivity).
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. apply tl_dropz_zrun.
Qed.

(** The second unpoison, up to [B] at or below the ceiling: nothing more goes. *)
Lemma tl_vsh2 : forall (v : list byte) (B c : Z), B <= c -> aunpois_vsh B c (dropz v) = dropz v.
Proof.
  intros v B c H. unfold aunpois_vsh.
  assert (H8 : (B - c) / 8 <= 0) by (apply Z.div_le_upper_bound; lia).
  replace (Z.to_nat ((B - c) / 8)) with 0%nat by lia. cbn [skipn]. apply tl_dropz_idem.
Qed.

(** musl's errno lies in CLIENT_STATIC's last row, apart from every RT_STATIC row (HarnessLawsB's last law). *)
Lemma tl_errno_static : forall x, D_defs.ERRNO_A <= x < D_defs.ERRNO_A + 4 -> client_static x.
Proof.
  intros x Hx. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. split.
  - exists 0x6043d0, 0x6265f8. split; [unfold CLIENT_STATIC; cbn [In]; right; right; right; left; reflexivity| lia].
  - intros (lo & hi & Hin & Hr). unfold RT_STATIC in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin | Hin]; [injection Hin as <- <-; lia|]). exact Hin.
Qed.

(** ** The tail, generic over the node relation *)

Section TailA.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** Any node relation: the tail reads no model node. *)
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The mode cell's end does nothing in the model (GzBH/HarnessVlaInstB's [gA_vla_close_a] at the instance). *)
Hypothesis VLA_CLOSE_A : forall B (k : unit -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA bsegs node nstep obsF (k tt) s Q cf -> implMA bsegs node nstep obsF (gbind gops (h_vla_close hops) k) s Q cf.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis AUNPOIS : allocas_unpoison_contract RT.
(** The entry's stack shadow back after the unpoisons dropped its leading zeros: the same memory, the same runtime
    state otherwise (RTA: ArtSS's [ART_ss_update], below). *)
Hypothesis RENORM : forall (Σ Σ0 : rts RT) (m m0 : mem),
  ART RT Σ m -> ART RT Σ0 m0 -> rt_sp0 RT Σ = rt_sp0 RT Σ0 -> rt_vsh RT Σ = dropz (rt_vsh RT Σ0) ->
  exists Σ' : rts RT, ART RT Σ' m /\ rt_vsh RT Σ' = rt_vsh RT Σ0 /\ rt_live RT Σ' = rt_live RT Σ
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ
    /\ rt_allow RT Σ' = rt_allow RT Σ /\ (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo).

Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation hpostA := (hpostA addr env frame cl_live cl_frames RT).

(** A cell run in three pieces around one cell. *)
Lemma tl_split3 : forall (m : mem) A (pA : list cell) (x : cell) (pC : list cell),
  rw_cells bsegs m A (pA ++ x :: pC) ->
  rw_cells bsegs m A pA /\ rw_cells bsegs m (A + Z.of_nat (cells_size pA)) [x]
  /\ rw_cells bsegs m (A + Z.of_nat (cells_size pA) + Z.of_nat (csize x)) pC.
Proof.
  intros m A pA x pC H.
  apply (proj1 (rw_cells_app m A pA (x :: pC))) in H as [HA H].
  change (x :: pC) with ([x] ++ pC) in H.
  apply (proj1 (rw_cells_app m _ [x] pC)) in H as [HX HC]. cbn [cells_size] in HC. rewrite Nat.add_0_r in HC.
  split; [exact HA|]. split; [exact HX| exact HC].
Qed.

Theorem epi_tail_n : epi_tailA_n gops hops addr env frame cl_live cl_frames RT nstep cl_push.
Proof.
  unfold epi_tailA_n.
  intros c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m Σ stop file lv ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 F fc cf
    ENV0 ART0 FR0 ENV HC HSP S32 U16 LOU UT F0 F64 FLO FHI ARTm MI STK FRS SP0 LSP CR LV NFA VSA V12 CEU FRM HA.
  apply VLA_CLOSE_A. cbv beta. rewrite GRET.
  pose proof HC as ((j0 & j16 & j1 & w8 & HF & _) & (vb & VBC & VB32 & VBLO & VBHI) & (jb & JB) & SAV & LEN & _ & _ & _
                    & (jv & VLA) & _ & _ & (ve & ENO)).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _ & _ & Ltrans & Lmono & _).
  pose proof Hpush as (P_live & _ & _ & P_out & _).
  pose proof (af_sp0_range RT AF Σ0 m00 ART0) as SPR0.
  pose proof (af_frames_align RT AF Σ m f 2 ARTm ltac:(rewrite FRS; left; reflexivity)) as (_ & FSEG).
  pose proof errno_below as EB.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOB : 0x7fff7f800000 <= lo).
  { pose proof (af_sp0_win RT AF Σ0 m00 ART0) as W. unfold STACK_WIN in LSP. lia. }
  assert (FLO' : f + 256 <= lo) by lia.
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (EU : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (ES1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (CE : rt_ceil RT Σ = sp1 - 96)
    by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSA V12); [lia | Z.div_mod_to_equations; lia]).
  assert (C0 : rt_ceil RT Σ0 = 2 ^ 47 - 8 * Z.of_nat (length (rt_vsh RT Σ0))) by reflexivity.
  pose proof (proj2 (dropz_split (rt_vsh RT Σ0))) as DL.
  assert (SZS : Z.of_nat (cells_size (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))) = 104)
    by (rewrite hwa_size_map_C8, LEN; reflexivity).
  assert (SZJ : Z.of_nat (cells_size [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]) = usp - 104 - (sp1 + 136))
    by (cbn [cells_size csize]; lia).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ _ _ cf HA) as HA0. fold mo0 in HA0.
  assert (MST : mat_stable (pin (fun _ : Model => True) mo0)) by exact (pin_mat_stable _ mo0 mat_stable_true).
  assert (COK1 : call_ok RT Σ m (wz (sp1 - 96)) lo).
  { unfold call_ok. rewrite EU. split; [exact STK|]. split; [rewrite SP0; exact LSP|].
    split; [unfold RT_STACK; lia|]. split; [unfold USTACK_TOP; lia|]. Z.div_mod_to_equations; lia. }
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ4 : rts RT) (m3 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                            (F' : bvmap 5 word),
       ASTA RT Σ4 (pin (fun _ => True) mo0)
         (eq (MS (mkR ra0 (wz usp) gp tp t0' t1' t2' s0o s1o (wz (if stop then -1 else 0)) a1' a2' a3' a4' a5' a6'
                      a7' s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o t3' t4' t5' t6')
                 F' (ret_pc ra0) fc None m3 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ4 = rt_frames RT Σ0 /\ rt_live RT Σ4 = rt_live RT Σ /\ rt_sp0 RT Σ4 = rt_sp0 RT Σ0
       /\ rt_vsh RT Σ4 = rt_vsh RT Σ0 /\ rt_credit RT Σ4 = rt_credit RT Σ
       /\ ART RT Σ4 m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo usp
       /\ env c s m3 [] (wz usp) tp lo /\ frame c s s m m3 (wz usp) []
       /\ (exists v, rw_cells bsegs m3 D_defs.ERRNO_A [C4 v])).
  2: {
    intros c' (Σ4 & m3 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HC4 & FRS4
               & LV4 & SP4 & VS4 & CR4 & ART4 & MI4 & STK4 & ENV4 & FR4 & ENO4).
    destruct (asta_unpin RT Σ4 _ mo0 _ c' HC4) as [HC' Ho].
    split; [exact Ho|].
    exists Σ4. split.
    - apply (asta_mono RT Σ4 (fun _ => True) _ _ c' HC'). intros ms <-. split.
      + exists t0', t1', t2', (wz (if stop then -1 else 0)), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6',
          F', fc, m3.
        split; [reflexivity|]. split; [exact FRM|].
        split.
        { pose proof ENV as (_ & TP & _ & INCL & _ & BD). pose proof ENV0 as (_ & _ & _ & _ & INCF0 & _).
          rewrite P_live in INCL, BD.
          split; [exact ENV4|]. split; [exact TP|]. split; [constructor|]. split; [rewrite LV4; exact INCL|].
          split; [rewrite FRS4; exact INCF0| rewrite LV4; exact BD]. }
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ FR0 (Lmono _ _ _ _ _ _ _ _ _ FR4 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        split; [unfold gzw; destruct stop; apply bv_eq; vm_compute; reflexivity| exact ENO4].
      + cbn [ms_mem]. split; [exact ART4|]. split; [exact MI4| rewrite EUU; exact STK4].
    - split; [exact FRS4|]. split; [rewrite CR4; exact CR|]. split; [exact SP4|].
      split; [exact VS4| rewrite LV4; exact LV]. }
  intros T c0 <- Hk.
  (* remove's return to the first unpoison *)
  eapply (cps_realizes bsegs _ _ T cf). 2: exact HA0.
  { eapply (asta_evt' RT AF Σ _ _ _ MST). intros ms <-.
    exact (tl_w1 usp sp1 f file vb j0 j16 j1 w8 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8
             s9 (wz (if stop then -1 else 0)) s11 t3 t4 t5 t6 F fc m HF VBC ltac:(lia) ltac:(lia)). }
  intros c1 Hc1.
  (* __asan_allocas_unpoison(vb, sp1) *)
  eapply (cps_realizes bsegs _ _ T c1). 2: exact Hc1.
  { exact (AUNPOIS Σ (pin (fun _ => True) mo0) (wz TL_RA1) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz vb)
             (wz sp1) a2 a3 a4 a5 a6 a7 (wz sp1) (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 (wz (if stop then -1 else 0))
             s11 t3 t4 t5 t6 F fc m vb sp1 lo MST eq_refl eq_refl
             ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia)
             ltac:(rewrite CE; lia) ARTm MI COK1). }
  intros c2 (Σ1 & VS1 & LV1 & FR1 & SP1 & CR1 & AL1 & HA2).
  destruct (ASTA_unpack RT Σ1 _ _ c2 HA2) as (ms2 & (v1 & m1 & RET1 & RA1 & RP1) & HA2'). clear HA2.
  destruct RET1 as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & Fa & ->).
  destruct RA1 as (ART1 & MI1 & WM1 & STK1). rewrite EU in STK1, RP1.
  assert (VS1' : rt_vsh RT Σ1 = dropz (rt_vsh RT Σ0)) by (rewrite VS1, CE, VSA; apply tl_vsh1; exact (proj1 V12)).
  (* the cells above the call's sp, kept (rt_pres) *)
  assert (HF1 : rw_cells bsegs m1 sp1 (tl_frame sp1 f file j0 j16 j1 w8)).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ HF). apply (agree_of_pres _ _ _ _ _ _ RP1). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (VBC1 : rw_cells bsegs m1 (sp1 + 128) [C8 (wz vb)]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ VBC). apply (agree_of_pres _ _ _ _ _ _ RP1). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (JB1 : rw_cells bsegs m1 (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ JB). apply (agree_of_pres _ _ _ _ _ _ RP1). intros x Hx.
    rewrite SZJ in Hx. left. unfold USTACK_TOP. lia. }
  assert (SAV1 : rw_cells bsegs m1 (usp - 104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ SAV). apply (agree_of_pres _ _ _ _ _ _ RP1). intros x Hx.
    rewrite SZS in Hx. left. unfold USTACK_TOP. lia. }
  assert (VLA1 : rw_cells bsegs m1 (sp1 - 96) [CB 96 jv]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ VLA). apply (agree_of_pres _ _ _ _ _ _ RP1). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (ENO1 : rw_cells bsegs m1 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ ENO). apply (agree_of_pres _ _ _ _ _ _ RP1). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. right; left. apply tl_errno_static. lia. }
  (* the first unpoison's return to the second *)
  pose proof (af_frames_wr RT AF Σ1 m1 f 2 ART1 ltac:(rewrite FR1; exact INF)) as (_ & WS1).
  change (fs_size 2 / 8) with 32 in WS1.
  destruct (wr_at_rw_CB m1 (shad f) 32 WS1 ltac:(lia)) as (js1 & SH1).
  change (Z.to_nat 32) with 32%nat in SH1. unfold shad, SHB in SH1. rewrite <- E3 in SH1.
  replace (ret_pc (wz TL_RA1)) with (wz TL_RA1) in HA2' by (symmetry; apply ret_pc_even; unfold TL_RA1; lia).
  eapply (cps_realizes bsegs _ _ T c2). 2: exact HA2'.
  { eapply (asta_evt' RT AF Σ1 _ _ _ MST). intros ms <-.
    exact (tl_w2a usp sp1 f file j0 j16 j1 w8 gp tp t0a t1a t2a v1 a1a a2a a3a a4a a5a a6a a7a (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8
             s9 (wz (if stop then -1 else 0)) s11 t3a t4a t5a t6a Fa fc m1 HF1 ltac:(lia) ltac:(lia)). }
  intros c2t Hc2t. destruct (ASTA_unpack RT Σ1 _ _ c2t Hc2t) as (ms2t & <- & Hc2t'). clear Hc2t.
  (* the tail's shared part (0x87670): the second unpoison's entry *)
  eapply (cps_realizes bsegs _ _ T c2t). 2: exact Hc2t'.
  { eapply (asta_evt' RT AF Σ1 _ _ _ MST). intros ms <-.
    exact (tl_w2b usp sp1 f vb js1 (wz TL_RA1) gp tp t0a t1a t2a v1 a1a a2a a3a a4a a5a a6a a7a (wz f) s4 s5 (wz f) s7
             s9 (wz (if stop then -1 else 0)) s11 t3a t4a t5a t6a Fa fc m1 VBC1 SH1 MI1 Hsh
             ltac:(lia) ltac:(lia)). }
  intros c3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & (m1' & -> & MU2 & WM2 & MI2 & VBC2) & Hc3'). clear Hc3.
  assert (HF2 : rw_cells bsegs m1' sp1 (tl_frame sp1 f file j0 j16 j1 w8)).
  { eapply (rw_cells_transport bsegs _ m1 m1'); [exact HF1 | exact MU2 | exact WM2 |].
    cbn [tl_frame cells_size csize Nat.add disjoint_from]. lia. }
  assert (ART1' : ART RT Σ1 m1').
  { apply (ART_of_munch RT AF Σ1 m1 m1' _ lo ART1 ltac:(rewrite SP1, SP0; exact LSP) MU2 WM2).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; right.
    exists f, 2%nat. split; [rewrite FR1; exact INF|]. change (fs_size 2) with 256.
    rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). change (256 / 8) with 32. unfold shad, SHB.
    rewrite <- E3. lia. }
  assert (JB2 : rw_cells bsegs m1' (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]).
  { eapply (rw_cells_transport bsegs _ m1 m1'); [exact JB1 | exact MU2 | exact WM2 |]. rewrite SZJ.
    cbn [disjoint_from]. lia. }
  assert (SAV2 : rw_cells bsegs m1' (usp - 104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))).
  { eapply (rw_cells_transport bsegs _ m1 m1'); [exact SAV1 | exact MU2 | exact WM2 |]. rewrite SZS.
    cbn [disjoint_from]. lia. }
  assert (VLA2 : rw_cells bsegs m1' (sp1 - 96) [CB 96 jv]).
  { eapply (rw_cells_transport bsegs _ m1 m1'); [exact VLA1 | exact MU2 | exact WM2 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (ENO2 : rw_cells bsegs m1' D_defs.ERRNO_A [C4 ve]).
  { eapply (rw_cells_transport bsegs _ m1 m1'); [exact ENO1 | exact MU2 | exact WM2 |].
    cbn [cells_size csize Nat.add disjoint_from]. unfold D_defs.ERRNO_A, D_defs.TP_A. lia. }
  assert (STK1' : stk bsegs m1' lo (sp1 - 96)).
  { eapply (stk_transport_disjoint bsegs _ m1 m1'); [exact STK1 | exact MU2 | exact WM2 |]. cbn [disjoint_from]. lia. }
  assert (STKa : stk bsegs m1' lo sp1).
  { apply (stk_merge bsegs m1' lo (sp1 - 96) sp1 STK1'); [| lia].
    pose proof (stk_of_rw_cells bsegs _ _ _ VLA2) as K. cbn [cells_size csize Nat.add] in K.
    replace (sp1 - 96 + Z.of_nat 96) with sp1 in K by lia. exact K. }
  assert (COK2 : call_ok RT Σ1 m1' (wz sp1) lo).
  { unfold call_ok. rewrite ES1. split; [exact STKa|]. split; [rewrite SP1, SP0; exact LSP|].
    split; [unfold RT_STACK; lia|]. split; [unfold USTACK_TOP; lia|]. Z.div_mod_to_equations; lia. }
  assert (CE1 : rt_ceil RT Σ1 = 2 ^ 47 - 8 * Z.of_nat (length (dropz (rt_vsh RT Σ0))))
    by (unfold rt_ceil; rewrite VS1'; reflexivity).
  assert (CEL : usp <= rt_ceil RT Σ1) by (rewrite CE1; rewrite C0 in CEU; lia).
  (* __asan_allocas_unpoison(vb, sp1 + 128) *)
  eapply (cps_realizes bsegs _ _ T c3). 2: exact Hc3'.
  { exact (AUNPOIS Σ1 (pin (fun _ => True) mo0) (wz TL_RA2) (wz sp1) gp tp t0a t1a t2a (wz usp) (wz sp1) (wz vb)
             (wz (sp1 + 128)) a2a a3a a4a a5a a6a a7a (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) s7 (wz (-8))
             s9 (wz (if stop then -1 else 0)) s11 t3a t4a t5a t6a Fa fc m1' vb (sp1 + 128) lo MST eq_refl
             eq_refl ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia)
             ltac:(lia) ltac:(lia) ART1' MI2 COK2). }
  intros c4 (Σ2 & VS2 & LV2 & FR2 & SP2 & CR2 & AL2 & HA4).
  destruct (ASTA_unpack RT Σ2 _ _ c4 HA4) as (ms4 & (v2 & m2 & RET2 & RA2 & RP2) & HA4'). clear HA4.
  destruct RET2 as (t0b & t1b & t2b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & ->).
  destruct RA2 as (ART2 & MI3 & WM3 & STK2). rewrite ES1 in STK2, RP2.
  assert (VS2' : rt_vsh RT Σ2 = dropz (rt_vsh RT Σ0)) by (rewrite VS2, VS1'; apply tl_vsh2; lia).
  assert (HF3 : rw_cells bsegs m2 sp1 (tl_frame sp1 f file j0 j16 j1 w8)).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ HF2). apply (agree_of_pres _ _ _ _ _ _ RP2). intros x Hx.
    cbn [tl_frame cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (VBC3 : rw_cells bsegs m2 (sp1 + 128) [C8 (wz vb)]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ VBC2). apply (agree_of_pres _ _ _ _ _ _ RP2). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. left. unfold USTACK_TOP. lia. }
  assert (JB3 : rw_cells bsegs m2 (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ JB2). apply (agree_of_pres _ _ _ _ _ _ RP2). intros x Hx.
    rewrite SZJ in Hx. left. unfold USTACK_TOP. lia. }
  assert (SAV3 : rw_cells bsegs m2 (usp - 104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ SAV2). apply (agree_of_pres _ _ _ _ _ _ RP2). intros x Hx.
    rewrite SZS in Hx. left. unfold USTACK_TOP. lia. }
  assert (ENO3 : rw_cells bsegs m2 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs _ _ _ _ ENO2). apply (agree_of_pres _ _ _ _ _ _ RP2). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. right; left. apply tl_errno_static. lia. }
  (* the second unpoison's return: the fake frame's magic and shadow *)
  assert (INF2 : In (f, 2%nat) (rt_frames RT Σ2)) by (rewrite FR2, FR1; exact INF).
  pose proof (af_frames_wr RT AF Σ2 m2 f 2 ART2 INF2) as (WF2 & WS2).
  change (fs_size 2 - 8) with 248 in WF2. change (fs_size 2 / 8) with 32 in WS2.
  destruct (wr_at_rw_CB m2 f 8 (wr_at_sub m2 f 248 f 8 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia))
    as (jh2 & HD2).
  destruct (wr_at_rw_CB m2 (shad f) 32 WS2 ltac:(lia)) as (js2 & SH2).
  change (Z.to_nat 8) with 8%nat in HD2. change (Z.to_nat 32) with 32%nat in SH2.
  unfold shad, SHB in SH2. rewrite <- E3 in SH2.
  replace (ret_pc (wz TL_RA2)) with (wz TL_RA2) in HA4' by (symmetry; apply ret_pc_even; unfold TL_RA2; lia).
  eapply (cps_realizes bsegs _ _ T c4). 2: exact HA4'.
  { eapply (asta_evt' RT AF Σ2 _ _ _ MST). intros ms <-.
    exact (tl_w3a usp sp1 f jh2 js2 gp tp t0b t1b t2b v2 a1b a2b a3b a4b a5b a6b a7b s4 s5 s7 (wz (-8))
             s9 (wz (if stop then -1 else 0)) s11 t3b t4b t5b t6b Fb fc m2 HD2 SH2 MI3 F0 F64
             ltac:(lia) FHI ltac:(lia) ltac:(lia)). }
  intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m2' & -> & MU5 & WM5 & MI5) & Hc5'). clear Hc5.
  assert (HF5 : rw_cells bsegs m2' sp1 (tl_frame sp1 f file j0 j16 j1 w8)).
  { eapply (rw_cells_transport bsegs _ m2 m2'); [exact HF3 | exact MU5 | exact WM5 |].
    cbn [tl_frame cells_size csize Nat.add disjoint_from]. lia. }
  assert (ART2' : ART RT Σ2 m2').
  { apply (ART_of_munch RT AF Σ2 m2 m2' _ lo ART2 ltac:(rewrite SP2, SP1, SP0; exact LSP) MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 2%nat; split; [exact INF2|];
                         change (fs_size 2) with 256; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; right.
    exists f, 2%nat. split; [exact INF2|]. change (fs_size 2) with 256.
    rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). change (256 / 8) with 32. unfold shad, SHB.
    rewrite <- E3. lia. }
  assert (VBC5 : rw_cells bsegs m2' (sp1 + 128) [C8 (wz vb)]).
  { eapply (rw_cells_transport bsegs _ m2 m2'); [exact VBC3 | exact MU5 | exact WM5 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (JB5 : rw_cells bsegs m2' (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]).
  { eapply (rw_cells_transport bsegs _ m2 m2'); [exact JB3 | exact MU5 | exact WM5 |]. rewrite SZJ.
    cbn [disjoint_from]. lia. }
  assert (SAV4 : rw_cells bsegs m2' (usp - 104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))).
  { eapply (rw_cells_transport bsegs _ m2 m2'); [exact SAV3 | exact MU5 | exact WM5 |]. rewrite SZS.
    cbn [disjoint_from]. lia. }
  assert (ENO5 : rw_cells bsegs m2' D_defs.ERRNO_A [C4 ve]).
  { eapply (rw_cells_transport bsegs _ m2 m2'); [exact ENO3 | exact MU5 | exact WM5 |].
    cbn [cells_size csize Nat.add disjoint_from]. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (STK2' : stk bsegs m2' lo sp1).
  { eapply (stk_transport_disjoint bsegs _ m2 m2'); [exact STK2 | exact MU5 | exact WM5 |]. cbn [disjoint_from]. lia. }
  (* the fake frame's release in the runtime: its flag byte *)
  assert (FRS2 : rt_frames RT Σ2 = (f, 2%nat) :: rt_frames RT Σ0) by (rewrite FR2, FR1; exact FRS).
  destruct (af_frame_release RT AF Σ2 m2' f 2 (rt_frames RT Σ0) ART2' FRS2)
    as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 2) with 256 in RF. replace (f + 256 - 8) with (f + 248) in RF by lia.
  assert (FLL : fl + 1 <= lo) by (rewrite SP2, SP1, SP0 in FLH; lia).
  assert (FLE : ~ (D_defs.ERRNO_A <= fl < D_defs.ERRNO_A + 4)).
  { intros Hfl. apply FLN. right; left. exact (tl_errno_static fl Hfl). }
  assert (SAV5 : rw_cells bsegs m2' (usp + -104)
                   (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)))
    by (replace (usp + -104) with (usp - 104) by lia; exact SAV4).
  (* the flag byte, the restore and the return *)
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 _ _ _ MST). intros ms <-.
    exact (tl_w3b usp f fl (wz (if stop then -1 else 0)) ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o
             (wz TL_RA2) (wz sp1) gp tp t0b t1b t2b (wz sp1) (wz (-11)) a1b a2b a3b a4b a5b a6b a7b
             (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) s7 (wz (-8)) s9 s11 t3b t4b t5b t6b Fb fc m2'
             (Z_to_bv 8 1) F0 ltac:(lia) FL0 ltac:(lia) ltac:(lia) RF FL1 SAV5 MI5). }
  intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m3 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m3 MU6 WM6 FL6) as (ART3 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  destruct (RENORM Σ3 Σ0 m3 m00 ART3 ART0 ltac:(rewrite SP3, SP2, SP1; exact SP0) ltac:(rewrite VS3; exact VS2'))
    as (Σ4 & ART4 & VS4 & LV4 & FRS4 & SP4 & CR4 & AL4 & ARTM4).
  pose proof (ASTA_switch RT Σ3 Σ4 _ _ _ (ASTA_switch RT Σ2 Σ3 _ _ _ Hc6' AL3 ARTM3) AL4 ARTM4) as HC6.
  (* the cells at the end *)
  assert (HF6 : rw_cells bsegs m3 sp1 (tl_frame sp1 f file j0 j16 j1 w8)).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact HF5 | exact MU6 | exact WM6 |].
    cbn [tl_frame cells_size csize Nat.add disjoint_from]. lia. }
  assert (VBC6 : rw_cells bsegs m3 (sp1 + 128) [C8 (wz vb)]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact VBC5 | exact MU6 | exact WM6 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (JB6 : rw_cells bsegs m3 (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact JB5 | exact MU6 | exact WM6 |]. rewrite SZJ.
    cbn [disjoint_from]. lia. }
  assert (ENO6 : rw_cells bsegs m3 D_defs.ERRNO_A [C4 ve]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact ENO5 | exact MU6 | exact WM6 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (STK3 : stk bsegs m3 lo usp).
  { assert (S0 : stk bsegs m3 lo sp1).
    { eapply (stk_transport_disjoint bsegs _ m2' m3); [exact STK2' | exact MU6 | exact WM6 |]. cbn [disjoint_from]. lia. }
    pose proof (stk_of_rw_cells bsegs _ _ _ HF6) as K1. cbn [tl_frame cells_size csize Nat.add] in K1.
    pose proof (stk_of_rw_cells bsegs _ _ _ VBC6) as K2. cbn [cells_size csize Nat.add] in K2.
    pose proof (stk_of_rw_cells bsegs _ _ _ JB6) as K3. rewrite SZJ in K3.
    pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as K4. rewrite SZS in K4.
    apply (stk_merge bsegs m3 lo sp1 usp S0); [| lia].
    apply (stk_merge bsegs m3 sp1 (sp1 + 128) usp); [apply (hwa_stk_eq _ _ _ _ K1); lia| |lia].
    apply (stk_merge bsegs m3 (sp1 + 128) (sp1 + 136) usp);
      [replace (sp1 + 136) with (sp1 + 128 + Z.of_nat 8) by lia; exact K2| |lia].
    apply (stk_merge bsegs m3 (sp1 + 136) (usp - 104) usp);
      [replace (usp - 104) with (sp1 + 136 + (usp - 104 - (sp1 + 136))) by lia; exact K3| |lia].
    replace usp with (usp + -104 + 104) at 2 by lia. exact K4. }
  (* the env and the frame since the tail's entry, at the driver's client [c] (law_A_keep) *)
  assert (ENVc : env c s m [] (wz usp) tp lo).
  { apply (Lpop c s m [] (wz usp) (wz (sp1 - 96)) tp lo s0st m00 []).
    - exact (P_out c (f, 2%nat) s m [] _ tp lo (proj1 ENV)).
    - exact (proj1 ENV0).
    - rewrite EU, EUU. lia.
    - rewrite EU, EUU.
      pose proof (stk_of_rw_cells bsegs _ _ _ VLA) as K0. cbn [cells_size csize Nat.add] in K0.
      pose proof (stk_of_rw_cells bsegs _ _ _ HF) as K1. cbn [cells_size csize Nat.add] in K1.
      pose proof (stk_of_rw_cells bsegs _ _ _ VBC) as K2. cbn [cells_size csize Nat.add] in K2.
      pose proof (stk_of_rw_cells bsegs _ _ _ JB) as K3. rewrite SZJ in K3.
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV) as K4. rewrite SZS in K4.
      apply (stk_merge bsegs m (sp1 - 96) sp1 usp); [replace sp1 with (sp1 - 96 + Z.of_nat 96) at 2 by lia; exact K0| |lia].
      apply (stk_merge bsegs m sp1 (sp1 + 128) usp); [apply (hwa_stk_eq _ _ _ _ K1); lia| |lia].
      apply (stk_merge bsegs m (sp1 + 128) (sp1 + 136) usp);
        [replace (sp1 + 136) with (sp1 + 128 + Z.of_nat 8) by lia; exact K2| |lia].
      apply (stk_merge bsegs m (sp1 + 136) (usp - 104) usp);
        [replace (usp - 104) with (sp1 + 136 + (usp - 104 - (sp1 + 136))) by lia; exact K3| |lia].
      replace usp with (usp - 104 + 104) at 2 by lia. exact K4. }
  assert (ENVA : envA Σ c s m [] (wz usp) tp lo).
  { pose proof ENV as (_ & TP & _ & INCL & _ & BD). pose proof ENV0 as (_ & _ & _ & _ & INCF0 & _).
    rewrite P_live in INCL, BD.
    split; [exact ENVc|]. split; [exact TP|]. split; [constructor|]. split; [exact INCL|].
    split; [rewrite FRS; intros e He; right; exact (INCF0 e He)| exact BD]. }
  assert (AGR : forall a : word, aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                  aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                  outside (fp_of addr []) (bv_unsigned a) -> m3 a = m a).
  { intros a H0 Hc _. rewrite EUU in H0, Hc.
    assert (NF : ~ (f <= bv_unsigned a < f + 256 \/ f ≫ 3 + 2147450880 <= bv_unsigned a < f ≫ 3 + 2147450880 + 32)).
    { intros Hx. apply (NFA _ Hx).
      apply (aclient_mono _ _ usp _ _ (sp1 - 96) _ H0); [intros e He; exact He| intros e He; exact He| lia]. }
    assert (NFL : bv_unsigned a <> fl).
    { intros Efl. rewrite Efl in Hc. apply FLN. rewrite LV2, LV1, FR2, FR1.
      destruct Hc as [H|[H|[H|[H|H]]]];
        [exfalso; lia | right; left; exact H | right; right; left; exact H | right; right; right; left; exact H
        | right; right; right; right; exact H]. }
    rewrite (MU6 a ltac:(cbn [outside]; split; [lia| exact I])).
    rewrite (MU5 a ltac:(cbn [outside]; split; [lia| split; [lia| exact I]])).
    rewrite (RP2 a ltac:(apply (aclient_mono _ _ usp _ _ sp1 _ Hc);
                          [rewrite LV1; intros e He; exact He| rewrite FR1; intros e He; exact He| lia])).
    rewrite (MU2 a ltac:(cbn [outside]; split; [lia| exact I])).
    rewrite (RP1 a ltac:(apply (aclient_mono _ _ usp _ _ (sp1 - 96) _ Hc);
                          [intros e He; exact He| intros e He; exact He| lia])).
    reflexivity. }
  assert (WM : wmono bsegs m m3).
  { apply (wmono_trans bsegs _ _ _ WM1). apply (wmono_trans bsegs _ _ _ WM2).
    apply (wmono_trans bsegs _ _ _ WM3). exact (wmono_trans bsegs _ _ _ WM5 WM6). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3 [] (wz usp) ENV0 ART0 (Z.le_refl _) ENVA ARTm AGR WM MI6
              ltac:(rewrite EUU; exact STK3)) as (ENV3 & FR3).
  apply Hk. exists Σ4, m3, t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb.
  split; [exact HC6|].
  split; [rewrite FRS4, FRS3; reflexivity|].
  split; [rewrite LV4, LV3, LV2, LV1; reflexivity|].
  split; [rewrite SP4, SP3, SP2, SP1; exact SP0|].
  split; [exact VS4|].
  split; [rewrite CR4, CR3, CR2, CR1; reflexivity|].
  split; [exact ART4|]. split; [exact MI6|]. split; [exact STK3|].
  split; [exact ENV3|]. split; [exact FR3|]. exists ve; exact ENO6.
Qed.


(** The early return: from 0x87670 with 0 in s10 and the mode cell's slot still 0, the fake frame's
    shadow bytes 4 and 5, the second unpoison (of an empty range: it returns at once, [tl_u0]), then the fake frame's
    release and the return as in [epi_tail_n]; the stack shadow is the entry's throughout (no VLA was made). *)
Theorem epi_tail_e : epi_tailA_e gops addr env frame cl_live cl_frames RT nstep cl_push.
Proof.
  unfold epi_tailA_e.
  intros c s0st m00 Σ0 lo usp gp tp sp1 f c48 s m Σ ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s7 s9 s11 t3 t4 t5 t6 F fc cf
    ENV0 ART0 FR0 ENV HC HSP S32 U16 LOU UT F0 F64 FLO FHI ARTm MI STK FRS SP0 LSP CR LV NFA VSE CEU FRM HA.
  rewrite GRET.
  pose proof HC as ((ja & jb' & jc & jd & jb & HF) & C48 & SAV & LEN & _ & _ & _ & _ & _ & (ve & ENO)).
  destruct (tl_split3 m sp1 [CB 48 ja; c48; CB 8 jb'; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f)] (C8 (wz 0)) [CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb] HF)
    as (HFA & VBC0 & JB0).
  assert (VBC : rw_cells bsegs m (sp1 + 128) [C8 (wz 0)])
    by (eapply hwa_rw_addr; [| exact VBC0]; cbn [cells_size csize Nat.add]; lia).
  assert (JB : rw_cells bsegs m (sp1 + 136) [CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])
    by (eapply hwa_rw_addr; [| exact JB0]; cbn [cells_size csize Nat.add]; lia).
  clear VBC0 JB0.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _ & _ & Ltrans & Lmono & _).
  pose proof Hpush as (P_live & _ & _ & P_out & _).
  pose proof (af_frames_align RT AF Σ m f 2 ARTm ltac:(rewrite FRS; left; reflexivity)) as (_ & FSEG).
  pose proof errno_below as EB.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOB : 0x7fff7f800000 <= lo).
  { pose proof (af_sp0_win RT AF Σ0 m00 ART0) as W. unfold STACK_WIN in LSP. lia. }
  assert (FLO' : f + 256 <= lo) by lia.
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (ES1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (SZS : Z.of_nat (cells_size (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))) = 104)
    by (rewrite hwa_size_map_C8, LEN; reflexivity).
  assert (SZJ : Z.of_nat (cells_size [CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]) = usp + -104 - (sp1 + 136))
    by (cbn [cells_size csize]; lia).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ _ _ cf HA) as HA0. fold mo0 in HA0.
  assert (MST : mat_stable (pin (fun _ : Model => True) mo0)) by exact (pin_mat_stable _ mo0 mat_stable_true).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ4 : rts RT) (m3 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                            (F' : bvmap 5 word),
       ASTA RT Σ4 (pin (fun _ => True) mo0)
         (eq (MS (mkR ra0 (wz usp) gp tp t0' t1' t2' s0o s1o (wz 0) a1' a2' a3' a4' a5' a6'
                      a7' s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o t3' t4' t5' t6')
                 F' (ret_pc ra0) fc None m3 (seg_rom bsegs))) c'
       /\ rt_frames RT Σ4 = rt_frames RT Σ0 /\ rt_live RT Σ4 = rt_live RT Σ /\ rt_sp0 RT Σ4 = rt_sp0 RT Σ0
       /\ rt_vsh RT Σ4 = rt_vsh RT Σ0 /\ rt_credit RT Σ4 = rt_credit RT Σ
       /\ ART RT Σ4 m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo usp
       /\ env c s m3 [] (wz usp) tp lo /\ frame c s s m m3 (wz usp) []
       /\ (exists v, rw_cells bsegs m3 D_defs.ERRNO_A [C4 v])).
  2: {
    intros c' (Σ4 & m3 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HC4 & FRS4
               & LV4 & SP4 & VS4 & CR4 & ART4 & MI4 & STK4 & ENV4 & FR4 & ENO4).
    destruct (asta_unpin RT Σ4 _ mo0 _ c' HC4) as [HC' Ho].
    split; [exact Ho|].
    exists Σ4. split.
    - apply (asta_mono RT Σ4 (fun _ => True) _ _ c' HC'). intros ms <-. split.
      + exists t0', t1', t2', (wz 0), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc, m3.
        split; [reflexivity|]. split; [exact FRM|].
        split.
        { pose proof ENV as (_ & TP & _ & INCL & _ & BD). pose proof ENV0 as (_ & _ & _ & _ & INCF0 & _).
          rewrite P_live in INCL, BD.
          split; [exact ENV4|]. split; [exact TP|]. split; [constructor|]. split; [rewrite LV4; exact INCL|].
          split; [rewrite FRS4; exact INCF0| rewrite LV4; exact BD]. }
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ FR0 (Lmono _ _ _ _ _ _ _ _ _ FR4 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        split; [unfold gzw; apply bv_eq; vm_compute; reflexivity| exact ENO4].
      + cbn [ms_mem]. split; [exact ART4|]. split; [exact MI4| rewrite EUU; exact STK4].
    - split; [exact FRS4|]. split; [rewrite CR4; exact CR|]. split; [exact SP4|].
      split; [exact VS4| rewrite LV4; exact LV]. }
  intros T c0 <- Hk.
  (* the fake frame's shadow, writable *)
  pose proof (af_frames_wr RT AF Σ m f 2 ARTm INF) as (_ & WS0).
  change (fs_size 2 / 8) with 32 in WS0.
  destruct (wr_at_rw_CB m (shad f) 32 WS0 ltac:(lia)) as (js0 & SH0).
  change (Z.to_nat 32) with 32%nat in SH0. unfold shad, SHB in SH0. rewrite <- E3 in SH0.
  (* 0x87670: two shadow bytes, the second unpoison's entry with the slot's 0 *)
  eapply (cps_realizes bsegs _ _ T cf). 2: exact HA0.
  { eapply (asta_evt' RT AF Σ _ _ _ MST). intros ms <-.
    exact (tl_w2b usp sp1 f 0 js0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz f) s4 s5 (wz f) s7 s9 (wz 0) s11
             t3 t4 t5 t6 F fc m VBC SH0 MI Hsh ltac:(lia) ltac:(lia)). }
  intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & _) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ARTm ltac:(rewrite SP0; exact LSP) MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; right.
    exists f, 2%nat. split; [exact INF|]. change (fs_size 2) with 256.
    rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). change (256 / 8) with 32. unfold shad, SHB.
    rewrite <- E3. lia. }
  (* the unpoison of the empty range [0, sp1 + 128) returns at once *)
  eapply (cps_realizes bsegs _ _ T c1). 2: exact Hc1'.
  { eapply (asta_evt' RT AF Σ _ _ _ MST). intros ms <-.
    exact (tl_u0 (sp1 + 128) (wz TL_RA2) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) a2 a3 a4 a5 a6 a7
             (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) s7 (wz (-8)) s9 (wz 0) s11 t3 t4 t5 t6 F fc m1
             ltac:(lia)). }
  intros c2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (a2' & ->) & Hc2'). clear Hc2.
  replace (ret_pc (wz TL_RA2)) with (wz TL_RA2) in Hc2' by (symmetry; apply ret_pc_even; unfold TL_RA2; lia).
  (* the fake frame's magic and shadow *)
  pose proof (af_frames_wr RT AF Σ m1 f 2 ART1 INF) as (WF2 & WS2).
  change (fs_size 2 - 8) with 248 in WF2. change (fs_size 2 / 8) with 32 in WS2.
  destruct (wr_at_rw_CB m1 f 8 (wr_at_sub m1 f 248 f 8 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia))
    as (jh2 & HD2).
  destruct (wr_at_rw_CB m1 (shad f) 32 WS2 ltac:(lia)) as (js2 & SH2).
  change (Z.to_nat 8) with 8%nat in HD2. change (Z.to_nat 32) with 32%nat in SH2.
  unfold shad, SHB in SH2. rewrite <- E3 in SH2.
  eapply (cps_realizes bsegs _ _ T c2). 2: exact Hc2'.
  { eapply (asta_evt' RT AF Σ _ _ _ MST). intros ms <-.
    exact (tl_w3a usp sp1 f jh2 js2 gp tp t0 t1 t2 (wz 0) (wz (sp1 + 128)) a2' a3 a4 a5 a6 a7 s4 s5 s7 (wz (-8)) s9 (wz 0)
             s11 t3 t4 t5 t6 F fc m1 HD2 SH2 MI1 F0 F64 ltac:(lia) FHI ltac:(lia) ltac:(lia)). }
  intros c5 Hc5.
  destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (m2' & -> & MU5 & WM5 & MI5) & Hc5'). clear Hc5.
  assert (ART2' : ART RT Σ m2').
  { apply (ART_of_munch RT AF Σ m1 m2' _ lo ART1 ltac:(rewrite SP0; exact LSP) MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 2%nat; split; [exact INF|];
                         change (fs_size 2) with 256; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; right.
    exists f, 2%nat. split; [exact INF|]. change (fs_size 2) with 256.
    rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). change (256 / 8) with 32. unfold shad, SHB.
    rewrite <- E3. lia. }
  (* the harness's cells, past the stores in the fake frame and its shadow *)
  assert (HFA1 : rw_cells bsegs m1 sp1 [CB 48 ja; c48; CB 8 jb'; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f)]).
  { eapply (rw_cells_transport bsegs _ m m1); [exact HFA | exact MU1 | exact WM1 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (HFA5 : rw_cells bsegs m2' sp1 [CB 48 ja; c48; CB 8 jb'; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f)]).
  { eapply (rw_cells_transport bsegs _ m1 m2'); [exact HFA1 | exact MU5 | exact WM5 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (VBC1 : rw_cells bsegs m1 (sp1 + 128) [C8 (wz 0)]).
  { eapply (rw_cells_transport bsegs _ m m1); [exact VBC | exact MU1 | exact WM1 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (VBC5 : rw_cells bsegs m2' (sp1 + 128) [C8 (wz 0)]).
  { eapply (rw_cells_transport bsegs _ m1 m2'); [exact VBC1 | exact MU5 | exact WM5 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (JB1 : rw_cells bsegs m1 (sp1 + 136) [CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
  { eapply (rw_cells_transport bsegs _ m m1); [exact JB | exact MU1 | exact WM1 |]. rewrite SZJ.
    cbn [disjoint_from]. lia. }
  assert (JB5 : rw_cells bsegs m2' (sp1 + 136) [CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
  { eapply (rw_cells_transport bsegs _ m1 m2'); [exact JB1 | exact MU5 | exact WM5 |]. rewrite SZJ.
    cbn [disjoint_from]. lia. }
  assert (SAV1 : rw_cells bsegs m1 (usp + -104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))).
  { eapply (rw_cells_transport bsegs _ m m1); [exact SAV | exact MU1 | exact WM1 |]. rewrite SZS.
    cbn [disjoint_from]. lia. }
  assert (SAV5 : rw_cells bsegs m2' (usp + -104) (map C8 (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o))).
  { eapply (rw_cells_transport bsegs _ m1 m2'); [exact SAV1 | exact MU5 | exact WM5 |]. rewrite SZS.
    cbn [disjoint_from]. lia. }
  assert (ENO1 : rw_cells bsegs m1 D_defs.ERRNO_A [C4 ve]).
  { eapply (rw_cells_transport bsegs _ m m1); [exact ENO | exact MU1 | exact WM1 |].
    cbn [cells_size csize Nat.add disjoint_from]. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (ENO5 : rw_cells bsegs m2' D_defs.ERRNO_A [C4 ve]).
  { eapply (rw_cells_transport bsegs _ m1 m2'); [exact ENO1 | exact MU5 | exact WM5 |].
    cbn [cells_size csize Nat.add disjoint_from]. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (STK1 : stk bsegs m1 lo sp1).
  { eapply (stk_transport_disjoint bsegs _ m m1); [exact STK | exact MU1 | exact WM1 |]. cbn [disjoint_from]. lia. }
  assert (STK2' : stk bsegs m2' lo sp1).
  { eapply (stk_transport_disjoint bsegs _ m1 m2'); [exact STK1 | exact MU5 | exact WM5 |]. cbn [disjoint_from]. lia. }
  (* the fake frame's release in the runtime: its flag byte *)
  destruct (af_frame_release RT AF Σ m2' f 2 (rt_frames RT Σ0) ART2' FRS)
    as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 2) with 256 in RF. replace (f + 256 - 8) with (f + 248) in RF by lia.
  assert (FLL : fl + 1 <= lo) by (rewrite SP0 in FLH; lia).
  assert (FLE : ~ (D_defs.ERRNO_A <= fl < D_defs.ERRNO_A + 4)).
  { intros Hfl. apply FLN. right; left. exact (tl_errno_static fl Hfl). }
  (* the flag byte, the restore and the return *)
  eapply (cps_realizes bsegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ _ _ _ MST). intros ms <-.
    exact (tl_w3b usp f fl (wz 0) ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o
             (wz TL_RA2) (wz sp1) gp tp t0 t1 t2 (wz sp1) (wz (-11)) (wz (sp1 + 128)) a2' a3 a4 a5 a6 a7
             (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) s7 (wz (-8)) s9 s11 t3 t4 t5 t6 F fc m2'
             (Z_to_bv 8 1) F0 ltac:(lia) FL0 ltac:(lia) ltac:(lia) RF FL1 SAV5 MI5). }
  intros c6 Hc6.
  destruct (ASTA_unpack RT Σ _ _ c6 Hc6) as (ms6 & (m3 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m3 MU6 WM6 FL6) as (ART3 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  pose proof (ASTA_switch RT Σ Σ3 _ _ _ Hc6' AL3 ARTM3) as HC6.
  (* the cells at the end *)
  assert (HFA6 : rw_cells bsegs m3 sp1 [CB 48 ja; c48; CB 8 jb'; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f)]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact HFA5 | exact MU6 | exact WM6 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (VBC6 : rw_cells bsegs m3 (sp1 + 128) [C8 (wz 0)]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact VBC5 | exact MU6 | exact WM6 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (JB6 : rw_cells bsegs m3 (sp1 + 136) [CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact JB5 | exact MU6 | exact WM6 |]. rewrite SZJ.
    cbn [disjoint_from]. lia. }
  assert (ENO6 : rw_cells bsegs m3 D_defs.ERRNO_A [C4 ve]).
  { eapply (rw_cells_transport bsegs _ m2' m3); [exact ENO5 | exact MU6 | exact WM6 |].
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (STK3 : stk bsegs m3 lo usp).
  { assert (S0 : stk bsegs m3 lo sp1).
    { eapply (stk_transport_disjoint bsegs _ m2' m3); [exact STK2' | exact MU6 | exact WM6 |]. cbn [disjoint_from]. lia. }
    pose proof (stk_of_rw_cells bsegs _ _ _ HFA6) as K1. cbn [cells_size csize Nat.add] in K1.
    pose proof (stk_of_rw_cells bsegs _ _ _ VBC6) as K2. cbn [cells_size csize Nat.add] in K2.
    pose proof (stk_of_rw_cells bsegs _ _ _ JB6) as K3. rewrite SZJ in K3.
    pose proof (stk_of_rw_cells bsegs _ _ _ SAV6) as K4. rewrite SZS in K4.
    apply (stk_merge bsegs m3 lo sp1 usp S0); [| lia].
    apply (stk_merge bsegs m3 sp1 (sp1 + 128) usp); [apply (hwa_stk_eq _ _ _ _ K1); lia| |lia].
    apply (stk_merge bsegs m3 (sp1 + 128) (sp1 + 136) usp);
      [replace (sp1 + 136) with (sp1 + 128 + Z.of_nat 8) by lia; exact K2| |lia].
    apply (stk_merge bsegs m3 (sp1 + 136) (usp + -104) usp);
      [replace (usp + -104) with (sp1 + 136 + (usp + -104 - (sp1 + 136))) by lia; exact K3| |lia].
    replace usp with (usp + -104 + 104) at 2 by lia. exact K4. }
  (* the env and the frame since the tail's entry, at the driver's client [c] (law_A_keep) *)
  assert (ENVc : env c s m [] (wz usp) tp lo).
  { apply (Lpop c s m [] (wz usp) (wz sp1) tp lo s0st m00 []).
    - exact (P_out c (f, 2%nat) s m [] _ tp lo (proj1 ENV)).
    - exact (proj1 ENV0).
    - rewrite ES1, EUU. lia.
    - rewrite ES1, EUU.
      pose proof (stk_of_rw_cells bsegs _ _ _ HFA) as K1. cbn [cells_size csize Nat.add] in K1.
      pose proof (stk_of_rw_cells bsegs _ _ _ VBC) as K2. cbn [cells_size csize Nat.add] in K2.
      pose proof (stk_of_rw_cells bsegs _ _ _ JB) as K3. rewrite SZJ in K3.
      pose proof (stk_of_rw_cells bsegs _ _ _ SAV) as K4. rewrite SZS in K4.
      apply (stk_merge bsegs m sp1 (sp1 + 128) usp); [apply (hwa_stk_eq _ _ _ _ K1); lia| |lia].
      apply (stk_merge bsegs m (sp1 + 128) (sp1 + 136) usp);
        [replace (sp1 + 136) with (sp1 + 128 + Z.of_nat 8) by lia; exact K2| |lia].
      apply (stk_merge bsegs m (sp1 + 136) (usp + -104) usp);
        [replace (usp + -104) with (sp1 + 136 + (usp + -104 - (sp1 + 136))) by lia; exact K3| |lia].
      replace usp with (usp + -104 + 104) at 2 by lia. exact K4. }
  assert (ENVA : envA Σ c s m [] (wz usp) tp lo).
  { pose proof ENV as (_ & TP & _ & INCL & _ & BD). pose proof ENV0 as (_ & _ & _ & _ & INCF0 & _).
    rewrite P_live in INCL, BD.
    split; [exact ENVc|]. split; [exact TP|]. split; [constructor|]. split; [exact INCL|].
    split; [rewrite FRS; intros e He; right; exact (INCF0 e He)| exact BD]. }
  assert (AGR : forall a : word, aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                  aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
                  outside (fp_of addr []) (bv_unsigned a) -> m3 a = m a).
  { intros a H0 Hc _. rewrite EUU in H0, Hc.
    assert (NF : ~ (f <= bv_unsigned a < f + 256 \/ f ≫ 3 + 2147450880 <= bv_unsigned a < f ≫ 3 + 2147450880 + 32)).
    { intros Hx. apply (NFA _ Hx).
      apply (aclient_mono _ _ usp _ _ (sp1 - 96) _ H0); [intros e He; exact He| intros e He; exact He| lia]. }
    assert (NFL : bv_unsigned a <> fl).
    { intros Efl. rewrite Efl in Hc. apply FLN.
      destruct Hc as [H|[H|[H|[H|H]]]];
        [exfalso; lia | right; left; exact H | right; right; left; exact H | right; right; right; left; exact H
        | right; right; right; right; exact H]. }
    rewrite (MU6 a ltac:(cbn [outside]; split; [lia| exact I])).
    rewrite (MU5 a ltac:(cbn [outside]; split; [lia| split; [lia| exact I]])).
    rewrite (MU1 a ltac:(cbn [outside]; split; [lia| exact I])).
    reflexivity. }
  assert (WM : wmono bsegs m m3).
  { apply (wmono_trans bsegs _ _ _ WM1). exact (wmono_trans bsegs _ _ _ WM5 WM6). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3 [] (wz usp) ENV0 ART0 (Z.le_refl _) ENVA ARTm AGR WM MI6
              ltac:(rewrite EUU; exact STK3)) as (ENV3 & FR3).
  apply Hk. exists Σ3, m3, t0, t1, t2, (wz (sp1 + 128)), a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F.
  split; [exact HC6|].
  split; [rewrite FRS3; reflexivity|].
  split; [rewrite LV3; reflexivity|].
  split; [rewrite SP3; exact SP0|].
  split; [rewrite VS3; exact VSE|].
  split; [rewrite CR3; reflexivity|].
  split; [exact ART3|]. split; [exact MI6|]. split; [exact STK3|].
  split; [exact ENV3|]. split; [exact FR3|]. exists ve; exact ENO6.
Qed.

(** HarnessEpiP's [epi_tailA]: both ends. *)
Definition epi_tailA_u : Prop := epi_tailA gops hops addr env frame cl_live cl_frames RT nstep cl_push.

Theorem epi_tail_u : epi_tailA_u.
Proof. exact (conj epi_tail_n epi_tail_e). Qed.

End TailA.

(** ** The instance: RTA, GzBInst/GzEnvB's relations, GzSt's [hzops], any node relation *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_state RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import ArtSS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzObsB GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInstP Require Import HarnessLawsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessVlaInstB.

(** A shadow run with leading zeros, split at the zeros [dropz] drops. *)
Lemma tl_zrun_split : forall (v : list byte) (a : Z), 0 <= a ->
  zrun a ++ v = zrun (a + Z.of_nat (length v - length (dropz v))) ++ dropz v.
Proof.
  intros v a Ha. rewrite (proj1 (dropz_split v)) at 1. rewrite app_assoc, <- zrun_app by lia. reflexivity.
Qed.

(** RTA's [RENORM]: the layout's stack shadow with the entry's leading zeros put back, over the same memory
    ([ART_ss_update] with no write). *)
Lemma rta_renorm : forall (Σ Σ0 : rts RTA) (m m0 : mem),
  ART RTA Σ m -> ART RTA Σ0 m0 -> rt_sp0 RTA Σ = rt_sp0 RTA Σ0 -> rt_vsh RTA Σ = dropz (rt_vsh RTA Σ0) ->
  exists Σ' : rts RTA, ART RTA Σ' m /\ rt_vsh RTA Σ' = rt_vsh RTA Σ0 /\ rt_live RTA Σ' = rt_live RTA Σ
    /\ rt_frames RTA Σ' = rt_frames RTA Σ /\ rt_sp0 RTA Σ' = rt_sp0 RTA Σ /\ rt_credit RTA Σ' = rt_credit RTA Σ
    /\ rt_allow RTA Σ' = rt_allow RTA Σ /\ (forall mo, ARTM RTA Σ mo -> ARTM RTA Σ' mo).
Proof.
  intros Σ Σ0 m m0 HA HA0 ESP EV.
  change (ART RTA Σ m) with (ART_A Σ m) in HA. change (ART RTA Σ0 m0) with (ART_A Σ0 m0) in HA0.
  change (rt_vsh RTA Σ) with (l_vsh (lay Σ)) in EV. change (rt_vsh RTA Σ0) with (l_vsh (lay Σ0)) in EV |- *.
  change (rt_sp0 RTA Σ) with (rtA_sp0 Σ) in ESP. change (rt_sp0 RTA Σ0) with (rtA_sp0 Σ0) in ESP.
  exists (set_vsh Σ (l_vsh (lay Σ0))).
  split; [| split; [reflexivity|]; do 5 (split; [reflexivity|]); intros mo H; exact H].
  change (ART RTA (set_vsh Σ (l_vsh (lay Σ0))) m) with (ART_A (set_vsh Σ (l_vsh (lay Σ0))) m).
  pose proof (ss_bounds Σ0 m0 HA0) as (BC0 & _ & _).
  pose proof (ss_aceil8 Σ m HA) as MA.
  assert (EA : l_ACEIL (lay Σ) = l_ACEIL (lay Σ0)) by (unfold l_ACEIL; unfold rtA_sp0 in ESP; rewrite ESP; reflexivity).
  pose proof (proj2 (dropz_split (l_vsh (lay Σ0)))) as DL. rewrite <- EV in DL.
  unfold l_ceil in BC0.
  assert (HC : l_ACEIL (lay Σ) <= 2 ^ 47 - 8 * Z.of_nat (length (l_vsh (lay Σ0)))) by (rewrite EA; exact BC0).
  apply (ART_ss_update [] Σ m m (l_vsh (lay Σ0)) HA (munch_refl [] m) (wmono_refl bsegs m)
           (art_avoid_far Σ m [] HA (Forall_nil _)) HC).
  destruct (ART_shadow Σ m HA) as ((_ & B) & _).
  rewrite (tl_zrun_split (l_vsh (lay Σ0))) by (apply Z.div_pos; lia).
  rewrite <- EV.
  replace ((2 ^ 47 - 8 * Z.of_nat (length (l_vsh (lay Σ0))) - l_ACEIL (lay Σ)) / 8
           + Z.of_nat (length (l_vsh (lay Σ0)) - length (l_vsh (lay Σ))))
    with ((l_ceil (lay Σ) - l_ACEIL (lay Σ)) / 8).
  - exact B.
  - unfold l_ceil. rewrite Nat2Z.inj_sub by exact DL. Z.div_mod_to_equations. lia.
Qed.

Section Inst.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
Hypothesis GBIND : forall A B (x : @M GSt A) (f : A -> @M GSt B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Variable out : list Z -> M GSt unit.

(** The tail at the combined instance, for any node relation. *)
Theorem gA_epi_tailA_u : forall nstep : node -> Model -> resp -> Model -> list event -> Prop,
  epi_tailA_u gops (hzops out) gaddr genvA gframeA clA_live clA_frames cl_pushA RTA nstep.
Proof.
  intros nstep.
  apply (epi_tail_u gops (hzops out) gaddr genvA gframeA gclientA clA_live clA_frames cl_pushA RTA rta_art_facts nstep
           GRET).
  - intros B k s Q cf H. rewrite GBIND. exact (gA_vla_close_a nstep obsF out B k s Q cf H).
  - exact gA_env_laws.
  - exact gA_cl_push_laws.
  - exact (gA_law_A_keep RTA).
  - exact rta_allocas_unpoison.
  - exact rta_renorm.
Qed.

(** The halts row's relation (GzBInst/GzObsB) and the equivalence row's (GzBInst/GzObsAW). *)
Corollary gA_epi_tailA_u_halts :
  epi_tailA_u gops (hzops out) gaddr genvA gframeA clA_live clA_frames cl_pushA RTA gnstepA.
Proof. exact (gA_epi_tailA_u gnstepA). Qed.

Corollary gA_epi_tailA_u_eq :
  epi_tailA_u gops (hzops out) gaddr genvA gframeA clA_live clA_frames cl_pushA RTA gnstepAW.
Proof. exact (gA_epi_tailA_u gnstepAW). Qed.

End Inst.
