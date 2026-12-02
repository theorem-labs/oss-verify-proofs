(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run's vDSO and vvar pages). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/A02/RT_rep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 107 of its 296 lines of code are new or changed and 119 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_rep.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require NodesA_madv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface R_sizeclass R_cache_defs R_prim_defs R_thread R_m2s
  R_poison R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state TopA_iodefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cpw (c i : Z) : word := Z_to_bv 64 ((i * ClassSize c) / 16).

Definition icells_rep (L : layoutA) (m : mem) : Prop :=
  rw_cells asegs m (l_T L + 0xc60) [C1 (Z_to_bv 8 0)]
  /\ ro_cells asegs m 0x16109d [C1 (Z_to_bv 8 0)] /\ ro_cells asegs m 0x1610a4 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xc6148 [C8 (Z_to_bv 64 0xccc78)] /\ ro_cells asegs m 0xc6178 [C8 (Z_to_bv 64 0xc7fc0)]
  /\ ro_cells asegs m 0xc7fc0 [C8 (Z_to_bv 64 0xbf1d0)] /\ ro_cells asegs m 0xccc95 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0xd017c [C4 (Z_to_bv 64 30)] /\ ro_cells asegs m 0x160fca [C1 (Z_to_bv 8 1)]

  /\ ro_cells asegs m 0xc6dc8 [C8 (Z_to_bv 64 0xc5e80)] /\ ro_cells asegs m 0xc6de0 [C8 (Z_to_bv 64 0x622458)]

  /\ ro_cells asegs m 0xc6cb8 [C8 (Z_to_bv 64 0xd0159)] /\ ro_cells asegs m 0xd0159 [C1 (Z_to_bv 8 1)]
  /\ ro_cells asegs m 0xc7fc8 [C8 (Z_to_bv 64 0xbf604)] /\ ro_cells asegs m 0xc7e80 [C8 (Z_to_bv 64 0xbf0d4)]
  /\ ro_cells asegs m 0xc7f70 [C8 (Z_to_bv 64 0xbfa8c)] /\ ro_cells asegs m 0xc7e58 [C8 (Z_to_bv 64 0xbf850)]
  /\ ro_cells asegs m 0x1610a3 [C1 (Z_to_bv 8 1)]

  /\ rw_cells asegs m 0xccc38 [C8 (Z_to_bv 64 (2 ^ 40))] /\ rw_cells asegs m 0xccc40 [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells asegs m 0x1516e2 [C1 (Z_to_bv 8 0)] /\ rw_cells asegs m 0x160fca [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0xc6148 [C8 (Z_to_bv 64 0xccc78)] /\ rw_cells asegs m (0xccc78 + 44) [C4 (Z_to_bv 64 4096)]
  /\ rw_cells asegs m (0xccc78 + 52) [C4 (Z_to_bv 64 190)] /\ rw_cells asegs m (0xccc78 + 85) [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m (0x602418 + 16) [C4 (Z_to_bv 64 0)] /\ rw_cells asegs m 0xc6da8 [C8 (Z_to_bv 64 16)]
  /\ rw_cells asegs m 0x160f40 [C8 (Z_to_bv 64 0)] /\ rw_cells asegs m 0xcecdc [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m (l_TCX L + 8) [C4 (Z_to_bv 64 0)]
  /\ stk asegs m (l_T L + 2768) (l_T L + 3168)

  /\ rw_cells asegs m (l_T L) [C8 (Z_to_bv 64 (l_TCX L))]

  /\ rw_cells asegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m i_q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)]
  /\ rw_cells asegs m (g_asan_flags + 48) [C4 (Z_to_bv 64 0)]

  /\ rw_cells asegs m 0xc6190 [C8 (Z_to_bv 64 1)] /\ rw_cells asegs m 0x161083 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m 0x16109c [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m 0xc6de0 [C8 (Z_to_bv 64 0x622458)]
  /\ rw_cells asegs m 0x6226d8 [C8 (Z_to_bv 64 4096)]

  /\ Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro.

Definition consts_rep (L : layoutA) (m : mem) : Prop :=
  inst_cells (l_SB L) m /\ mm_gcells m /\ thread_cells (l_TCX L) (l_T L) m /\ m2s_cells m /\ ps_cells m
  /\ stack_cells (l_T L) (l_top L) (l_top L - 0x800000) m /\ client_consts m /\ icells_rep L m.

Definition shw_rep (SB c : Z) (m : mem) : Prop :=
  stk asegs m (shad (rb SB c)) (shad (rb SB c + USERWIN)) /\ stk asegs m (shad (fa SB c)) (shad (rb SB c + 2 ^ 32)).

Definition reg_rep (SB c : Z) (r : regst) (m : mem) : Prop :=
  let R := rinfo (RIS_of SB) c in
  let auser := ClassSize c * Z.of_nat (length (r_st r)) in
  ri_lock m R 0 /\ ri_core m R (Z.of_nat (length (r_fl r))) (r_mfa r) auser (r_muser r)
  /\ (exists rand exh pad nal nfr r0 r1 r2 r3, ri_tail m R rand exh pad nal nfr r0 r1 r2 r3)
  /\ (exists ws, fl_arr m SB c ws /\ 4 * Z.of_nat (length ws) = r_mfa r /\ firstn (length (r_fl r)) ws = map (cpw c) (r_fl r))
  /\ stk asegs m (rb SB c + auser) (rb SB c + r_muser r)
  /\ bytes_at asegs m (shad (rb SB c + auser)) (farun ((r_muser r - auser) / 8))
  /\ shw_rep SB c m.
Definition prim_rep (Σ : rtsA) (m : mem) : Prop := forall c, 1 <= c <= 31 -> reg_rep (l_SB (lay Σ)) c (pr Σ c) m.

Definition pclass_rep (T c : Z) (init : bool) (l : list Z) (m : mem) : Prop :=
  pc_cells m (pc_addr T c) (Z.of_nat (length l)) (if init then MaxCount c else 0) (if init then ClassSize c else 0)
  /\ exists chs, u32arr asegs m (pc_addr T c + 16) chs /\ length chs = 16%nat /\ firstn (length l) chs = map (cpw c) l.
Definition cache_rep (Σ : rtsA) (m : mem) : Prop :=
  forall c, 1 <= c <= 31 -> pclass_rep (l_T (lay Σ)) c (ca_init Σ) (ca Σ c) m.

Definition pchunk (SB c : Z) (i : nat) (st : ckst) (m : mem) : Prop :=
  let AB := p_abeg SB c i in let S := ClassSize c in
  match st with
  | CkIdle => stk asegs m AB (AB + S) /\ pshadow_idle m AB S
  | CkBatch => pshadow_idle m AB S
  | CkAlloc n => wr_at asegs m AB S /\ ahdr m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                 /\ pshadow_alloc m AB S n
  | CkQuar n => wr_at asegs m AB S /\ qhdr3 m (AB + rz_size n - 16) n /\ lch_if m AB (AB + rz_size n - 16) n
                /\ pshadow_quar m AB S n
  end.

Definition schunk (k : nat) (s : secst) (m : mem) : Prop :=
  let mb := s_mb s in let msz := smsz (s_n s) in let AB := mb + 4096 in let M := AB + 2032 in let n := s_n s in
  shdr m mb msz (needed n + rz_size n) (Z.of_nat k) /\ wr_at asegs m mb msz /\ lch m AB M
  /\ (if s_quar s then qhdr3 m M n else ahdr m M n)
  /\ stk asegs m (shad mb) (shad (mb + msz))
  /\ bytes_at asegs m (shad mb) (farun ((4096 + 2048) / 8))
  /\ bytes_at asegs m (shad (AB + 2048)) (if s_quar s then fdrun (ru8 n / 8) else ushadow n)
  /\ bytes_at asegs m (shad (AB + 2048 + ru8 n)) (farun ((msz - 4096 - 2048 - ru8 n) / 8)).
Definition chunk_rep (Σ : rtsA) (m : mem) : Prop :=
  (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk (l_SB (lay Σ)) c i st m)
  /\ (forall k s, nth_error (sec Σ) k = Some s -> schunk k s m).

Definition sec_rep (Σ : rtsA) (m : mem) : Prop :=
  sec_core m (l_PAB (lay Σ)) (sec_nres Σ) (Z.of_nat (length (sec Σ))) /\ sec_pad m
  /\ (exists ws, u64arr asegs m (l_PAB (lay Σ)) ws /\ Z.of_nat (length ws) = sec_nres Σ
                 /\ firstn (length (sec Σ)) ws = map (fun s => Z_to_bv 64 (s_mb s)) (sec Σ))
  /\ sec_page m /\ sec_range m (l_PAB (lay Σ)) /\ sec_junk m /\ name_cells m     .

Definition quar_rep (Σ : rtsA) (m : mem) : Prop :=
  qcache_rep m (qcacheT (l_T (lay Σ))) (ql Σ) /\ qcache_rep m i_q_global (qg Σ)
  /\ rw_cells asegs m i_q_cmutex [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0)].

Definition dep_rep (L : layoutA) (d : depot) (m : mem) : Prop := depot_rep d (DEP_BK (hash_of (d_hs d) 1)) (l_DNB L) (l_SSB L) m.

Definition fs_cls_rep (FSB c : Z) (f : fsst) (m : mem) : Prop :=
  fs_hint FSB c m (fss_hint f) /\ fs_flags FSB c m (fss_flags f) /\ fs_free_frames FSB c m (fss_flags f).

Definition fs_busy (L : layoutA) (frs : list (Z * nat)) (m : mem) : Prop :=
  Forall (fun fk => exists p, fst fk = frame_addr (l_FSB L) (Z.of_nat (snd fk)) p
            /\ wr_at asegs m (fst fk) (fs_size (snd fk)) /\ wr_at asegs m (shad (fst fk)) (fs_size (snd fk) / 8)
            /\ rw_cells asegs m (fst fk + fs_size (snd fk) - 8) [C8 (Z_to_bv 64 (fl_base (l_FSB L) (Z.of_nat (snd fk)) + p))]) frs.
Definition fs_rep (Σ : rtsA) (m : mem) : Prop :=
  let L := lay Σ in let FSB := l_FSB L in
  fs_const FSB m /\ fs_cls_rep FSB 0 (fs0 Σ) m /\ fs_cls_rep FSB 2 (fs2 Σ) m /\ fs_cls_rep FSB 1 (fs4 Σ) m
  /\ rw_cells asegs m tpA [C8 (Z_to_bv 64 FSB)]
  /\ (exists dtvbeg, 0 < dtvbeg < 2 ^ 64 /\ tga_cells (l_DTV L) dtvbeg m)
  /\ (exists tb te, ttls_cells (l_T L) m tb te)
  /\ fs_busy L (frames Σ) m.

Definition ia_rep (Σ : rtsA) (m : mem) : Prop := exists b, ia_state b m.

Definition CS_W : list (Z * Z) :=
  [(0xc5dc0, 0xc5e60); (0xc5e80, 0xc5ed0); (0xc5f00, 0xc5f20); (0xc5f40, 0xc5f60); (0xc5f80, 0xc5fa0); (0xca6d8, 0xcbe18); (0x5f1ad0, 0x601ad0); (0x601ad0, 0x601af8); (0x601af8, 0x601b00); (0x601b00, 0x6023c0); (0x6023c8, 0x602410); (0x602430, 0x602438); (0x602448, 0x6226d8); (0x6226e0, 0x6237c0); (0x6237c8, 0x623cf8)].

Definition CS_ACC : list (Z * Z) :=
  [(0xc5dc0, 0xc5e60); (0xc5e80, 0xc5ed0); (0xc5f00, 0xc5f20); (0xc5f40, 0xc5f60); (0xc5f80, 0xc5fa0); (0xca6d8, 0xcaa10); (0xcbd90, 0xcbe18); (0x5f1ad0, 0x601ad0); (0x601ad0, 0x601af8); (0x601af8, 0x601b00); (0x601b00, 0x6023c0); (0x6023c8, 0x602410); (0x602430, 0x602438); (0x602448, 0x6226d8); (0x6226e0, 0x6237c0); (0x6237c8, 0x623cf8);

   (0x212e0, 0x212f6); (0x21340, 0x21355); (0x21420, 0x21444); (0x21420, 0x21443); (0x216a0, 0x216d5); (0x21400, 0x21404); (0x214e0, 0x214f0); (0x21500, 0x2150b); (0x21520, 0x21521); (0x21540, 0x2154b); (0x21560, 0x2156d); (0x21580, 0x2158b); (0x215a0, 0x215b4); (0x215e0, 0x215ed); (0x21600, 0x21615); (0x216a0, 0x21aa0); (0x21ba0, 0x22ba0); (0x22fe0, 0x231e0); (0x23260, 0x23360); (0x233a0, 0x23820); (0x23940, 0x239b8); (0x239e0, 0x23a54); (0x23a80, 0x23af8); (0x23b20, 0x23b6c); (0x23ba0, 0x23bb3); (0x23be0, 0x23c54); (0x23c80, 0x23cf8); (0x23f40, 0x23f44); (0x24020, 0x24046); (0x24080, 0x24097); (0x240c0, 0x240db); (0x24100, 0x24114); (0x24140, 0x24159); (0x24180, 0x24194); (0x241c0, 0x241d3); (0x24200, 0x2421d); (0x24240, 0x24264); (0x242a0, 0x242b9); (0x242e0, 0x242fa); (0x24320, 0x24345); (0x24380, 0x2439c); (0x243c0, 0x243d6); (0x24400, 0x2441c); (0x24440, 0x24456); (0x24480, 0x2449e); (0x244c0, 0x244d5); (0x24500, 0x24517); (0x24700, 0x24f00); (0x25100, 0x25180); (0x24580, 0x245be); (0x245e0, 0x2461e); (0x24640, 0x24680); (0x246a0, 0x246e0); (0x251e0, 0x251fe); (0x25220, 0x25236); (0x25260, 0x2527c);

   (0x10b6c, 0x10b76); (0x147d0, 0x147d4); (0x1585c, 0x1586d); (0x15840, 0x158c0); (0x1974b, 0x1976c); (0x1d841, 0x1d856); (0x1d856, 0x1d86d); (0x1fa00, 0x1fa80); (0x207d2, 0x207d9); (0x26780, 0x26790); (0x5f1ac0, 0x5f1ad0); (0xc6048, 0xc6050);

   (0x1381a, 0x1382c); (0x14228, 0x14229); (0x16fdf, 0x16fe2); (0x18ea4, 0x18ea7); (0x1df81, 0x1df84); (0x1ea05, 0x1ea08);

   (0x21000, 0x2100c); (0x21020, 0x21034); (0x21060, 0x21070);

   (0x21240, 0x21247); (0x21260, 0x21263); (0x21280, 0x21283); (0x212e0, 0x21301); (0x21340, 0x21362); (0x21420, 0x21447); (0x23d60, 0x23d7f); (0x23da0, 0x23dc1); (0x23e00, 0x23e1f); (0x23e40, 0x23e57); (0x23f00, 0x23f16)].

Definition static_acc (m : mem) : Prop := Forall (fun r => acc asegs m (fst r) (snd r - fst r)) CS_ACC.

Definition shadow_rep (L : layoutA) (m : mem) : Prop :=
  (l_ACEIL L <= l_ceil L /\ bytes_at asegs m (shad (l_ACEIL L)) (zrun ((l_ceil L - l_ACEIL L) / 8) ++ l_vsh L))
  /\ stk asegs m (shad (l_ACEIL L)) (shad (2 ^ 47))
  /\ stk asegs m (pg_dn (shad 0x10000)) (shad SEGTOP_A)
  /\ static_acc m.

Definition shreg (z : Z) : Prop := (K_LOW_SHADOW_lo <= z < K_LOW_SHADOW_hi) \/ (K_HIGH_SHADOW_lo <= z < K_HIGH_SHADOW_hi).

Definition vis_rep (L : layoutA) (A : list (Z * Z)) (m : mem) : Prop :=
  forall a : word, shreg (bv_unsigned a) -> page_allowedb A (page_base a) = true ->
    bv_unsigned a < shad (pg_dn (l_ACEIL L)) ->
    (forall e, In e (l_maps0 L) -> ~ (shad (bv_unsigned (fst e)) <= bv_unsigned a < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
    m a <> None.

Lemma vis_rep_wmono : forall {L} A (m m' : mem), vis_rep L A m -> wmono asegs m m' -> vis_rep L A m'.
Proof.
  intros L A m m' H WM a Hs Hp Hlo Hx. pose proof (H a Hs Hp Hlo Hx) as Ha.
  assert (NS : find_segment asegs (bv_unsigned a) 1 = None).
  { unfold asegs, Tgt_gzio_fuzzer_asan.M.loaded_segments, Tgt_gzio_fuzzer_asan.Tgt_gzio_fuzzer_asan_loaded_segments.
    cbn [find_segment].
    unfold Tgt_gzio_fuzzer_asan.Tgt_gzio_fuzzer_asan_segment_000, Tgt_gzio_fuzzer_asan.Tgt_gzio_fuzzer_asan_segment_001,
      Tgt_gzio_fuzzer_asan.Tgt_gzio_fuzzer_asan_segment_002, Tgt_gzio_fuzzer_asan.Tgt_gzio_fuzzer_asan_segment_003.
    cbn [seg_base seg_size]. unfold shreg, K_LOW_SHADOW_lo, K_LOW_SHADOW_hi, K_HIGH_SHADOW_lo, K_HIGH_SHADOW_hi in Hs.
    destruct Hs as [Hs|Hs];
      repeat match goal with |- context [Z.leb ?x ?y] =>
        first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]; cbn [andb] end; reflexivity. }
  assert (W0 : wview asegs m a <> None) by (unfold wview; destruct (m a); [discriminate | congruence]).
  pose proof (WM a W0) as W1. unfold wview in W1. destruct (m' a) eqn:E; [discriminate|]. rewrite NS in W1. exact W1.
Qed.

Definition ART_A (Σ : rtsA) (m : mem) : Prop :=
  rt_wf Σ /\ consts_rep (lay Σ) m /\ prim_rep Σ m /\ cache_rep Σ m /\ chunk_rep Σ m /\ sec_rep Σ m /\ quar_rep Σ m
  /\ dep_rep (lay Σ) (dep Σ) m /\ fs_rep Σ m /\ ia_rep Σ m /\ shadow_rep (lay Σ) m /\ vis_rep (lay Σ) (rtA_allow Σ) m.

Definition lazy_in_maps_A (mo : Model) : Prop :=
  forall iv, In iv (m_vm_lazy mo) -> 0 < bv_unsigned (snd iv) ->
    exists e, In e (vm_maps (m_vmmaps mo)) /\ bv_unsigned (fst e) <= bv_unsigned (fst iv)
              /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= bv_unsigned (fst e) + bv_unsigned (snd e).
Definition iv_apart (p q : word * word) : Prop :=
  bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q) \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).
Lemma artm_res_keep : forall mo mo' : Model,
  vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo) ->
  m_kernel mo' = m_kernel mo ->
  vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo) ->
  vm_init_sp (m_vmmaps mo') = vm_init_sp (m_vmmaps mo) ->
  Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo')) ->
  (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved asegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))) ->
  (exists rx, vm_reserved (m_vmmaps mo') = segments_reserved asegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo') (vdso_top (m_vmmaps mo'))) (vm_reserved (m_vmmaps mo'))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo'))) (vm_maps (m_vmmaps mo'))).
Proof.
  intros mo mo' E1 E2 E3 E4 HM (rx & H1 & H2 & H3 & H4 & H5 & _).
  assert (Et : vdso_top (m_vmmaps mo') = vdso_top (m_vmmaps mo))
    by (unfold vdso_top, mmap_top, alloc_top; rewrite E3, E4; reflexivity).
  exists rx. rewrite E1, E2, Et. exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 HM))))).
Qed.
Lemma artm_res_mres : forall mo : Model,
  (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved asegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))) ->
  Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)).
Proof.
  intros mo (rx & _ & _ & _ & _ & _ & HM). exact HM.
Qed.
Lemma artm_res_segs : forall (mo : Model) (rx : list (word * word)),
  vm_reserved (m_vmmaps mo) = segments_reserved asegs ++ rx ->
  incl (segments_reserved asegs) (vm_reserved (m_vmmaps mo)).
Proof.
  intros mo rx H. rewrite H. apply incl_appl. apply incl_refl.
Qed.

Definition confined0 (Σ : rtsA) (mo : Model) : Prop :=
  forall z, BackingAlgebra.covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) z = true -> BackingAlgebra.covered (l_maps0 (lay Σ)) z = true.

Definition shadow_lazy (mo : Model) : Prop :=
  forall a : word, shreg (bv_unsigned a) ->
    page_in_ranges (page_base a) (m_vm_lazy mo) = true /\ BackingAlgebra.covered (vm_noaccess (m_vmmaps mo)) (bv_unsigned a) = false.

Definition maps_zbound (mo : Model) : Prop :=
  Z.of_nat (length (vm_maps (m_vmmaps mo))) <= Z.of_nat (length (List.filter vpos (vm_maps (m_vmmaps mo)))) + 1.
Definition artm_sys (Σ : rtsA) (mo : Model) : Prop :=
  BackingAlgebra.model_ivs_wf mo /\ lazy_in_maps_A mo /\ ForallOrdPairs iv_apart (vm_maps (m_vmmaps mo))
  /\ bv_unsigned (vm_init_sp (m_vmmaps mo)) = l_sp0 (lay Σ) /\ confined0 Σ mo /\ shadow_lazy mo /\ maps_zbound mo

  /\ NodesA_madv.noaccess_pos mo.

Definition ARTM_A (Σ : rtsA) (mo : Model) : Prop :=
  Permutation (List.filter vpos (vm_maps (m_vmmaps mo))) (rt_maps Σ)
  (* the launch reserves the vDSO / vvar pair beside
     the image (State.init_reserved), so the reserved ledger is the image's ranges followed by a tail rx: at most 2
     ranges, at most 81920 bytes, each nonempty, page-aligned, above the image and a page above the shadow's high
     end (KHI = 0x10007fff8000), below 2 ^ 47; and it holds the vDSO pair. This is am_reserved
     (the core's cs_ok co_res + co_vdso) with APS.resx_entry_ok unfolded at this image's table. *)
  /\ (exists rx, vm_reserved (m_vmmaps mo) = segments_reserved asegs ++ rx
        /\ Forall (fun iv => 0 < bv_unsigned (snd iv) /\ bv_unsigned (fst iv) mod 4096 = 0 /\ bv_unsigned (snd iv) mod 4096 = 0
                             /\ SEGTOP_A <= bv_unsigned (fst iv) /\ 0x10007fff8000 + 4096 <= bv_unsigned (fst iv)
                             /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= 2 ^ 47) rx
        /\ (length rx <= 2)%nat /\ live_bytes rx <= 81920
        /\ incl (vdso_reserved (m_kernel mo) (vdso_top (m_vmmaps mo))) (vm_reserved (m_vmmaps mo))
        (* (M1): every map is apart from every reserved range (the passed rows' am_mres; the core's cs_ok co_mres;
           iv_apart above is APS.iv_disjoint's body): what a MAP_FIXED request inside one of the runtime's own maps
           needs to miss the launch's tail, wherever the kernel put that map *)
        /\ Forall (fun iv => Forall (iv_apart iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo)))
  /\ VMLIMIT <= vm_limit (m_vmmaps mo) /\ eager_used mo <= E0_MAX + rt_eager Σ /\ artm_sys Σ mo.

Definition RTA : rt_sig := mkRTS rtsA ART_A ARTM_A rtA_live rtA_frames rtA_allow rtA_sp0 rtA_credit (fun Σ => l_vsh (lay Σ)).

Lemma filter_map_remove : forall (l : list (word * word)) (a : word), List.filter vpos (map_remove l a) = map_remove (List.filter vpos l) a.
Proof.
  intros l a. unfold map_remove. induction l as [|e l IH]; [reflexivity|]. cbn [List.filter].
  destruct (negb (bv_eqb (fst e) a)) eqn:Eb; destruct (vpos e) eqn:Ev; cbn [List.filter]; rewrite ?Eb, ?Ev, IH; reflexivity.
Qed.

Lemma filter_cons_pos : forall (e : word * word) (l : list (word * word)), 0 < bv_unsigned (snd e) -> List.filter vpos (e :: l) = e :: List.filter vpos l.
Proof. intros e l H. cbn [List.filter]. unfold vpos. rewrite (proj2 (Z.ltb_lt 0 _) H). reflexivity. Qed.

Lemma filter_vpos_pos : forall (l : list (word * word)), Forall (fun e => 0 < bv_unsigned (snd e)) (List.filter vpos l).
Proof.
  intros l. apply Forall_forall. intros e He. apply List.filter_In in He as [_ He]. unfold vpos in He. apply Z.ltb_lt in He. exact He.
Qed.

Lemma covered_filter_vpos : forall (l : list (word * word)) (z : Z), BackingAlgebra.covered (List.filter vpos l) z = BackingAlgebra.covered l z.
Proof.
  intros l z. induction l as [|e l IH]; [reflexivity|]. cbn [List.filter]. destruct (vpos e) eqn:Ev.
  - unfold BackingAlgebra.covered in *. cbn [existsb]. rewrite IH. reflexivity.
  - unfold BackingAlgebra.covered in *. cbn [existsb]. rewrite IH. unfold vpos in Ev. apply Z.ltb_ge in Ev.
    pose proof (bv_unsigned_in_range _ (snd e)) as Hr. unfold BackingAlgebra.in_iv, BackingAlgebra.in_rng, BackingAlgebra.B, BackingAlgebra.S.
    replace (bv_unsigned (snd e)) with 0 by (unfold bv_modulus in Hr; lia).
    destruct (bv_unsigned (fst e) <=? z) eqn:E1; destruct (z <? bv_unsigned (fst e) + 0) eqn:E2; cbn [andb orb]; try reflexivity.
    apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Lemma vis_premise_filter : forall (l : list (word * word)) (x : Z),
  (forall e, In e (List.filter vpos l) -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e)))) ->
  forall e, In e l -> ~ (shad (bv_unsigned (fst e)) <= x < shad (bv_unsigned (fst e) + bv_unsigned (snd e))).
Proof.
  intros l x H e He. destruct (vpos e) eqn:Ev.
  - exact (H e (proj2 (List.filter_In _ _ _) (conj He Ev))).
  - unfold vpos in Ev. apply Z.ltb_ge in Ev. pose proof (bv_unsigned_in_range _ (snd e)) as Hr.
    replace (bv_unsigned (snd e)) with 0 by (unfold bv_modulus in Hr; lia). rewrite Z.add_0_r. lia.
Qed.

Section Proj.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
Lemma ART_wf : rt_wf Σ.
Proof. exact (proj1 HA). Qed.
Lemma ART_consts : consts_rep (lay Σ) m.
Proof. exact (proj1 (proj2 HA)). Qed.
Lemma ART_prim : prim_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 HA))). Qed.
Lemma ART_cache : cache_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 (proj2 HA)))). Qed.
Lemma ART_chunk : chunk_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HA))))). Qed.
Lemma ART_sec : sec_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HA)))))). Qed.
Lemma ART_quar : quar_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HA))))))). Qed.
Lemma ART_dep : dep_rep (lay Σ) (dep Σ) m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HA)))))))). Qed.
Lemma ART_fs : fs_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HA))))))))). Qed.
Lemma ART_ia : ia_rep Σ m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HA)))))))))). Qed.
Lemma ART_shadow : shadow_rep (lay Σ) m.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HA))))))))))). Qed.
Lemma ART_vis : vis_rep (lay Σ) (rtA_allow Σ) m.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HA))))))))))). Qed.
End Proj.

Lemma ART_intro : forall Σ m, rt_wf Σ -> consts_rep (lay Σ) m -> prim_rep Σ m -> cache_rep Σ m -> chunk_rep Σ m ->
  sec_rep Σ m -> quar_rep Σ m -> dep_rep (lay Σ) (dep Σ) m -> fs_rep Σ m -> ia_rep Σ m -> shadow_rep (lay Σ) m ->
  vis_rep (lay Σ) (rtA_allow Σ) m -> ART_A Σ m.
Proof. intros. unfold ART_A. repeat (split; [assumption|]). assumption. Qed.

Lemma ART_charge : forall Σ m k, ART_A Σ m -> 0 <= k <= credit Σ -> ART_A (chargeΣ Σ k) m.
Proof.
  intros Σ m k (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12) Hk.
  exact (conj (rt_wf_charge Σ k H1 Hk) (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 H12))))))))))).
Qed.

Lemma shad_le_mono : forall x y, x <= y -> shad x <= shad y.
Proof.
  intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia.
Qed.

Lemma stk_sub : forall (m : mem) lo hi lo' hi', stk asegs m lo hi -> lo <= lo' -> hi' <= hi -> stk asegs m lo' hi'.
Proof.
  intros m lo hi lo' hi' (H0 & H1 & H) X1 X2. split; [lia|]. split; [lia|]. intros a Ha. apply H. lia.
Qed.

Lemma shw_user : forall SB c r m, 1 <= c <= 31 -> reg_wf c r -> shw_rep SB c m ->
  stk asegs m (shad (rb SB c)) (shad (rb SB c + r_muser r)) /\ stk asegs m (shad (rb SB c)) (shad (rb SB c + r_muser r + 2 ^ 16)).
Proof.
  intros SB c r m Hc Hr (S1 & S2). pose proof (reg_wf_muser c r Hc Hr) as (U1 & U2).
  split; apply (stk_sub m _ _ _ _ S1); [lia | apply shad_le_mono; lia | lia | apply shad_le_mono; lia].
Qed.

