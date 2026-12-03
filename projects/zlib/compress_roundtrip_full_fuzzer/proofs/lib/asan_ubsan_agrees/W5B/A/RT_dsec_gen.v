(* w5b-carry (          ): A/RT_dsec_gen.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (          s2   ): the secondary release (QuarantineCallback::Recycle of ONE
   secondary chunk: chunk-table removal, madvise of its shadow, munmap, return) from ANY caller frame.  NEW.
   RT_dsec_runA / RT_dsec_ret / RT_dsec.ds_mun state it in the drain's frame (ra        , sp = C - 112, s0..s11 the
   loop's registers) and end in the drain's next state.  Here the frame is Section variables and the run ends at the
   return (pc = ret_pc ra, sp and s0..s11 restored).  The proofs are the drain's (c14's ds_run1 text, the
   submission-5 tactic texts of ds_fin / ds_run2 / ds_ret / ds_mun / item_sec_ok), with the drain's own memory
   obligations (qcache / qbatch / drec frame / rt_pres from the drain's start) replaced by the caller-facing ones:
   the footprint misses [SP, USTACK_TOP) and every client byte above SP, and writability is kept outside the chunk.
   Consumer:             's free_pass_stmt (Put's pass-through at n > QMAX_G). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_quar_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qrec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qrecycle.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qdorec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qcbrec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_sec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_secgbb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qcbrec_S.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_flushshadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_mmapordie.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_secdealloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_secdealloc_p3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_secdealloc_A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_maltail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_led.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_geo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_loop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_istmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_qcbp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_itemp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_geo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_art.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_art2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_runA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_ret.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA_mm.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section Gen.
Variables (Σ : rtsA) (k : nat) (s : secst) (m : mem) (lo SP CBP : Z)
  (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
  (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word).
(** the runtime state: its geometry, its live list, the depot, the queue batches, and the chunk (quarantined) *)
Hypothesis HG : geo_ok Σ.
Hypothesis Hlive : live_wf Σ.
Hypothesis Hdep : depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HQB : Forall (fun b => exists j, nth_error (r_st (pr Σ 24)) j = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 j)
                   (ql Σ ++ qg Σ).
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = true.
(** the memory: the runtime's cells but chunk k's own (ARTc_k), chunk k's header / table / writable shadow
    (schunk_core; its shadow CONTENTS are not read, so a pass-through chunk whose shadow is unpoisoned qualifies),
    mem_inv, the stack below the call.  For the drain's state: ARTc_k_of and schunk_core_of (s_quar s = true). *)
Hypothesis HA : ARTc_k Σ k m.
Hypothesis HSC : schunk_core k s m.
Hypothesis MI : mem_inv asegs m.
Hypothesis ST : stk asegs m lo SP.
(** the frame numbers (the drain's dl_nums N9 / N4 / N5 / N6, at the caller's SP; the release needs no others) *)
Hypothesis HLk : l_ACEIL (lay Σ) <= lo.
Hypothesis N4 : 0x5ff000 <= lo.
Hypothesis N5 : lo + 0x400 <= SP.
Hypothesis N6 : SP + 144 <= 2 ^ 47.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PAB := (l_PAB (lay Σ)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).
#[local] Notation n := (s_n s).
#[local] Notation M := (s_mb s + 6128).
#[local] Notation NS := (length (sec Σ)).

(** the call: Recycle(cb, M) at qcbrec_entry *)
Definition dg_ms : machine_state :=
  MS (mkR ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 (Z_to_bv 64 CBP) (Z_to_bv 64 M) a2 a3 a4 a5 a6 a7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 qcbrec_entry) fc None m (seg_rom asegs).

Definition dg_svc_mad : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a4' a5' a6' t3' t4' t5' t6' : word) (mA : mem) (ws : list word) (lst : secst) (muw mudw : word),
    ms = MSsvc (sd_M_regs (Z_to_bv 64 SP) gp t0' t1' t2' MB MSZ a4' a5' a6' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 madv_ecall) (Z_to_bv 64 233) fc None mA (seg_rom asegs)
    /\ munch (qcbrec_sec_W T SP ++ sd_W SP MB MSZ PAB (Z.of_nat k) (s_mb lst)) m mA /\ wmono asegs m mA
    /\ mem_inv asegs mA
    /\ sd_mid (Z_to_bv 64 SP) ra s0 s1 s2 MB MSZ (needed n + rz_size n) TCX T lo muw mudw mA
    /\ sd_K1 MB MSZ PAB 0x4000 (Z.of_nat NS) (Z.of_nat k) (s_mb lst) ws mA
    /\ Z.of_nat (length ws) = 0x4000 /\ firstn NS ws = map (fun x => Z_to_bv 64 (s_mb x)) (sec Σ)
    /\ nth_error (sec Σ) (NS - 1) = Some lst.

(** what the caller keeps across the release: the footprint misses its stack from SP up and every client byte above SP *)
Definition dg_keep (m0 m' : mem) : Prop :=
  exists W, munch W m0 m' /\ wmono asegs m0 m'
    /\ (forall a n0, SP <= a -> a + n0 <= USTACK_TOP -> disjoint_from W a n0)
    /\ (forall x, aclient (live Σ) (frames Σ) SP x -> outside W x) /\ fsb_miss_pair L W.

Definition dg_svc_mun : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a2' a3' a4' a5' a6' t3' t4' t5' t6' : word) (m' : mem),
    ms = MSsvc (uod_regs ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) t0' t1' t2' MB MSZ a2' a3' a4' a5' a6' s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3' t4' t5' t6')
               F (Z_to_bv 64 sec_munmap_ecall) (Z_to_bv 64 215) fc None m' (seg_rom asegs)
    /\ ARTc (recs Σ k) m' /\ mem_inv asegs m'
    /\ uod_frame m' (Z_to_bv 64 SP) ra s0 s1 s2
    /\ stk asegs m' lo (SP - 48)
    /\ dg_keep m m'.

(** after the munmap and the return: as dg_keep, and writability is kept outside the released chunk *)
Definition dg_keepF (m0 m' : mem) : Prop :=
  exists W, munch W m0 m' /\ wmono_but MB (MB + MSZ) m0 m'
    /\ (forall a n0, SP <= a -> a + n0 <= USTACK_TOP -> disjoint_from W a n0)
    /\ (forall x, aclient (live Σ) (frames Σ) SP x -> outside W x) /\ fsb_miss_pair L W.

Definition dg_post : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms = MS (mkR ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ ARTc (recs Σ k) m' /\ mem_inv asegs m' /\ stk asegs m' lo SP /\ dg_keepF m m'.

Lemma dg_run1 : evt asegs dg_svc_mad dg_ms.
Proof.
  pose proof (dg_ok Σ HG) as (HT & HSB & TSEP).
  pose proof HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
  pose proof (dg_consts L m A1) as (IC & MMG & TC & PS & STS & UB). destruct IC as (IC1 & IC2).

  pose proof HG as (HL & HR & HSW & HFW).
  pose proof HSW as (SW1 & SW2 & SW3 & SW4 & SW5 & SW6).
  pose proof (proj1 (Forall_forall _ _) SW4 s (nth_error_In _ _ Hk)) as ((Hn1 & Hn2) & (G1 & G2 & G3 & G4 & G5) & GP & GF & GS).
  pose proof (nth_error_lt _ _ _ Hk) as Hkl.
  assert (Hnres : sec_nres Σ = 0x4000) by (apply SW3; intros E; rewrite E in Hk; destruct k; discriminate).
  pose proof (smsz_big n ltac:(lia)) as Hbig.

  pose proof A5 as (SC & SPD & (ws & WS & Hwsl & Hwsf) & SPG & SRG & SJK & NMC).
  rewrite Hnres in SC, Hwsl.
  assert (HIN : firstn NS (map bv_unsigned ws) = map s_mb (sec Σ)).
  { rewrite firstn_map, Hwsf, map_map. apply map_ext_in. intros x Hx. apply unsigned_lit.
    pose proof (proj1 (Forall_forall _ _) SW4 x Hx) as ((Y1 & _) & (X1 & _ & X3 & _) & _). pose proof (smsz_pos (s_n x) Y1).
    pose proof (dk_geo Σ HG) as (_ & X & _). lia. }

  pose proof A4 as (_ & CS). pose proof HSC as X. unfold schunk_core in X.
  replace (s_mb s + 4096 + 2032) with M in X by lia.
  destruct X as (SHD & WRM & LCH & (b1 & ctx & fid & Hb1 & QH) & STSH).
  apply (proj1 (rwc_app asegs m _ [C1 (Z_to_bv 8 3); C1 b1; C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n)] [C8 ctx; C8 fid])) in QH.
  destruct QH as (QH & QH2).
  assert (Hb1r : 0 <= bv_unsigned b1 < 256) by (pose proof (bv_unsigned_in_range 8 b1) as X; unfold bv_modulus in X; cbn in X; lia).
  rewrite <- (stdpp.bitvector.definitions.Z_to_bv_bv_unsigned 8 b1) in QH.

  destruct (fl_two_c8 m (T + 2840) ltac:(apply (stk_within m _ _ _ _ STS); [lia | lia | pose proof HT as (X & _); lia])) as (rfw & rfdw & STW).
  rewrite <- (Z_to_bv_bv_unsigned rfw), <- (Z_to_bv_bv_unsigned rfdw) in STW.
  pose proof (dk_geo Σ HG) as (GG1 & GG2 & GG3 & GG4 & GG5 & GG6 & GG7 & GG8).
  pose proof (g_grant Σ HG PAB 0x800000 ltac:(unfold startup_grants; right; left; reflexivity)) as (PA1 & PA2 & PA3 & PA4 & PA5).
  pose proof (g_apart Σ HG 1 2 _ _ ltac:(lia) eq_refl eq_refl) as AP12. cbn [fst snd] in AP12. unfold apart in AP12.
  pose proof (proj1 (Forall_forall _ _) GS (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as AMT.
  cbn [fst snd] in AMT. unfold apart in GP, AMT.
  assert (RSP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; lia).
  eapply evt_cut.
  { unfold dg_ms.
    apply (qcbrec_sec_spec ra (Z_to_bv 64 SP) gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6
             s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m (l_ACEIL L) SB PAB 0x4000 (Z.of_nat NS) ws MB MSZ
             (needed n + rz_size n) (Z.of_nat k) M n (bv_unsigned b1) TCX T (bv_unsigned rfw) (bv_unsigned rfdw) CBP lo);
      rewrite ?RSP.
    all: try assumption.
    - split; [exact SPG|]. split; [exact SC|]. split; [exact SPD|]. split; [exact WS | exact SHD].
    - rewrite Hwsl. clear - PA3 HLk. lia.
    - unfold hide, img_hull_lo, img_hull_hi. rewrite Hwsl. clear - PA5. unfold SEGTOP_A in *. lia.
    - rewrite Hwsl. clear - Hkl SW1. unfold SEC_MAX in *. lia.
    - rewrite Nat2Z.id, HIN. apply in_map. exact (nth_error_In _ _ Hk).
    - rewrite Nat2Z.id, HIN. apply Forall_forall. intros ch Hch. apply in_map_iff in Hch as (x & <- & Hx). intros Hle.
      destruct (In_nth_error _ _ Hx) as (jx & Hjx). destruct (Nat.eq_dec jx k) as [->|Hne].
      + rewrite Hk in Hjx. injection Hjx as <-. lia.
      + pose proof (SW5 jx k x s Hjx Hk Hne) as AX. unfold apart in AX.
        pose proof (proj1 (Forall_forall _ _) SW4 x Hx) as ((Y1 & _) & _). pose proof (smsz_pos (s_n x) Y1). clear - AX Hle Hbig H Hn1. lia.
    - clear - G3 HLk. lia.
    - clear; lia.
    - clear - Hbig Hn1. lia.
    - unfold hide. clear - GP GG6 GG7. lia.
    - clear - Hn1 Hn2. unfold SEC_NMAX in *. lia.
    - apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 SB)] [C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))])) in IC1.
      exact (proj1 IC1).
    - unfold hide. rewrite Hwsl. clear - AP12. lia.
    - clear - N5. lia.
    - clear - N6. lia. }
  intros ms1 P1.
  destruct P1 as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & m1 & -> & MU1 & WM1 & MI1 & K1 & ST1).
  destruct K1 as ((PG1 & SC1 & PD1 & WS1 & SHD1) & HD1 & STW1).
  rewrite RSP in MU1, ST1.

  assert (HTZ : Forall (fun z => T <= fst z /\ snd z <= T + 4096) (TZ_ST T)) by (unfold TZ_ST; repeat constructor; cbn; lia).
  assert (HTZd : disjoint_from (TZ_ST T) T 48 /\ disjoint_from (TZ_ST T) (T + 48) 16 /\ disjoint_from (TZ_ST T) (T + 0xc60) 1
            /\ (forall c', 1 <= c' <= 31 -> disjoint_from (TZ_ST T) (pc_addr T c') 80) /\ disjoint_from (TZ_ST T) (qcacheT T) 32).
  { unfold TZ_ST, pc_addr, qcacheT. cbn [disjoint_from]. split; [split; [lia | exact I]|]. split; [split; [lia | exact I]|].
    split; [split; [lia | exact I]|]. split; [intros c' Hc'; split; [lia | exact I] | split; [lia | exact I]]. }
  assert (CERT1 : Forall (dzoneP Σ [] [] [k; (NS - 1)%nat] (TZ_ST T) IZ_S [] lo SP) (qcbrec_sec_W T SP)).
  { unfold qcbrec_sec_W. apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
    - left. exists (i_sec_mutex, i_sec_mutex + 4). split; [left; reflexivity | cbn; lia].
    - right; left. exists (T + 2768, T + 3168). split; [left; reflexivity | cbn; lia].
    - do 9 right. left. cbn. lia. }
  pose proof (da_consts_k Σ m m1 _ k (TZ_ST T) lo SP HG HTZ HTZd HLk CERT1 MU1 WM1 HA) as CR1.
  pose proof (dg_consts L m1 CR1) as (IC1' & MMG1 & TC1 & PS1 & STS1 & UB1).
  pose proof (ds_rel L m1 CR1) as REL1.

  destruct (nth_error (sec Σ) (NS - 1)) as [lst|] eqn:Hlst; [|apply nth_error_None in Hlst; lia].
  pose proof (proj1 (Forall_forall _ _) SW4 lst (nth_error_In _ _ Hlst)) as ((Ln1 & Ln2) & (LG1 & LG2 & LG3 & LG4 & LG5) & LGP & LGF & LGS).
  pose proof (smsz_big (s_n lst) ltac:(lia)) as Lbig.
  assert (LSHD : shdr m (s_mb lst) (smsz (s_n lst)) (needed (s_n lst) + rz_size (s_n lst)) (Z.of_nat (NS - 1))).
  { destruct (Nat.eq_dec (NS - 1) k) as [E|E].
    - rewrite E in Hlst |- *. rewrite Hk in Hlst. injection Hlst as Els. rewrite <- Els. exact (proj1 HSC).
    - pose proof (CS _ lst Hlst E) as X. unfold schunk in X. exact (proj1 X). }
  unfold shdr in LSHD.
  apply (proj1 (rwc_app asegs m _ [C8 (Z_to_bv 64 (s_mb lst)); C8 (Z_to_bv 64 (smsz (s_n lst))); C8 (Z_to_bv 64 (needed (s_n lst) + rz_size (s_n lst)))]
                                 [C8 (Z_to_bv 64 (Z.of_nat (NS - 1)))])) in LSHD.
  destruct LSHD as (_ & LIDX). cbn [cells_size csize Nat.add Z.of_nat] in LIDX.

  pose proof (g_grant Σ HG TCX 0x10000 ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as (X1 & X2 & X3 & X4 & X5).
  pose proof (g_grant Σ HG T 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (Y1 & Y2 & Y3 & Y4 & Y5).
  pose proof (g_apart Σ HG 1 3 _ _ ltac:(lia) eq_refl eq_refl) as AP13. pose proof (g_apart Σ HG 2 3 _ _ ltac:(lia) eq_refl eq_refl) as AP23.
  cbn [fst snd] in AP13, AP23. unfold apart in AP13, AP23.
  pose proof (proj1 (Forall_forall _ _) GS (PAB, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity)) as AMP.
  pose proof (proj1 (Forall_forall _ _) GS (TCX, 0x10000) ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as AMX.
  pose proof (proj1 (Forall_forall _ _) LGS (PAB, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity)) as ALP.
  pose proof (proj1 (Forall_forall _ _) LGS (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as ALT.
  pose proof (proj1 (Forall_forall _ _) LGS (TCX, 0x10000) ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as ALX.
  cbn [fst snd] in AMP, AMX, ALP, ALT, ALX. unfold apart in AMP, AMX, ALP, ALT, ALX.
  assert (ALM : s_mb lst = MB \/ s_mb lst + 32 <= MB \/ MB + MSZ <= s_mb lst).
  { destruct (Nat.eq_dec (NS - 1) k) as [E|E].
    - left. rewrite E in Hlst. rewrite Hk in Hlst. injection Hlst as <-. reflexivity.
    - pose proof (SW5 (NS - 1)%nat k lst s Hlst Hk E) as A. unfold apart in A. clear - A Lbig Ln1. lia. }

  assert (HWI : nth_error ws k = Some (Z_to_bv 64 MB)).
  { assert (E : nth_error (firstn NS ws) k = nth_error (map (fun s0 => Z_to_bv 64 (s_mb s0)) (sec Σ)) k) by (rewrite Hwsf; reflexivity).
    rewrite nth_error_firstn, nth_error_map, Hk in E. destruct (Nat.ltb_spec k NS); [exact E | lia]. }
  assert (HWL : nth_error ws (NS - 1) = Some (Z_to_bv 64 (s_mb lst))).
  { assert (E : nth_error (firstn NS ws) (NS - 1) = nth_error (map (fun s0 => Z_to_bv 64 (s_mb s0)) (sec Σ)) (NS - 1)) by (rewrite Hwsf; reflexivity).
    rewrite nth_error_firstn, nth_error_map, Hlst in E. destruct (Nat.ltb_spec (NS - 1) NS); [exact E | lia]. }

  destruct (fl_two_c8 m1 (T + 2888) ltac:(apply (stk_within m1 _ _ _ _ STS1); [lia | lia | pose proof HT as (X & _); lia])) as (muw & mudw & MUW).
  assert (MB8 : MB mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(lia) G2); exists 512; reflexivity).
  assert (MSZ8 : MSZ mod 8 = 0).
  { unfold smsz, pg_up. apply Z.mod_divide; [lia|]. exists (((needed n + rz_size n + 4095) / 4096) * 512 + 512). lia. }
  assert (ESH : shad (MB + MSZ) = shad MB + MSZ / 8) by (apply shad_add8'; assumption).
  destruct (stk_CB m1 (shad MB) (MSZ / 8) ltac:(rewrite <- ESH; exact (stk_wmono m m1 _ _ STSH WM1)) ltac:(apply Z.div_pos; lia)) as (shj & SHJ).
  assert (LIDX1 : rw_cells asegs m1 (s_mb lst + 24) [C8 (Z_to_bv 64 (Z.of_nat (NS - 1)))]).
  { apply (rw_cells_transport asegs _ m m1 _ _ LIDX MU1 WM1). unfold qcbrec_sec_W. cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
    unfold i_sec_mutex, INST, g_instance. clear - LG1 LG3 LG5 ALT HLk N5 Lbig Ln1. unfold img_hull_lo, img_hull_hi, SEGTOP_A in *.
    repeat split; try exact I; lia. }
  assert (SJ1 : sec_junk m1).
  { destruct SJK as ((bj & jj & w1 & w2 & w3 & w4 & J1) & (bl & Hbl & J2) & (ga & gm & J3)).
    unfold qcbrec_sec_W in MU1. unfold i_sec_sorted, i_sec_bylog, i_gstat_alloc, i_sec_mutex, INST, g_instance in *.
    split; [exists bj, jj, w1, w2, w3, w4; apply (rw_cells_transport asegs _ m m1 _ _ J1 MU1 WM1); cbn [disjoint_from cells_size csize Nat.add Z.of_nat];
            clear - Y1 Y2 Y5 HLk N5 HSB; destruct HSB as (? & ?); unfold kHighShadowEnd, SEGTOP_A in *; repeat split; try exact I; lia|].
    split; [exists bl; split; [exact Hbl|]; apply (u64arr_transport asegs _ m m1 _ _ J2 MU1 WM1); rewrite Hbl; cbn [disjoint_from Z.of_nat];
            clear - Y1 Y2 Y5 HLk N5 HSB; destruct HSB as (? & ?); unfold kHighShadowEnd, SEGTOP_A in *; repeat split; try exact I; lia|].
    exists ga, gm. apply (rw_cells_transport asegs _ m m1 _ _ J3 MU1 WM1); cbn [disjoint_from cells_size csize Nat.add Z.of_nat];
      clear - Y1 Y2 Y5 HLk N5 HSB; destruct HSB as (? & ?); unfold kHighShadowEnd, SEGTOP_A in *; repeat split; try exact I; lia. }
  apply (proj1 (rwc_app asegs m1 _ [C8 (Z_to_bv 64 MB); C8 (Z_to_bv 64 MSZ); C8 (Z_to_bv 64 (needed n + rz_size n))]
                                  [C8 (Z_to_bv 64 (Z.of_nat k))])) in SHD1.
  destruct SHD1 as (HDA & HDI). cbn [cells_size csize Nat.add Z.of_nat] in HDI.
  eapply evt_cut.
  { apply (secdealloc_A1_spec ra (Z_to_bv 64 SP) gp u0 u1 u2 s0 s1 u3 u4 u5 u6 u7
             s2 s3 s4 s5 s6
             s7 s8 s9
             s10 s11 u8 u9 u10 u11 F fc m1 MB MSZ (needed n + rz_size n) (Z.of_nat k) PAB 0x4000 (Z.of_nat NS)
             (s_mb lst) (Z.of_nat (NS - 1)) TCX T lo ws muw mudw shj); rewrite ?RSP.
    all: try assumption.
    - split; [exact G2|]. split; [clear - Hbig Hn1; lia|].
      unfold smsz, pg_up. apply Z.mod_divide; [lia|]. exists (((needed n + rz_size n + 4095) / 4096) + 1). lia.
    - unfold gobj. clear - G1 G3 G4 G5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold gobj. clear - PA1 PA3 PA4 PA5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold gobj. clear - Y1 Y3 Y4 Y5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold gobj. clear - X1 X3 X4 X5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - clear - LG1 LG3 LG4 LG5 HLk Lbig Ln1. unfold SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold sapart. clear - ALP Lbig Ln1. lia.
    - unfold sapart. clear - AMX. lia.
    - unfold sapart. clear - AP23. lia.
    - unfold sapart. clear - AP12. lia.
    - unfold sapart. clear - AP13. lia.
    - unfold sapart. clear - ALT Lbig Ln1. lia.
    - unfold sapart. clear - ALX Lbig Ln1. lia.
    - clear - Hkl SW1 Hwsl. unfold SEC_MAX in *. lia.
    - rewrite Nat2Z.id. exact HWI.
    - replace (Z.to_nat (Z.of_nat NS - 1)) with (NS - 1)%nat by (clear - Hkl; lia). exact HWL.
    - clear - HSB HLk. destruct HSB as (? & _ & ? & _). unfold kHighShadowEnd in *. lia.
    - clear - N5. lia.
    - clear - N6. lia. }
  intros ms2 P2.
  destruct P2 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & m2 & -> & MU2 & WM2 & MI2 & MID2 & K2).
  rewrite RSP in MU2.
  apply evt_done. unfold dg_svc_mad.
  exists v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, m2, ws, lst, muw, mudw.
  split; [reflexivity|].
  split.
  { apply (munch_trans _ m m1 m2).
    - apply (munch_weaken (qcbrec_sec_W T SP) _ m m1); [|exact MU1]. intros x Hx. apply outside_app_inv in Hx. exact (proj1 Hx).
    - apply (munch_weaken (sd_W SP MB MSZ PAB (Z.of_nat k) (s_mb lst)) _ m1 m2); [|exact MU2]. intros x Hx.
      apply outside_app_inv in Hx. exact (proj2 Hx). }
  split; [exact (wmono_trans _ _ _ _ WM1 WM2)|]. split; [exact MI2|]. split; [exact MID2|]. split; [exact K2|].
  split; [exact Hwsl|]. split; [exact Hwsf | exact Hlst].
Qed.

(**                                (free_pass_stmt): the release's write set misses the fake-stack grant, its shadow
    and the driver cells (fsb_miss_pair, r6).  As             's RT_dsec_fsb.fsb_ds_artc for the grant and its shadow,
    and as             's fsb_dzone for the driver part: IZ_S lies above [       ,        ), and the two driver shadow
    windows are the shadow of image ranges, below every secondary map. *)
Lemma dg_fsbW : forall W zlo zhi, l_ACEIL L <= zlo ->
  Forall (dzoneP Σ [] [] [k; (NS - 1)%nat] (TZ_ST T) IZ_S [] zlo zhi) W -> fsb_miss_pair L W.
Proof.
  intros W zlo zhi Hzlo HW.
  assert (HTZ : Forall (fun z => T <= fst z /\ snd z <= T + 4096) (TZ_ST T)) by (unfold TZ_ST; repeat constructor; cbn; lia).
  pose proof HG as (LO & _ & SW & _).
  destruct SW as (_ & _ & _ & SF & _). rewrite Forall_forall in SF.
  pose proof (fg_facts L LO) as (_ & _ & F2 & F0 & _ & APF & _).
  unfold apart, kFakeStackSize in APF.
  assert (IMG : forall a n0, 0xc1128 <= a -> a + n0 <= 0xc1ec8 -> disjoint_from W a n0).
  { intros a n0 A1 A2. apply (da_img Σ W k (TZ_ST T) zlo zhi HG HTZ Hzlo HW a n0); [unfold SEGTOP_A; lia | unfold SEGTOP_A; lia|].
    unfold IZ_S. cbn [disjoint_from]. unfold i_sec_mutex, i_sec_nres, i_sec_sorted, i_gstat_alloc, INST, g_instance.
    repeat split; try exact I; lia. }
  assert (SHW : forall lw a n0, 0x10000 <= lw -> lw + 40 <= SEGTOP_A -> shad lw <= a -> a + n0 <= shad (lw + 40) ->
                 disjoint_from W a n0).
  { intros lw a n0 L1 L2 L3 L4. pose proof (dk_geo Σ HG) as (_ & _ & _ & _ & G5 & _).
    refine (da_shad_app Σ W k (TZ_ST T) zlo zhi HG HTZ Hzlo HW lw (lw + 40) a n0 _ _ _ _ L3 L4).
    - lia.
    - unfold SEGTOP_A in L2. lia.
    - left. lia.
    - intros k0 sx Hk0 _. pose proof (SF sx (nth_error_In _ _ Hk0)) as (_ & GK & _).
      unfold grant_ok in GK. destruct GK as (_ & _ & _ & _ & GI). lia. }
  split; [|split].
  - refine (da_grant Σ W k (TZ_ST T) zlo zhi HG HTZ Hzlo HW 5%nat (l_FSB L) 0xb09000 (l_FSB L) kFakeStackSize _ _ _ _);
      [reflexivity| lia| lia| unfold kFakeStackSize; lia].
  - refine (da_shad_app Σ W k (TZ_ST T) zlo zhi HG HTZ Hzlo HW (l_FSB L) (l_FSB L + kFakeStackSize)
              (shad (l_FSB L)) (kFakeStackSize / 8) _ _ _ _ _ _); unfold kFakeStackSize in *.
    + lia.
    + lia.
    + lia.
    + intros k0 sx Hk0 _. pose proof (SF sx (nth_error_In _ _ Hk0)) as (_ & _ & _ & AF & _). unfold apart in AF. lia.
    + lia.
    + unfold shad. change (11571200 / 8) with 1446400.
      replace (l_FSB L + 11571200) with (l_FSB L + 1446400 * 8) by lia. rewrite Z.div_add by lia. lia.
  - unfold drv_miss. split; [|split; [|split; [|split; [|split; [|split]]]]].
    + apply IMG; unfold STDERR_VAR; lia.
    + apply IMG; unfold GOT_STDERR; lia.
    + apply IMG; unfold GOT_SSP; lia.
    + apply (SHW S_SHORT).
      * unfold S_SHORT; lia.
      * unfold S_SHORT, SEGTOP_A; lia.
      * apply Z.leb_le. unfold shad, SHB, S_SHORT, DRV_SH_SHORT. reflexivity.
      * apply Z.leb_le. unfold shad, SHB, S_SHORT, DRV_SH_SHORT. reflexivity.
    + apply (SHW S_OVER).
      * unfold S_OVER; lia.
      * unfold S_OVER, SEGTOP_A; lia.
      * apply Z.leb_le. unfold shad, SHB, S_OVER, DRV_SH_OVER. reflexivity.
      * apply Z.leb_le. unfold shad, SHB, S_OVER, DRV_SH_OVER. reflexivity.
    + (* r-cmp at B (       ): the bcmp cells are image cells apart from IZ_S *)
      apply (da_img Σ W k (TZ_ST T) zlo zhi HG HTZ Hzlo HW CMP_REALS 16); [unfold SEGTOP_A; lia | unfold SEGTOP_A; lia|].
      unfold IZ_S. cbn [disjoint_from]. unfold i_sec_mutex, i_sec_nres, i_sec_sorted, i_gstat_alloc, INST, g_instance.
      repeat split; try exact I; lia.
    + apply (da_img Σ W k (TZ_ST T) zlo zhi HG HTZ Hzlo HW CMP_FLAGS 2); [unfold SEGTOP_A; lia | unfold SEGTOP_A; lia|].
      unfold IZ_S. cbn [disjoint_from]. unfold i_sec_mutex, i_sec_nres, i_sec_sorted, i_gstat_alloc, INST, g_instance.
      repeat split; try exact I; lia.
Qed.

Lemma dg_fin : forall (W0 : list ivl) (lst : secst) (ws : list word) (m2 : mem) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 muw mudw : word),
  nth_error (sec Σ) (NS - 1) = Some lst -> Z.of_nat (length ws) = 0x4000 ->
  firstn NS ws = map (fun x => Z_to_bv 64 (s_mb x)) (sec Σ) ->
  munch (W0 ++ [(s_mb lst + 24, s_mb lst + 32)]) m m2 -> wmono asegs m m2 ->
  Forall (dzoneP Σ [] [] [k] (TZ_ST T) IZ_S [] lo SP) W0 ->
  sd_K MB MSZ (needed n + rz_size n) PAB 0x4000 (Z.of_nat NS) (Z.of_nat k) (s_mb lst) T ws muw mudw m2 ->
  mem_inv asegs m2 -> uod_frame m2 (Z_to_bv 64 SP) ra s0 s1 s2 ->
  stk asegs m2 lo (SP - 48) ->
  dg_svc_mun
    (MSsvc (uod_regs ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) v0 v1 v2 MB MSZ v3 v4 v5 v6 v7 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v9 v10 v11)
           F (Z_to_bv 64 sec_munmap_ecall) (Z_to_bv 64 215) fc None m2 (seg_rom asegs)).
Proof.
  intros W0 lst ws m2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 muw mudw Hlst Hwsl Hwsf MU WM CERT0 K2 MI2 UF2 ST2.
  pose proof HG as (HL & HR & HSW & HFW).
  pose proof HSW as (SW1 & SW2 & SW3 & SW4 & SW5 & SW6).
  pose proof (nth_error_lt _ _ _ Hk) as Hkl.
  assert (Hnres : sec_nres Σ = 0x4000) by (apply SW3; intros E; rewrite E in Hk; destruct k; discriminate).
  pose proof (proj1 (Forall_forall _ _) SW4 lst (nth_error_In _ _ Hlst)) as ((Ln1 & Ln2) & (LG1 & LG2 & LG3 & LG4 & LG5) & LGP & LGF & LGS).
  pose proof (smsz_big (s_n lst) ltac:(clear - Ln1; lia)) as Lbig.
  pose proof (dk_geo Σ HG) as (GG1 & GG2 & GG3 & GG4 & GG5 & GG6 & GG7 & GG8).
  assert (HTZ : Forall (fun z => T <= fst z /\ snd z <= T + 4096) (TZ_ST T)) by (unfold TZ_ST; repeat constructor; cbn; lia).
  assert (HTZd : disjoint_from (TZ_ST T) T 48 /\ disjoint_from (TZ_ST T) (T + 48) 16 /\ disjoint_from (TZ_ST T) (T + 0xc60) 1
            /\ (forall c', 1 <= c' <= 31 -> disjoint_from (TZ_ST T) (pc_addr T c') 80) /\ disjoint_from (TZ_ST T) (qcacheT T) 32).
  { unfold TZ_ST, pc_addr, qcacheT. cbn [disjoint_from]. split; [split; [lia | exact I]|]. split; [split; [lia | exact I]|].
    split; [split; [lia | exact I]|]. split; [intros c' Hc'; split; [lia | exact I] | split; [lia | exact I]]. }
  destruct K2 as (SCK & PDK & SJK2 & WSK & LIK & _). rewrite Nat2Z.id in WSK.
  set (LC := [(s_mb lst + 24, s_mb lst + 32)]) in *.
  assert (CERT : Forall (dzoneP Σ [] [] [k; (NS - 1)%nat] (TZ_ST T) IZ_S [] lo SP) (W0 ++ LC)).
  { apply Forall_app. split; [apply (dzoneP_mono_DS _ _ _ [k]); [intros x [E|[]]; left; exact E | exact CERT0]|].
    apply Forall_cons; [|apply Forall_nil]. do 7 right. left. exists (NS - 1)%nat, lst. split; [right; left; reflexivity|].
    split; [exact Hlst|]. cbn [fst snd]. clear - Lbig Ln1. lia. }
  assert (LCS : forall a n0, l_ACEIL L <= a -> disjoint_from LC a n0).
  { intros a n0 Ha. unfold LC. cbn [disjoint_from]. split; [|exact I]. clear - Ha LG3 Lbig Ln1. lia. }
  assert (STK_AV : forall a n0, SP <= a -> a + n0 <= USTACK_TOP -> disjoint_from (W0 ++ LC) a n0).
  { intros a n0 H1 H2. apply dsj_app; [|apply LCS; clear - H1 HLk N5; lia].
    exact (dp_stack_hw Σ [] [] [k] (TZ_ST T) IZ_S [] lo SP HG (da_HD Σ) (da_HD Σ) da_HDC IZ_S_in HTZ HLk ltac:(clear - N5; lia) W0 CERT0 a n0 H1 H2). }
  unfold dg_svc_mun. exists v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, m2. split; [reflexivity|].
  split.
  {
    apply (ds_artc_k Σ m m2 (W0 ++ LC) k s lst (TZ_ST T) lo SP ws HG Hk Hlst HTZ HTZd HLk CERT Hdep HQB MU WM HA).
    - rewrite Hnres. exact SCK.
    - exact PDK. - exact SJK2. - exact WSK. - rewrite Hnres. exact Hwsl. - exact Hwsf.
    - intros Hlt. split; [|exact LIK].
      assert (HnIn : ~ In (NS - 1)%nat [k]) by (intros [E|[]]; clear - E Hlt; lia).
      pose proof (kw_schunk Σ W0 [k] HG
                    (dp_shad_app_hw Σ [] [] [k] (TZ_ST T) IZ_S [] lo SP HG (da_HD Σ) (da_HD Σ) da_HDC IZ_S_in HTZ HLk W0 CERT0)
                    (dp_secmap_hw Σ [] [] [k] (TZ_ST T) IZ_S [] lo SP HG (da_HD Σ) (da_HD Σ) da_HDC IZ_S_in HTZ HLk W0 CERT0)
                    (NS - 1)%nat lst Hlst HnIn) as (LA1 & LA2 & LA3 & LA4 & LA5 & LA6).
      assert (LSH : forall a n0, 0 <= n0 -> shad (s_mb lst) <= a -> a + n0 <= shad (s_mb lst + smsz (s_n lst)) -> disjoint_from LC a n0).
      { intros a n0 H0 H1 H2. unfold LC. cbn [disjoint_from]. split; [|exact I].
        pose proof (dp_shad_rng (s_mb lst) ltac:(lia)). pose proof (dp_shad_rng (s_mb lst + smsz (s_n lst)) ltac:(lia)).
        clear - H0 H1 H2 H H3 LG4 Lbig Ln1. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *. lia. }
      pose proof (dp_shad_mono (s_mb lst) (s_mb lst + 4096 + 2048) ltac:(lia)) as Q1.
      pose proof (fk_map Σ HG _ lst Hlst) as (_ & _ & _ & _ & _ & _ & _ & LRoom & LRu & _).
      assert (Hru : 8 <= ru8 (s_n lst) /\ s_n lst <= ru8 (s_n lst) /\ 6144 + ru8 (s_n lst) <= smsz (s_n lst)).
      { split; [|split; [exact LRu | exact LRoom]]. unfold ru8.
        assert (X : 1 <= (s_n lst + 7) / 8) by (apply Z.div_le_lower_bound; clear - Ln1; lia). clear - X; lia. }
      unfold schunk_avoid_nh. split; [|split; [|split; [|split; [|split]]]].
      + apply dsj_app; [apply (dsj_sub W0 (s_mb lst) 32); [exact LA1 | clear; lia | clear; lia]|]. unfold LC. cbn [disjoint_from]. split; [clear; lia | exact I].
      + apply dsj_app; [exact LA2|]. unfold LC. cbn [disjoint_from]. split; [clear; lia | exact I].
      + apply dsj_app; [exact LA3|]. unfold LC. cbn [disjoint_from]. split; [|exact I]. destruct (s_quar lst); clear; lia.
      + apply dsj_app; [exact LA4|]. apply LSH; [clear; lia | clear; lia|]. change ((4096 + 2048) / 8) with 768. rewrite Z.max_r by (clear; lia).
        pose proof (fk_shad_le2 (s_mb lst) 6144 ltac:(clear - LG1; lia) ltac:(clear; lia)) as LX1.
        pose proof (dp_shad_mono (s_mb lst + 6144) (s_mb lst + smsz (s_n lst)) ltac:(clear - Hru; lia)) as LX2. change (6144 / 8) with 768 in LX1. clear - LX1 LX2. lia.
      + apply dsj_app; [exact LA5|]. destruct Hru as (U1 & U2 & U3).
        pose proof (fk_shad_le2 (s_mb lst + 6144) (ru8 (s_n lst)) ltac:(clear - LG1; lia) ltac:(clear - U1; lia)) as E2.
        pose proof (dp_shad_mono (s_mb lst + 6144 + ru8 (s_n lst)) (s_mb lst + smsz (s_n lst)) ltac:(clear - U3; lia)) as E4.
        pose proof (dp_shad_mono (s_mb lst) (s_mb lst + 6144) ltac:(clear; lia)) as E5.
        assert (E7 : 0 <= ru8 (s_n lst) / 8) by (apply Z.div_pos; clear - U1; lia).
        replace (s_mb lst + 4096 + 2048) with (s_mb lst + 6144) by (clear; ring).
        apply LSH; [clear; lia | exact E5|].
        destruct (s_quar lst); [rewrite fdrun_lenZ by exact E7 | rewrite (fl_ushadow_len (s_n lst)) by (clear - Ln1; lia)]; clear - E2 E4; lia.
      + apply dsj_app; [exact LA6|]. destruct Hru as (U1 & U2 & U3).
        pose proof (fk_shad_le2 (s_mb lst + 6144 + ru8 (s_n lst)) (smsz (s_n lst) - 6144 - ru8 (s_n lst)) ltac:(clear - LG1 U1; lia) ltac:(clear - U3; lia)) as E3.
        replace (s_mb lst + 6144 + ru8 (s_n lst) + (smsz (s_n lst) - 6144 - ru8 (s_n lst))) with (s_mb lst + smsz (s_n lst)) in E3 by (clear; ring).
        pose proof (dp_shad_mono (s_mb lst) (s_mb lst + 6144 + ru8 (s_n lst)) ltac:(clear - U1; lia)) as E6.
        assert (E8 : 0 <= (smsz (s_n lst) - 6144 - ru8 (s_n lst)) / 8) by (apply Z.div_pos; clear - U3; lia).
        replace (s_mb lst + 4096 + 2048 + ru8 (s_n lst)) with (s_mb lst + 6144 + ru8 (s_n lst)) by (clear; ring).
        replace (smsz (s_n lst) - 4096 - 2048 - ru8 (s_n lst)) with (smsz (s_n lst) - 6144 - ru8 (s_n lst)) by (clear; ring).
        rewrite Z.max_r by exact E8.
        apply LSH; [exact E8 | exact E6 | clear - E3; lia]. }
  split; [exact MI2|]. split; [exact UF2|]. split; [exact ST2|].
  (* the caller-facing frame: the drain's loop memory, replaced *)
  exists (W0 ++ LC). split; [exact MU|]. split; [exact WM|]. split; [exact STK_AV|].
  split; [exact (ds_client Σ W0 k s lst (TZ_ST T) lo SP HG Hk Hq (nth_error_In _ _ Hlst) HTZ HLk ltac:(lia) CERT0 Hlive)|].
  exact (dg_fsbW (W0 ++ LC) lo SP HLk CERT).
Qed.

Lemma dg_run2 : forall ms0, dg_svc_mad ms0 -> evt asegs dg_svc_mun (nretA ms0 (mad_eff s)).
Proof.
  intros ms0 (t0' & t1' & t2' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & mA & ws & lst & muw & mudw
              & -> & MU1 & WM1 & MI1 & MID & K1 & Hwsl & Hwsf & Hlst).
  pose proof (dg_ok Σ HG) as (HT & HSB & TSEP).
  pose proof HG as (HL & HR & HSW & HFW).
  pose proof HSW as (SW1 & SW2 & SW3 & SW4 & SW5 & SW6).
  pose proof (proj1 (Forall_forall _ _) SW4 s (nth_error_In _ _ Hk)) as ((Hn1 & Hn2) & (G1 & G2 & G3 & G4 & G5) & GP & GF & GS).
  pose proof (nth_error_lt _ _ _ Hk) as Hkl.
  pose proof (smsz_big n ltac:(clear - Hn1; lia)) as Hbig.
  pose proof (proj1 (Forall_forall _ _) SW4 lst (nth_error_In _ _ Hlst)) as ((Ln1 & Ln2) & (LG1 & LG2 & LG3 & LG4 & LG5) & LGP & LGF & LGS).
  pose proof (smsz_big (s_n lst) ltac:(clear - Ln1; lia)) as Lbig.
  pose proof (dk_geo Σ HG) as (GG1 & GG2 & GG3 & GG4 & GG5 & GG6 & GG7 & GG8).
  pose proof (g_grant Σ HG PAB 0x800000 ltac:(unfold startup_grants; right; left; reflexivity)) as (PA1 & PA2 & PA3 & PA4 & PA5).
  pose proof (g_grant Σ HG TCX 0x10000 ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as (X1 & X2 & X3 & X4 & X5).
  pose proof (g_grant Σ HG T 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (Y1 & Y2 & Y3 & Y4 & Y5).
  pose proof (g_apart Σ HG 1 2 _ _ ltac:(clear; lia) eq_refl eq_refl) as AP12. pose proof (g_apart Σ HG 2 3 _ _ ltac:(clear; lia) eq_refl eq_refl) as AP23.
  cbn [fst snd] in AP12, AP23. unfold apart in AP12, AP23.
  pose proof (proj1 (Forall_forall _ _) GS (PAB, 0x800000) ltac:(unfold startup_grants; right; left; reflexivity)) as AMP.
  pose proof (proj1 (Forall_forall _ _) GS (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as AMT.
  pose proof (proj1 (Forall_forall _ _) LGS (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as ALT.
  cbn [fst snd] in AMP, AMT, ALT. unfold apart in AMP, AMT, ALT, GP.
  assert (ALM : s_mb lst = MB \/ s_mb lst + 32 <= MB \/ MB + MSZ <= s_mb lst).
  { destruct (Nat.eq_dec (NS - 1) k) as [E|E].
    - left. rewrite E in Hlst. rewrite Hk in Hlst. injection Hlst as <-. reflexivity.
    - pose proof (SW5 (NS - 1)%nat k lst s Hlst Hk E) as A. unfold apart in A. clear - A Lbig Ln1. lia. }
  assert (MB8 : MB mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(clear; lia) G2); exists 512; reflexivity).
  assert (MSZ8 : MSZ mod 8 = 0).
  { unfold smsz, pg_up. apply Z.mod_divide; [clear; lia|]. exists (((needed n + rz_size n + 4095) / 4096) * 512 + 512). clear; lia. }
  assert (ESH : shad (MB + MSZ) = shad MB + MSZ / 8) by (apply shad_add8'; assumption).
  assert (RSP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - N5 N6 N4; lia).
  eapply evt_cut.
  { unfold mad_eff.
    apply (secdealloc_A2_spec ra (Z_to_bv 64 SP) gp t0' t1' t2' s0 s1 a4' a5' a6'
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc mA MB MSZ (needed n + rz_size n) (Z.of_nat k) PAB 0x4000 (Z.of_nat NS)
             (s_mb lst) TCX T lo ws muw mudw); rewrite ?RSP.
    all: try assumption.
    - split; [exact G2|]. split; [clear - Hbig Hn1; lia|].
      unfold smsz, pg_up. apply Z.mod_divide; [clear; lia|]. exists (((needed n + rz_size n + 4095) / 4096) + 1). clear; lia.
    - unfold gobj. clear - G1 G3 G4 G5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold gobj. clear - PA1 PA3 PA4 PA5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold gobj. clear - Y1 Y3 Y4 Y5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold gobj. clear - X1 X3 X4 X5 HLk. unfold img_hull_lo, img_hull_hi, SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - clear - LG1 LG3 LG4 LG5 HLk Lbig Ln1. unfold SEGTOP_A, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
    - unfold sapart. clear - AP23. lia.
    - unfold sapart. clear - AP12. lia.
    - unfold sapart. clear - ALT Lbig Ln1. lia.
    - clear - Hkl SW1 Hwsl. unfold SEC_MAX in *. lia.
    - clear - HSB HLk. destruct HSB as (? & _ & ? & _). unfold kHighShadowEnd in *. lia.
    - clear - N5. lia.
    - clear - N6. lia. }
  intros ms2 P2.
  destruct P2 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & m2 & -> & MU2 & WM2 & MI2 & UF2 & ST2 & K2).
  rewrite RSP in MU2, ST2.
  apply evt_done.
  set (W0 := qcbrec_sec_W T SP ++ [(shad MB, shad MB + MSZ / 8); (SP - 96, SP); (SP - 32, SP);
                (i_sec_mutex, i_sec_mutex + 4); (i_sec_nres + 8, i_sec_nres + 16); (i_sec_sorted, i_sec_sorted + 40);
                (PAB + 8 * Z.of_nat k, PAB + 8 * Z.of_nat k + 8); (i_gstat_alloc, i_gstat_alloc + 16)] ++ sd_W3 SP MB MSZ T).
  apply (dg_fin W0 lst ws m2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 muw mudw Hlst Hwsl Hwsf); [| exact (wmono_trans _ _ _ _ WM1 WM2) | | exact K2 | exact MI2 | exact UF2 | exact ST2].
  - apply (munch_trans (W0 ++ [(s_mb lst + 24, s_mb lst + 32)]) m mA m2).
    + apply (munch_weaken (qcbrec_sec_W T SP ++ sd_W SP MB MSZ PAB (Z.of_nat k) (s_mb lst)) _ m mA); [|exact MU1]. intros x Hx. refine (outside_incl _ _ x _ Hx).
      intros iv Hiv. subst W0. unfold qcbrec_sec_W, sd_W, sd_W1, sd_W3 in *. cbn [app In] in Hiv |- *. clear - Hiv.
      repeat (destruct Hiv as [Hiv|Hiv]; [subst iv; repeat (first [left; reflexivity | right]) |]). destruct Hiv.
    + apply (munch_weaken (sd_W3 SP MB MSZ T) _ mA m2); [|exact MU2]. intros x Hx. refine (outside_incl _ _ x _ Hx).
      intros iv Hiv. subst W0. unfold qcbrec_sec_W, sd_W, sd_W1, sd_W3 in *. cbn [app In] in Hiv |- *. clear - Hiv.
      repeat (destruct Hiv as [Hiv|Hiv]; [subst iv; repeat (first [left; reflexivity | right]) |]). destruct Hiv.
  - unfold W0, qcbrec_sec_W, sd_W3. cbn [app].
    repeat apply Forall_cons; try apply Forall_nil.
    + left. exists (i_sec_mutex, i_sec_mutex + 4). split; [left; reflexivity | cbn; clear; lia].
    + right; left. exists (T + 2768, T + 3168). split; [left; reflexivity | cbn; clear; lia].
    + do 9 right. left. cbn. clear - N5; lia.
    + do 8 right. left. exists k, s. split; [left; reflexivity|]. split; [exact Hk|]. cbn [fst snd]. rewrite ESH. clear; lia.
    + do 9 right. left. cbn. clear - N5; lia.
    + do 9 right. left. cbn. clear - N5; lia.
    + left. exists (i_sec_mutex, i_sec_mutex + 4). split; [left; reflexivity | cbn; clear; lia].
    + left. exists (i_sec_nres + 8, i_sec_nres + 16). split; [right; left; reflexivity | cbn; clear; lia].
    + left. exists (i_sec_sorted, i_sec_sorted + 40). split; [right; right; left; reflexivity | cbn; clear; lia].
    + do 10 right. cbn. clear - Hkl SW1. unfold SEC_MAX in *. lia.
    + left. exists (i_gstat_alloc, i_gstat_alloc + 16). split; [right; right; right; left; reflexivity | cbn; clear; lia].
    +
      do 8 right. left. exists k, s. split; [left; reflexivity|]. split; [exact Hk|]. cbn [fst snd].
      assert (SH0 : 0 <= shad MB) by (unfold shad, SHB; pose proof (Z.div_pos MB 8 ltac:(clear - G1; lia) ltac:(clear; lia)); lia).
      pose proof (pbeg_facts (shad MB) SH0) as (PBF & _).
      pose proof (pend_facts (shad (MB + MSZ)) ltac:(rewrite ESH; pose proof (Z.div_pos MSZ 8 ltac:(clear - Hbig Hn1; lia) ltac:(clear; lia)); lia)) as (PEF & _).
      clear - PBF PEF; lia.
    + do 9 right. left. cbn. clear - N5; lia.
    + right; left. exists (T + 2768, T + 3168). split; [left; reflexivity | cbn; clear; lia].
Qed.

(** the munmap's return, then the return to the caller (uod_B_spec), keeping ARTc at recs Σ k *)
Lemma dg_ret : forall ms0, dg_svc_mun ms0 -> evt asegs dg_post (nretA ms0 (mun_eff s)).
Proof.
  intros ms0 (t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & m' & -> & HA' & MI' & UF' & ST' & KP).
  pose proof (an_map Σ k s HG Hk) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & G1 & G4 & G6 & G7 & G8).
  assert (RSP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - N5 N6 N4; lia).
  pose proof (dg_consts L m' (proj1 HA')) as (_ & MMG' & _).
  eapply evt_mono.
  { unfold mun_eff.
    apply (uod_B_spec ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) t0' t1' t2' a2' a3' a4' a5' a6'
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m' s0 s1 s2 MB MSZ lo); rewrite ?RSP.
    - exact M1. - exact M7. - clear - M2 HLk; lia.
    - unfold hide, img_hull_lo, img_hull_hi. clear - M4; unfold SEGTOP_A in *; lia.
    - exact UF'. - exact MMG'. - exact ST'.
    - clear - HLk G1 G8 G4. unfold kHighShadowEnd, K_HIGH_SHADOW_hi, SHB in *. lia.
    - clear - N5; lia. - clear - N6; lia. - exact MI'. }
  intros ms (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & m'' & -> & MU & WB & MI'' & ST'' & _).
  rewrite RSP in MU, ST''.
  exists y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, m''.
  split; [reflexivity|].
  split; [exact (ds_art_nw Σ k s lo SP HG Hk HLk ltac:(clear - N5; lia) ltac:(clear - N6; lia) Hdep HQB m' m'' HA' MU)|].
  split; [exact MI''|]. split; [exact ST''|].
  destruct KP as (W1 & MU1 & WM1 & SAV & CLI & FS1).
  exists (W1 ++ [(MB, MB + MSZ); (SP - 48, SP)]).
  split.
  { apply (munch_trans _ m m' m'').
    - apply (munch_weaken W1 _ m m'); [|exact MU1]. intros x Hx. apply outside_app_inv in Hx. exact (proj1 Hx).
    - apply (munch_weaken [(MB, MB + MSZ); (SP - 48, SP)] _ m' m''); [|exact MU]. intros x Hx.
      apply outside_app_inv in Hx. exact (proj2 Hx). }
  split.
  { intros x Hx Hw. apply (WB x Hx). exact (WM1 x Hw). }
  split.
  { intros a n0 H1 H2. apply dsj_app; [exact (SAV a n0 H1 H2)|]. cbn [disjoint_from]. clear - H1 M2 HLk N5. split; [lia | split; [lia | exact I]]. }
  split.
  { intros x Hx. apply outside_app; [exact (CLI x Hx)|].
    destruct (ds_client_map Σ k s SP x HG Hlive Hk Hq ltac:(clear - HLk N5; lia) Hx) as (X1 & X2).
    cbn [outside]. split; [exact X1|]. split; [|exact I]. clear - X2 HLk N5. lia. }
  apply fsb_miss_pair_app; [exact FS1|].
  pose proof HG as (LOx & _ & SWx & _). destruct SWx as (_ & _ & _ & SFx & _).
  pose proof (proj1 (Forall_forall _ _) SFx s (nth_error_In _ _ Hk)) as (_ & GBx & _ & AFx & _).
  apply (fsb_grant_k' L LOx MB MSZ); [exact GBx | unfold apart, kFakeStackSize in *; lia | lia | lia |].
  apply (fsb_stack L LOx); [clear - HLk N5; lia|]. exact (fsb_miss_pair_nil _).
Qed.

(** the munmap node's two budget premises, from budget_wf (pot_ok: MEMK * (A_bytes + rt_pot) + credit <= CREDIT0) *)
Lemma dg_budget : budget_wf Σ -> A_bytes (aw Σ) <= CREDIT0 /\ A_bytes (aw Σ) + rt_eager Σ <= EAGER_MAX.
Proof.
  intros (B1 & B2 & B3 & B4).
  pose proof HG as (_ & HR & HSW & _).
  pose proof (rt_eager_le_pot Σ B4) as E1. pose proof (rt_eager_nonneg Σ HR HSW) as E2.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA_mm.A_bytes_nonneg _ B2) as E3.
  unfold pot_ok, MEMK in B3.
  assert (E4 : 0 <= MCOST_PRIM * Z.of_nat (length (live Σ))) by (unfold MCOST_PRIM; lia).
  clear - B1 B3 E1 E2 E3 E4. unfold EAGER_MAX, CREDIT0 in *. lia.
Qed.

(** the whole release, from the call to the return, at the cps level (the two kernel nodes: madvise, munmap) *)
Theorem dg_release : munmap_node -> madvise_node -> forall PMc, fdfs_only PMc -> mat_stable PMc -> budget_wf Σ ->
  cps asegs (ASTA RTA Σ PMc (eq dg_ms)) (ASTA RTA (recs Σ k) PMc dg_post).
Proof.
  intros MN AN PMc FDO MST HB.
  pose proof HG as (HL & HR & HSW & HFW).
  pose proof (dg_budget HB) as (BA1 & BA2).
  pose proof (dk_map Σ HG k s Hk) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9).
  pose proof HSW as (_ & _ & _ & SW4 & _). pose proof (proj1 (Forall_forall _ _) SW4 s (nth_error_In _ _ Hk)) as (_ & (G1 & G2 & _) & _).
  apply (cps_seq asegs _ (ASTA RTA Σ PMc dg_svc_mad)).
  { apply (dl_evt Σ PMc _ _ MST). intros ms0 <-. exact dg_run1. }
  apply (cps_seq asegs _ (ASTA RTA Σ PMc (fun ms => exists ms0, dg_svc_mad ms0 /\ ms = nretA ms0 (mad_eff s)))).
  2:{ apply (cps_seq asegs _ (ASTA RTA Σ PMc dg_svc_mun)).
      - apply (dl_evt Σ PMc _ _ MST). intros ms (ms0 & Hms0 & ->). exact (dg_run2 ms0 Hms0).
      - eapply cps_seq.
        + intros TT cf Hcf HK. pose proof Hcf as (_ & _ & (HAM & _) & _). cbn [ARTM RTA] in HAM.
          apply (MN Σ (recs Σ k) PMc dg_svc_mun (fun ms => exists ms0, dg_svc_mun ms0 /\ ms = nretA ms0 (mun_eff s))
                   (s_mb s) (smsz (s_n s)) FDO MST eq_refl eq_refl);
            [| | | exact HL | exact BA1 | exact BA2 | exact M8 | | clear - M1; lia | exact G2 | exact M2 | | exact Hcf | exact HK].
          * change (In (secmap s) (map secmap (rev (sec Σ)))). apply in_map. apply (proj1 (in_rev _ _)). exact (nth_error_In _ _ Hk).
          * exact (ds_perm Σ k s (cfg_model cf) Hk HG HAM).
          * pose proof (secsum_recs Σ k s Hk) as E. unfold rt_eager. change (secsum Σ) with (fold_right (fun s0 acc => smsz (s_n s0) + acc) 0 (sec Σ)) in E.
            change (fold_right (fun s0 acc => smsz (s_n s0) + acc) 0 (sec (recs Σ k))) with (secsum (recs Σ k)).
            change (sum_cls (fun c => r_muser (pr (recs Σ k) c) + r_mfa (pr (recs Σ k) c)) 31) with (sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31).
            change (sec_nres (recs Σ k)) with (sec_nres Σ). rewrite E. clear; lia.
          * unfold smsz, pg_up. apply Z.mod_divide; [clear; lia|]. exists (((needed (s_n s) + rz_size (s_n s) + 4095) / 4096) + 1). clear; lia.
          * intros ms Hms. pose proof Hms as (t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & m' & -> & _).
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            exists (MSsvc (uod_regs ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) t0' t1' t2' (s_mb s) (smsz (s_n s)) a2' a3' a4' a5' a6'
                      s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 sec_munmap_ecall) (Z_to_bv 64 215) fc None m' (seg_rom asegs)).
            split; [exact Hms | reflexivity].
        + apply (dl_evt (recs Σ k) PMc _ _ MST). intros ms (ms0 & Hms0 & ->). exact (dg_ret ms0 Hms0). }
  pose proof (ds_mad_geo Σ k s HG Hk) as (R1 & R2 & R3 & R5 & R6).
  apply (AN Σ PMc dg_svc_mad (fun ms => exists ms0, dg_svc_mad ms0 /\ ms = nretA ms0 (mad_eff s))
           (pbeg (shad (s_mb s))) (pend (shad (s_mb s + smsz (s_n s)))) FDO MST HL R1 R2 R3 R5 R6).
  intros ms Hms. pose proof Hms as (t0' & t1' & t2' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & mA & ws & lst & muw & mudw & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  eexists. split; [exact Hms | reflexivity].
Qed.

(**                                (free_pass_stmt): the release in FREE's model class (vmkeep_stable;             's
    K copies of the munmap and madvise nodes).  The proof is dg_release's, word for word. *)
Theorem dg_releaseK : munmap_nodeK -> madvise_nodeK -> forall PMc, vmkeep_stable PMc -> mat_stable PMc -> budget_wf Σ ->
  cps asegs (ASTA RTA Σ PMc (eq dg_ms)) (ASTA RTA (recs Σ k) PMc dg_post).
Proof.
  intros MN AN PMc FDO MST HB.
  pose proof HG as (HL & HR & HSW & HFW).
  pose proof (dg_budget HB) as (BA1 & BA2).
  pose proof (dk_map Σ HG k s Hk) as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9).
  pose proof HSW as (_ & _ & _ & SW4 & _). pose proof (proj1 (Forall_forall _ _) SW4 s (nth_error_In _ _ Hk)) as (_ & (G1 & G2 & _) & _).
  apply (cps_seq asegs _ (ASTA RTA Σ PMc dg_svc_mad)).
  { apply (dl_evt Σ PMc _ _ MST). intros ms0 <-. exact dg_run1. }
  apply (cps_seq asegs _ (ASTA RTA Σ PMc (fun ms => exists ms0, dg_svc_mad ms0 /\ ms = nretA ms0 (mad_eff s)))).
  2:{ apply (cps_seq asegs _ (ASTA RTA Σ PMc dg_svc_mun)).
      - apply (dl_evt Σ PMc _ _ MST). intros ms (ms0 & Hms0 & ->). exact (dg_run2 ms0 Hms0).
      - eapply cps_seq.
        + intros TT cf Hcf HK. pose proof Hcf as (_ & _ & (HAM & _) & _). cbn [ARTM RTA] in HAM.
          apply (MN Σ (recs Σ k) PMc dg_svc_mun (fun ms => exists ms0, dg_svc_mun ms0 /\ ms = nretA ms0 (mun_eff s))
                   (s_mb s) (smsz (s_n s)) FDO MST eq_refl eq_refl);
            [| | | exact HL | exact BA1 | exact BA2 | exact M8 | | clear - M1; lia | exact G2 | exact M2 | | exact Hcf | exact HK].
          * change (In (secmap s) (map secmap (rev (sec Σ)))). apply in_map. apply (proj1 (in_rev _ _)). exact (nth_error_In _ _ Hk).
          * exact (ds_perm Σ k s (cfg_model cf) Hk HG HAM).
          * pose proof (secsum_recs Σ k s Hk) as E. unfold rt_eager. change (secsum Σ) with (fold_right (fun s0 acc => smsz (s_n s0) + acc) 0 (sec Σ)) in E.
            change (fold_right (fun s0 acc => smsz (s_n s0) + acc) 0 (sec (recs Σ k))) with (secsum (recs Σ k)).
            change (sum_cls (fun c => r_muser (pr (recs Σ k) c) + r_mfa (pr (recs Σ k) c)) 31) with (sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31).
            change (sec_nres (recs Σ k)) with (sec_nres Σ). rewrite E. clear; lia.
          * unfold smsz, pg_up. apply Z.mod_divide; [clear; lia|]. exists (((needed (s_n s) + rz_size (s_n s) + 4095) / 4096) + 1). clear; lia.
          * intros ms Hms. pose proof Hms as (t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & m' & -> & _).
            split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
            exists (MSsvc (uod_regs ra (Z_to_bv 64 SP) gp (Z_to_bv 64 tpA) t0' t1' t2' (s_mb s) (smsz (s_n s)) a2' a3' a4' a5' a6'
                      s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 sec_munmap_ecall) (Z_to_bv 64 215) fc None m' (seg_rom asegs)).
            split; [exact Hms | reflexivity].
        + apply (dl_evt (recs Σ k) PMc _ _ MST). intros ms (ms0 & Hms0 & ->). exact (dg_ret ms0 Hms0). }
  pose proof (ds_mad_geo Σ k s HG Hk) as (R1 & R2 & R3 & R5 & R6).
  apply (AN Σ PMc dg_svc_mad (fun ms => exists ms0, dg_svc_mad ms0 /\ ms = nretA ms0 (mad_eff s))
           (pbeg (shad (s_mb s))) (pend (shad (s_mb s + smsz (s_n s)))) FDO MST HL R1 R2 R3 R5 R6).
  intros ms Hms. pose proof Hms as (t0' & t1' & t2' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & mA & ws & lst & muw & mudw & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  eexists. split; [exact Hms | reflexivity].
Qed.
End Gen.
