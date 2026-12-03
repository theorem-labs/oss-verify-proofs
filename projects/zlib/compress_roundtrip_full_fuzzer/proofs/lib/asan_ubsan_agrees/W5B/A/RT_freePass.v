(*                              B twin (PURE): from                     md5           *)
(* w5b-carry (          ): A/RT_freePass.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,            (          /         free_pass_stmt is mine).  NEW.
   The PASS-THROUGH case of a secondary free (            's RT_freeFin.free_pass_stmt): ASan's Put (       ) does not
   enqueue a chunk larger than max_size (QMAX_G = 2^28); it calls QuarantineCallback::Recycle (       ) at once, which
   releases the chunk (            's RT_dsec_gen.dg_releaseK); Put then returns (or drains, drain_stmt_p) and free
   returns.  A. ART at the call, minus chunk k (pass_ARTk); B. Deallocate's front to the call (pass_run);
   C. free's whole front (pass_front); D. rt_wf after the release (rt_wf_recs_pass); E. free's tail (pass_tail);
   F. the cps proof (free_pass).  Tactic sources: the submission-5 texts of RT_freeSA / SA2 / SA3 / RT_drain_led
   (git 7b3bb78740b),             's RT_freeH.fin_from_enq and R_qpass. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_thread.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_leaves.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_poison.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_setshadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_glue_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_sec_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_tlsgetaddr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_intalloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_quar_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qput.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qenqueue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_free.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_prim_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_trans.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_geo0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_refill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_deallocate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_asan_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_unwind.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_facts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_malpre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeSL3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sites.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeFin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbgeo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_fsbrun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_free_fsb2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_geo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_led.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_art.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec_gen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qcbrec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_qpass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** A. The runtime state at Put's pass-through call: every rep but chunk k's own (ARTc_k) and chunk k's header facts
    (schunk_core) of the quarantined state free_s Σ k s D'.  RT_freeSA.segA_ART_s's tactic text (submission-5) with the
    poisoned-shadow premise dropped (Put's pass branch skips PreQuarantine) and chunk k's schunk split off. *)
Local Ltac cell_of H :=
  let rec go X := first [ exact X | match type of X with _ /\ _ => let A := fresh in let B := fresh in
                                     destruct X as [A B]; first [exact A | go B] end ] in
  let X := fresh in pose proof H as X; hnf in X; go X.

Section PassARTk.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).
#[local] Notation n := (s_n s).
#[local] Notation M := (s_mb s + 6128).
#[local] Notation W := (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp).
#[local] Notation TZ := [(l_T (lay Σ) + 2824, l_T (lay Σ) + 2840)].

Theorem pass_ARTk : forall (m' : mem) (D' : depot), munch W m m' -> wmono asegs m m' -> qhdr3 m' M n ->
  depot_rep D' (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB m' -> depot_ok D' DNB SSB (l_ACEIL L) -> dep_inv D' ->
  hash_of (d_hs D') 1 = hash_of (d_hs (dep Σ)) 1 ->
  ARTc_k (free_s Σ k s D') k m' /\ schunk_core k (mkSec (s_mb s) (s_n s) true) m'.
Proof using HA Hk Hq Hsp.
  intros m' D' MU WM HQ DR Dok Dinv Dh.
  pose proof (geo_of_ART Σ m HA) as HG.
  pose proof (ss_geo Σ m k s HA Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  pose proof (kv_reg Σ W [] HG (ris_of_whole SB W [] (ss_ris Σ m k s usp HA Hk Hsp))
                (fun c0 a k' Hc0 _ => ss_fa Σ m k s usp HA Hk Hsp c0 a k' Hc0)
                (fun c0 a k' Hc0 _ => ss_shad_reg Σ m k s usp HA Hk Hsp c0 a k' Hc0)) as KR.
  pose proof (kv_pchunk Σ W [] HG (ss_slot Σ m k s usp HA Hk Hsp) (ss_shad_slot Σ m k s usp HA Hk Hsp)) as KP.
  pose proof (kv_schunk Σ W [k] HG (ss_shad_app Σ m k s usp HA Hk Hsp) (ss_secmap Σ m k s usp HA Hk Hsp)) as KS.
  destruct (ART_chunk Σ m HA) as [P Sc].
  split.
  - split; [exact (ss_consts Σ m k s usp HA Hk Hsp m' MU WM)|].
    split; [intros c' Hc'; exact (reg_rep_transport W _ c' _ m m' (ART_prim Σ m HA c' Hc') MU WM (KR c' Hc' ltac:(intros [])))|].
    split; [intros c' Hc'; exact (pclass_rep_transport W _ c' _ _ m m' (ART_cache Σ m HA c' Hc') MU WM
                                    (kv_pclass Σ W TZ (ss_Tz Σ m k s usp HA Hk Hsp) c' Hc' ltac:(cbn; split; [unfold pc_addr; lia | exact I])))|].
    split.
    { split.
      + intros c' i' st Hc' Hn'. exact (pchunk_transport W _ c' i' st m m' (P c' i' st Hc' Hn') MU WM (KP c' i' st Hc' Hn' (fun X => X))).
      + intros k' t Hk' Hne. destruct (fs_nth Σ k s Hk k' t Hk') as [(E & _)|(_ & Hk0)]; [exfalso; exact (Hne E)|].
        exact (schunk_transport W k' t m m' (Sc k' t Hk0) MU WM (KS k' t Hk0 ltac:(intros [E|[]]; exact (Hne (eq_sym E))))). }
    split; [exact (sec_rep_fs Σ k s D' m' Hk (sec_rep_transport W Σ m m' (ART_sec Σ m HA) MU WM
                    (kv_sec Σ W IZ_A HG (ss_img Σ m k s usp HA Hk Hsp) (ss_grant Σ m k s usp HA Hk Hsp)
                       ltac:(apply dsjb_all'; vm_compute; reflexivity))))|].
    split; [exact (quar_rep_transport W Σ m m' (ART_quar Σ m HA) MU WM
                    (kv_quar Σ W [] TZ IZ_A HG (ss_img Σ m k s usp HA Hk Hsp) (ss_Tz Σ m k s usp HA Hk Hsp)
                       (ss_slot Σ m k s usp HA Hk Hsp) ltac:(cbn; split; [unfold qcacheT; lia | exact I])
                       ltac:(apply dsjb_all'; vm_compute; reflexivity) ltac:(intros i' Hi' [])
                       ltac:(pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & (_ & _ & HBt & _) & _); exact HBt)))|].
    split; [unfold dep_rep; rewrite Dh; exact DR|].
    split; [exact (fs_rep_transport W Σ m m' (ART_fs Σ m HA) MU WM
                    (kv_fs Σ W [k] TZ IZ_A HG (ss_img Σ m k s usp HA Hk Hsp) (ss_Tz Σ m k s usp HA Hk Hsp)
                       (ss_grant Σ m k s usp HA Hk Hsp) (ss_shad_app Σ m k s usp HA Hk Hsp)
                       ltac:(apply dsjb_all'; vm_compute; reflexivity) ltac:(cbn; split; [lia | exact I])))|].
    split; [exact (ia_rep_transport W Σ m m' (ART_ia Σ m HA) MU WM
                    (kv_ia W IZ_A (ss_img Σ m k s usp HA Hk Hsp) ltac:(apply dsjb_all'; vm_compute; reflexivity)))|].
    split; [exact (shadow_rep_transport W _ m m' (ART_shadow Σ m HA) MU WM (kv_shadow Σ W [k] HG (ss_shad_app Σ m k s usp HA Hk Hsp)))|].
    exact (vis_rep_wmono _ m m' (ART_vis Σ m HA) WM).
  - pose proof (Sc k s Hk) as X. unfold schunk in X.
    replace (s_mb s + 4096 + 2032) with M in X by lia.
    destruct X as (X1 & X2 & X3 & X4 & X5 & _).
    unfold schunk_core. cbn [s_mb s_n].
    replace (s_mb s + 4096 + 2032) with M by lia.
    split; [apply (rw_cells_transport asegs W m m' _ _ X1 MU WM); cbn [cells_size csize Nat.add Z.of_nat];
            apply (ss_map_lo Σ m k s usp HA Hk Hsp); lia|].
    split; [exact (wr_at_wmono m m' _ _ X2 WM)|].
    split; [apply (lch_transport W m m' _ _ X3 MU WM); apply (ss_map_lo Σ m k s usp HA Hk Hsp); lia|].
    split; [exact HQ|].
    apply (ss_stk_wmono m m' _ _ X5 WM); unfold img_hull_hi, SHB in *; lia.
Qed.

End PassARTk.

(** ** B. Deallocate's front up to Put's pass-through call of Recycle (deallocate_entry -> qcbrec_entry): the
    submission-5 tactic text of RT_freeSA2.segA_run_s / RT_freeSA3.segA_run_sL (dealloc_p1, qchunk), both shadow
    placements in one proof, then             's qput_pass_spec in place of qput_A_spec (no poisoning: the chunk's
    shadow is not read), then pass_ARTk. *)
Definition pass_run_post (Σ : rtsA) (k : nat) (s : secst) (usp lo : Z) (tr : list Z) (gp s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms => exists (t0' t1' t2' a2' a3' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms = MS (mkR (Z_to_bv 64 0x3a294) (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0' t1' t2' (Z_to_bv 64 QUAR)
                 (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 (usp + -2208)) (Z_to_bv 64 (s_mb s + 6128)) a2' a3'
                 (Z_to_bv 64 (s_mb s + 6128)) a5' a6' a7'
                 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) (Z_to_bv 64 0x100000)
                 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 qpass_recycle_entry) fc None m' (seg_rom asegs)
    /\ ARTc_k (free_s Σ k s (fst (depot_put (dep Σ) tr))) k m'
    /\ schunk_core k (mkSec (s_mb s) (s_n s) true) m'
    /\ mem_inv asegs m' /\ wmono asegs m m'
    /\ munch (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp) m m'
    /\ stk asegs m' lo (usp + -2208)
    /\ qput_frame m' (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) (Z_to_bv 64 usp)
         (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128))
         (Z_to_bv 64 (usp + -81)) s6.

Section PassRun.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp lo : Z) (tr : list Z) (tb : list word).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis HnP : QMAX_G < s_n s.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
Hypothesis Husp : usp + 16 <= USTACK_TOP.
Hypothesis HLO : l_ACEIL (lay Σ) <= lo.
Hypothesis HLO2 : lo + 0x10000 <= usp.
Hypothesis ST : stk asegs m lo (usp + -2128).
Hypothesis MI : mem_inv asegs m.
Hypothesis BC : rw_cells asegs m (usp + -2128) [C8 (Z_to_bv 64 (usp + -2112)); C8 (Z_to_bv 64 (Z.of_nat (length tr)))].
Hypothesis TB : u64arr asegs m (usp + -2112) (wr_trace tr tb).
Hypothesis HTB : length tb = 255%nat.
Hypothesis Htr : In tr T_MAIN /\ (1 <= length tr <= 5)%nat.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation TCX := (l_TCX (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).
#[local] Notation n := (s_n s).
#[local] Notation M := (s_mb s + 6128).
#[local] Notation W := (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp).

(** both placements: the chunk header lies in low memory (         <= M) or above the high shadow *)
Lemma pr_facts : (0x5ff000 <= M \/ kHighShadowEnd < M) /\ M mod 16 = 0 /\ M + 24 <= lo /\ 1 <= n < 2 ^ 32
  /\ M + 16 + ru8 n <= MB + MSZ
  /\ (M + 24 <= T + 2824 \/ T + 2840 <= M) /\ (M + 24 <= TCX + 152 \/ TCX + 160 <= M)
  /\ (M + 24 <= DNB \/ DNB + 2 ^ 20 <= M) /\ (M + 24 <= SSB \/ SSB + 2 ^ 23 <= M) /\ MB + MSZ <= l_ACEIL L
  /\ MB <= M /\ 0 <= ru8 n / 8.
Proof using HA Hk HLO.
  pose proof (ss_geo Σ m k s HA Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & _).
  destruct K10 as [HL|HH].
  - pose proof (srs_facts_L0 Σ m k s lo HA Hk HL HLO) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & _ & F12 & F13 & _).
    refine (conj (or_introl F1) (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj F9 (conj F10
             (conj F12 F13))))))))))).
  - pose proof (srs_facts0 Σ m k s lo HA Hk HH HLO) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & _ & F12 & F13).
    refine (conj (or_intror F1) (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj F9 (conj F10
             (conj F12 F13))))))))))).
Qed.

Lemma pass_run : forall gp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32),
  evt asegs (pass_run_post Σ k s usp lo tr gp s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16))
             (Z_to_bv 64 INST) (Z_to_bv 64 (M + 16)) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 1) a6 a7
             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 deallocate_entry) fc None m (seg_rom asegs)).
Proof using HA Hk Hq HnP Hsp Husp HLO HLO2 ST MI BC TB HTB Htr.
  intros gp t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc.
  pose proof (ss_geo Σ m k s HA Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  pose proof (sa_disj Σ m HA) as (T5 & T4 & D4 & S4 & ATP & ATD & ATS & APD & APS).
  pose proof (sr_tcx Σ m HA) as (XC1 & XC3 & XCP & XC4 & XC5 & XCT).
  pose proof (sr_tr tr Htr) as (TRM & TRL & TRR).
  pose proof pr_facts as (HLH & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F12 & F13).

  destruct (ART_chunk Σ m HA) as [_ CS]. pose proof (CS k s Hk) as X. unfold schunk in X.
  replace (s_mb s + 4096 + 2032) with M in X by lia. replace (s_mb s + 4096 + 2048) with (M + 16) in X by lia.
  destruct X as (SX1 & WrS & LCH & HDR & STSH & SX6 & SHU & SX8). rewrite Hq in HDR, SHU.
  destruct HDR as (b1 & ctx & Hb1 & HD). clear CS.

  pose proof (ART_consts Σ m HA) as CR0.
  pose proof CR0 as (IC & MMG & TC & M2S & PS & SC & CC & ICR).
  assert (ISTK : stk asegs m (T + 2768) (T + 3168)) by (pose proof (dg_consts L m CR0) as (_ & _ & _ & _ & X & _); exact X).
  assert (IMFH : rw_cells asegs m (g_MFHooks + 8) [C8 (Z_to_bv 64 0)]) by (cell_of ICR).
  clear ICR.

  pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & _ & _ & _ & DOK & DN & DT & DINV & _).
  pose proof (ART_dep Σ m HA) as DREP. unfold dep_rep in DREP.

  destruct (fl_CB_of_wr m MB MSZ (M + 16) 8 WrS ltac:(lia) ltac:(cbn; lia)) as (uw & UW).
  destruct (fl_two_c8 m (T + 2824) ltac:(destruct (stk_split asegs m (T + 2768) (T + 2824) (T + 3168) ISTK ltac:(lia)) as [_ X];
                                          destruct (stk_split asegs m (T + 2824) (T + 2840) (T + 3168) X ltac:(lia)) as [X' _];
                                          replace (T + 2824 + 16) with (T + 2840) by lia; exact X')) as (fr & fd & STS).
  pose proof (bv_unsigned_in_range 8 b1) as Rb1. unfold bv_modulus in Rb1. change (2 ^ Z.of_N 8) with 256 in Rb1.
  assert (Eb : Z_to_bv 8 (bv_unsigned b1) = b1) by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; apply Z.mod_small; exact Rb1).
  rewrite <- Eb in HD. clear Eb.
  assert (RSP : 0 <= usp + -2128 < 2 ^ 64) by (unfold USTACK_TOP in *; lia).
  assert (HMS : SEGTOP_A <= M) by (clear - HLH; destruct HLH; unfold SEGTOP_A, kHighShadowEnd in *; lia).

  eapply evt_cut.
  { destruct HLH as [HL1|HH1].
    - apply (dealloc_p1_spec_L (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) a6 a7
               (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               M n (bv_unsigned b1) (usp + -2128) TCX T lo ctx fr fd uw).
      1: exact HL1. 1: exact F2. 1: exact F3. 1: exact F4. 1: exact Rb1. 1: exact Hb1. 1: exact HD. 1: exact UW. 1: exact IMFH. 1: exact TC.
      1: exact XC1. 1: clear - XC3 HLO; lia. 1: exact K24. 1: clear - T5; unfold SEGTOP_A in *; lia. 1: clear - K25 HLO; lia. 1: exact STS.
      1: exact F6. 1: exact F7. 1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; exact ST. 1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; clear - HLO2; lia.
      1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; clear - Husp; unfold USTACK_TOP in *; lia. 1: exact MI.
    - apply (dealloc_p1_spec (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) a6 a7
               (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               M n (bv_unsigned b1) (usp + -2128) TCX T lo ctx fr fd uw).
      1: exact HH1. 1: exact F2. 1: exact F3. 1: exact F4. 1: exact Rb1. 1: exact Hb1. 1: exact HD. 1: exact UW. 1: exact IMFH. 1: exact TC.
      1: exact XC1. 1: clear - XC3 HLO; lia. 1: exact K24. 1: clear - T5; unfold SEGTOP_A in *; lia. 1: clear - K25 HLO; lia. 1: exact STS.
      1: exact F6. 1: exact F7. 1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; exact ST. 1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; clear - HLO2; lia.
      1: rewrite (unsigned_lit (usp + -2128)) by exact RSP; clear - Husp; unfold USTACK_TOP in *; lia. 1: exact MI. }
  intros ms2 P2.
  destruct P2 as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & fr' & fd' & m2 & -> & MU2 & WM2 & MI2 & HD2 & UW2 & STS2 & ST2).
  rewrite (unsigned_lit (usp + -2128)) in MU2, ST2 by exact RSP.
  assert (MW2 : munch W m m2).
  { lazymatch type of MU2 with munch ?W2 _ _ => apply (munch_weaken W2 _ m m2); [unfold W_A1; clear - Hsp; solve_sub_fp | exact MU2] end. }
  pose proof (ss_consts Σ m k s usp HA Hk Hsp m2 MW2 WM2) as CR2.
  destruct CR2 as (_ & _ & TC2 & _ & _ & _ & _ & ICR2).
  assert (J31 : rw_cells asegs m2 T [C8 (Z_to_bv 64 TCX)]) by (cell_of ICR2).
  assert (J33 : rw_cells asegs m2 (TCX + 8) [C4 (Z_to_bv 64 0)]) by (cell_of ICR2).
  clear ICR2.
  lazymatch type of MU2 with munch ?W2 _ _ =>
    apply (rw_cells_transport asegs W2 m m2 _ _) in BC; [| exact MU2 | exact WM2 |];
    [| cbn [disjoint_from cells_size csize Nat.add]; clear - F3 K25 HLO HLO2 Hsp; repeat split; try exact I; lia];
    apply (u64arr_transport asegs W2 m m2 _ _) in TB; [| exact MU2 | exact WM2 |];
    [| rewrite wr_trace_length by (rewrite HTB; clear - TRL; lia); rewrite HTB; cbn [disjoint_from]; clear - F3 K25 HLO HLO2 Hsp;
       repeat split; try exact I; lia] end.
  lazymatch type of MU2 with munch ?W2 _ _ => apply (dep_rep_transport W2 L (dep Σ) m m2) in DREP; [| exact DOK | exact MU2 | exact WM2 |] end.
  2:{ split; [|split].
      - unfold dsjl. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd disjoint_from]; repeat split; try exact I;
          first [ (left; clear - HMS; unfold SEGTOP_A in *; lia) | (clear - T5 K24; unfold SEGTOP_A in *; lia)
                | (left; clear - Hsp K32 HLO; unfold SEGTOP_A, SHB in *; lia) ].
      - cbn [disjoint_from]. repeat split; try exact I; [clear - F8; lia | clear - ATD; lia | clear - K28 Hsp; lia].
      - cbn [disjoint_from]. repeat split; try exact I; [clear - F9; lia | clear - ATS; lia | clear - K31 Hsp; lia]. }
  rewrite wr_trace_split in TB. replace (usp + -2112) with (usp + -2128 + 16) in BC, TB by lia.
  rewrite <- (length_map (Z_to_bv 64) tr) in BC.

  eapply evt_cut.
  { pose proof pr_facts as (HLH' & _). destruct HLH' as [HL1|HH1].
    - apply (qchunk_spec_L (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp u0 u1 u2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) u3 u4 u5 u6
               (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 u7 u8 u9 u10 F fc m2
               M n (bv_unsigned b1) (usp + -2128) TCX T lo ctx (Z_to_bv 64 18446744069414584320) (dep Σ)
               (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB (map (Z_to_bv 64) tr) (skipn (length tr) tb));
        try assumption; rewrite ?(unsigned_lit (usp + -2128)) by exact RSP.
      all: try exact ST2.
      all: try (clear - F3 K25 HLO; lia).
      all: try (clear - XC3 HLO; lia).
      all: try (clear - T5; unfold SEGTOP_A in *; lia).
      all: try (clear - HLO2; lia). all: try (clear - Husp; unfold USTACK_TOP in *; lia).
      all: try (rewrite length_map; clear - TRL; lia).
      all: try (rewrite <- wr_trace_split, wr_trace_length by (rewrite HTB; clear - TRL; lia); exact HTB).
      all: try (exact (depot_ok_mono _ _ _ _ _ DOK HLO)).
      all: try (rewrite length_map; clear - DT TRL; lia).
      (* ASan 1.4 depot (              ): DEP_BK is every bucket *)
      all: try (exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_bk.in_BK_ALL_bkt _)).
    - apply (qchunk_spec (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp u0 u1 u2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16)) u3 u4 u5 u6
               (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 u7 u8 u9 u10 F fc m2
               M n (bv_unsigned b1) (usp + -2128) TCX T lo ctx (Z_to_bv 64 18446744069414584320) (dep Σ)
               (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB (map (Z_to_bv 64) tr) (skipn (length tr) tb));
        try assumption; rewrite ?(unsigned_lit (usp + -2128)) by exact RSP.
      all: try exact ST2.
      all: try (clear - F3 K25 HLO; lia).
      all: try (clear - XC3 HLO; lia).
      all: try (clear - T5; unfold SEGTOP_A in *; lia).
      all: try (clear - HLO2; lia). all: try (clear - Husp; unfold USTACK_TOP in *; lia).
      all: try (rewrite length_map; clear - TRL; lia).
      all: try (rewrite <- wr_trace_split, wr_trace_length by (rewrite HTB; clear - TRL; lia); exact HTB).
      all: try (exact (depot_ok_mono _ _ _ _ _ DOK HLO)).
      all: try (rewrite length_map; clear - DT TRL; lia).
      all: try (exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_depot_bk.in_BK_ALL_bkt _)). }
  intros ms3 P3.
  destruct P3 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & m3 & -> & MU3 & WM3 & MI3 & W16 & REP3 & TB3 & ST3).
  rewrite (unsigned_lit (usp + -2128)) in MU3, ST3 by exact RSP.
  assert (MW3 : munch W m m3).
  { apply (munch_trans _ m m2 m3 MW2).
    lazymatch type of MU3 with munch ?W3 _ _ => apply (munch_weaken W3 _ m2 m3); [unfold W_A1; clear - Hsp; solve_sub_fp | exact MU3] end. }
  pose proof (wmono_trans asegs _ _ _ WM2 WM3) as WM23.
  pose proof (ss_consts Σ m k s usp HA Hk Hsp m3 MW3 WM23) as CR3.
  pose proof (dg_consts L m3 CR3) as (IC3 & _).
  destruct IC3 as (SBC & _).
  apply (proj1 (rwc_app asegs m3 i_spacebeg [C8 (Z_to_bv 64 SB)] [C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))])) in SBC.
  destruct SBC as (SBC & _).
  destruct CR3 as (_ & _ & _ & _ & _ & _ & _ & ICR3).
  assert (QMC : rw_cells asegs m3 i_q_max [C8 (Z_to_bv 64 0x10000000); C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)])
    by (cell_of ICR3).
  clear ICR3.
  apply (proj1 (rwc_app asegs m3 i_q_max [C8 (Z_to_bv 64 0x10000000)] [C8 (Z_to_bv 64 0xE666661); C8 (Z_to_bv 64 0x100000)])) in QMC.
  destruct QMC as (QM & QMC). cbn [cells_size csize Nat.add] in QMC.
  apply (proj1 (rwc_app asegs m3 _ [C8 (Z_to_bv 64 0xE666661)] [C8 (Z_to_bv 64 0x100000)])) in QMC.
  destruct QMC as (_ & QC). cbn [cells_size csize Nat.add] in QC.

  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (rw_cells_transport asegs W3 m2 m3 _ _) in HD2; [| exact MU3 | exact WM3 |];
    [| cbn [disjoint_from cells_size csize Nat.add];
       repeat split; try exact I;
       first [ (left; clear; lia) | (right; clear - HMS; unfold SEGTOP_A in *; lia) | (clear - F8; lia) | (clear - F9; lia)
             | (left; clear - F3 HLO HLO2 Hsp; lia) ] ] end.

  assert (RSP2 : bv_unsigned (Z_to_bv 64 (usp + -2128)) = usp + -2128) by (apply unsigned_lit; exact RSP).
  eapply evt_mono.
  { apply (qput_pass_spec (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) v0 v1 v2 (Z_to_bv 64 usp) (Z_to_bv 64 (M + 16))
             v3 v4 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 (usp + -81)) s6 s7 s8 s9 s10 s11 v5 v6 v7 v8 F fc m3
             (T + 80) (T + 208) (usp + -2128) M n SB lo); rewrite ?RSP2.
    - clear - K7 K8 K16 K17 K33 F4. unfold SHB in *. lia.
    - clear - HnP F4. unfold QMAX_G in *. lia.
    - clear - K1 K5. lia.
    - clear - K4 K6 K33. lia.
    - clear - K11 K5 K6 F5 K17 F4. destruct K11 as [X|X]; [left | right]; lia.
    - exact SBC.
    - exact QM.
    - exact QC.
    - exact ST3.
    - clear - HLO2; lia.
    - clear - HLO K32. unfold SHB in *. lia.
    - exact MI3. }
  intros ms P4.
  destruct P4 as (w0 & w1 & w2 & w3 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & m4 & -> & MU4 & WM4 & MI4 & FR4 & ST4).
  rewrite RSP2 in MU4, ST4, FR4.
  assert (MW4 : munch W m m4).
  { apply (munch_trans _ m m3 m4 MW3).
    apply (munch_weaken [(usp + -2128 - 80, usp + -2128)] _ m3 m4); [unfold W_A1; clear - Hsp; solve_sub_fp | exact MU4]. }
  pose proof (wmono_trans asegs _ _ _ WM23 WM4) as WM24.

  assert (HQ : qhdr3 m4 M n).
  { apply (rw_cells_transport asegs [(usp + -2128 - 80, usp + -2128)] m3 m4 _ _) in HD2; [| exact MU4 | exact WM4 |];
      [| cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; left; clear - F3 HLO HLO2 Hsp; lia].
    apply (rw_cells_transport asegs [(usp + -2128 - 80, usp + -2128)] m3 m4 _ _) in W16; [| exact MU4 | exact WM4 |];
      [| cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; left; clear - F3 HLO HLO2 Hsp; lia].
    exists (Z_to_bv 8 (bv_unsigned b1)), ctx, (Z_to_bv 64 (snd (depot_put (dep Σ) (map bv_unsigned (map (Z_to_bv 64) tr))))).
    split; [rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; rewrite (Z.mod_small (bv_unsigned b1) 256) by exact Rb1; exact Hb1|].
    change [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 (bv_unsigned b1)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx;
            C8 (Z_to_bv 64 (snd (depot_put (dep Σ) (map bv_unsigned (map (Z_to_bv 64) tr)))))]
      with ([C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 (bv_unsigned b1)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ++
            [C8 (Z_to_bv 64 (snd (depot_put (dep Σ) (map bv_unsigned (map (Z_to_bv 64) tr)))))]).
    apply rwc_app. split; [exact HD2|]. cbn [cells_size csize Nat.add]. exact W16. }

  rewrite map_unsigned_lits in REP3 by exact TRR.
  apply (depot_rep_frame _ _ _ _ lo [(usp + -2128 - 80, usp + -2128)] m3 m4) in REP3; [| | exact MU4 | exact WM4 | | | | | |].
  2:{ apply (qc_depot_ok_put_ok _ _ _ _ _ (depot_ok_mono _ _ _ _ _ DOK HLO) DN). clear - DT TRL; lia. }
  all: try (cbn [disjoint_from]; split; [|exact I]; left; clear - K28 K31 K32 Hsp HLO HLO2; unfold SHB in *; lia).
  pose proof (pass_ARTk Σ m k s usp HA Hk Hq Hsp m4 (fst (depot_put (dep Σ) tr)) MW4 WM24 HQ REP3
                (qc_depot_ok_put_ok (dep Σ) tr DNB SSB (l_ACEIL L) DOK DN ltac:(clear - DT TRL; lia))
                (dep_inv_put (dep Σ) tr DINV TRM ltac:(clear - TRL; lia)) (dp_hash1 _ _ DINV)) as (ARTk4 & SC4).
  rewrite RSP2. unfold pass_run_post. do 12 eexists. exists m4. split.
  { replace (usp + -2128 + -80) with (usp + -2208) by lia. reflexivity. }
  split; [exact ARTk4|]. split; [exact SC4|]. split; [exact MI4|]. split; [exact WM24|]. split; [exact MW4|].
  split; [replace (usp + -2208) with (usp + -2128 - 80) by lia; exact ST4|].
  replace (usp + -2208) with (usp + -2128 - 80) by lia. exact FR4.
Qed.

End PassRun.

(** ** C. free's whole front, from free's entry to Put's call of Recycle: submission-5 RT_freeSA3.segA_evt_s's tactic
    text, with pass_run in place of segA_run_s / segA_run_sL, and the fake-stack keep (            's fr10 post). *)
Definition pass_fpost (Σ : rtsA) (k : nat) (s : secst) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms => exists (tr : list Z) (t0' t1' t2' a2' a3' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms = MS (mkR (Z_to_bv 64 0x3a294) (Z_to_bv 64 (bv_unsigned sp + -2208)) gp (Z_to_bv 64 tpA) t0' t1' t2' (Z_to_bv 64 QUAR)
                 (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 (bv_unsigned sp + -2208)) (Z_to_bv 64 (s_mb s + 6128)) a2' a3'
                 (Z_to_bv 64 (s_mb s + 6128)) a5' a6' a7'
                 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81))
                 (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 qpass_recycle_entry) fc None m' (seg_rom asegs)
    /\ ARTc_k (free_s Σ k s (fst (depot_put (dep Σ) tr))) k m'
    /\ schunk_core k (mkSec (s_mb s) (s_n s) true) m'
    /\ (In tr T_MAIN /\ (1 <= length tr <= 5)%nat)
    /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo (bv_unsigned sp + -2208)
    /\ rt_pres (live_remove (s_ubeg s) (live Σ)) (frames Σ) (bv_unsigned sp) m m'
    /\ icpt_frame m' (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5
    /\ qput_frame m' (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x57aa0)
         (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
         (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
    /\ fsb_keep (lay Σ) m m'.

Theorem pass_front : forall (Σ : rtsA) (k : nat) (s : secst)
    (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) (lo : Z),
  ART_A Σ m -> mem_inv asegs m -> call_ok RTA Σ m sp lo -> unwind_ch m ra s0 sp ->
  nth_error (sec Σ) k = Some s -> s_quar s = false -> QMAX_G < s_n s ->
  evt asegs (pass_fpost Σ k s ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (entry_st ra sp gp (Z_to_bv 64 0x5fd150) t0 t1 t2 s0 s1 (Z_to_bv 64 (s_ubeg s)) a1 a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m).
Proof.
  intros Σ k s ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    ART0 MI0 CALL UWOK Hk Hq HnP.
  pose proof (mp_cells Σ m ART0) as (G60 & GCF & _ & _ & AI & MCS & _ & PSC & FUM & TC & SC & UB).
  pose proof (mp_layout Σ m sp lo ART0 CALL) as (HTCX & HTCXl & HTl & HTT & HLOH & Hbt & Htop & HT).
  destruct CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  pose proof (ss_geo Σ m k s ART0 Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  destruct (ART_ia Σ m ART0) as (b & IS).
  destruct (site_trace_main m free_pc (l_top (lay Σ) - 0x800000) (l_top (lay Σ)) ra s0 sp ltac:(right; left; reflexivity) UWOK ltac:(clear - Htop; lia))
    as (ch & tr & CHC & TR & Htr1 & Htr2).
  assert (Htr : In tr T_MAIN /\ (1 <= length tr <= 5)%nat) by (split; [exact Htr1 | exact Htr2]).
  clear Htr1 Htr2.
  eapply evt_cut.
  { apply (free_pre_spec ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             (s_ubeg s) (l_TCX (lay Σ)) (l_T (lay Σ)) (l_top (lay Σ)) (l_top (lay Σ) - 0x800000) lo b ch tr);
      try assumption.
    all: try (unfold s_ubeg; clear - K7 K8 K15 K16 K17 K33; lia).
    all: try (clear - LOR; unfold RT_STACK in *; lia).
    all: try (clear - SPT; unfold USTACK_TOP in *; lia).
    all: try (clear - Hbt; lia). all: try (clear - Htop; lia). all: try (clear - HT; unfold img_hull_lo, img_hull_hi, SEGTOP_A in *; lia).
    all: try (pose proof (sr_tcx Σ m ART0) as (_ & _ & _ & _ & X5 & _); clear - X5; unfold SEGTOP_A in *; lia). }
  intros ms1 P1.
  destruct P1 as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & tb & jp & m1 & -> & MU1 & WM1 & MI1 & IS1 & FRs & FRp & FRt & TB & HTB & FRb & TB1 & ST1).
  set (usp := bv_unsigned sp) in *.
  assert (Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp) by (clear - LOW LOR; unfold l_ACEIL, RT_STACK in *; lia).
  assert (Hsp' : l_ACEIL (lay Σ) + 0xF000 <= usp) by (clear - Hsp; lia).
  pose proof (fn_ART Σ m usp ART0 Hsp' m1 MU1 WM1 IS1 TB1) as ART1.
  replace (s_ubeg s) with (s_mb s + 6128 + 16) by (unfold s_ubeg; clear; lia).
  assert (Husp : usp + 16 <= USTACK_TOP) by (clear - SPT; unfold USTACK_TOP in *; lia).
  assert (HLO' : l_ACEIL (lay Σ) <= lo) by (clear - LOW; unfold l_ACEIL in *; lia).
  assert (HLO2 : lo + 0x10000 <= usp) by (clear - LOR; unfold RT_STACK in *; lia).
  eapply evt_mono.
  { exact (pass_run Σ m1 k s usp lo tr tb ART1 Hk Hq HnP Hsp Husp HLO' HLO2 ST1 MI1 FRb TB HTB Htr
             gp x0 x1 x2 x3 x4 s6 s7 s8 s9 s10 s11 x5 x6 x7 x8 F fc). }
  intros ms P. destruct P as (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & m' & -> & ARTk' & SC' & MI' & WM' & MW' & ST' & FR').
  unfold pass_fpost. exists tr, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, m'. split; [reflexivity|].
  split; [exact ARTk'|]. split; [exact SC'|].
  split; [exact Htr|]. split; [exact MI'|]. split; [exact (wmono_trans asegs _ _ _ WM1 WM')|]. split; [exact ST'|]. split.
  { intros a Ha. rewrite (MW' a (ss_client Σ m1 k s usp ART1 Hk Hsp _ Ha)).
    exact (MU1 a (fn_client Σ m usp ART0 Hsp' _ (aclient_live_remove _ _ _ _ _ Ha))). }
  split.
  { apply (icpt_frame_transport (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp)
             m1 m' usp ra s0 s1 s2 s3 s4 s5); [| exact MW' | exact WM' |].
    - split; [exact FRs|]. split; [exists jp; exact FRp|]. split; [exact FRt|]. split; [exists (wr_trace tr tb); split; [exact TB|]|].
      + rewrite wr_trace_length; [exact HTB|]. rewrite HTB. destruct Htr as (_ & Htl5); lia.
      + exists (Z_to_bv 64 (Z.of_nat (length tr))). exact FRb.
    - unfold W_A1. cbn [disjoint_from].
      clear - K8 K15 K16 K17 K18 K21 K22 K23 K25 K28 K31 K32 Hsp. unfold SHB in *. repeat split; try exact I; lia. }
  split; [exact FR'|].
  apply (fsb_keep_trans _ m m1 m').
  - exact (fsb_keep_of_pair _ _ m m1 MU1 (fn_fsb Σ m usp ART0 Hsp')).
  - exact (fsb_keep_of_pair _ _ m1 m' MW' (ss_fsb Σ m1 k s usp ART1 Hk Hsp)).
Qed.

(** ** D. The runtime state after the pass-through: recs (free_s Σ k s D') k, chunk k gone.  rt_wf there, from ART at
    free's entry (free_s_wf gives rt_wf0 of the quarantined state; pend_e_s says chunk k is in no queue).  After
    RT_drain_led.rt_wfP_recs (submission-5 tactic text), with no pending batch. *)
Section RecsPass.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (D' : depot).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis HDok : depot_ok D' (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ)).
Hypothesis HDinv : dep_inv D'.
(* ASan 1.4 depot (              ): the put adds at most one depot record *)
Hypothesis HDn : d_n D' <= d_n (dep Σ) + 1.
#[local] Notation s1 := (mkSec (s_mb s) (s_n s) true).
#[local] Notation Σ1 := (free_s Σ k s D').

Lemma rp_nth : nth_error (sec Σ1) k = Some s1.
Proof using Hk.
  cbn [free_s sec]. apply nth_error_upd_same. exact (nth_error_lt _ _ _ Hk).
Qed.

Theorem rt_wf_recs_pass : rt_wf (recs Σ1 k).
Proof using HA Hk Hq HDok HDinv HDn.
  pose proof (free_s_wf Σ m k s D' HA Hk Hq HDok HDinv HDn) as HW.
  pose proof (pend_e_s Σ m k s D' HA Hk Hq) as (P1 & P2 & P3 & P4).
  pose proof rp_nth as Hk1.
  destruct HW as (H1 & HR & HV & HS & HQ & H6 & HB & H8 & H9 & H10 & H11 & H12).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  pose proof (recs_fields Σ1 k) as (El & Epr & Eca & Eci & Es & En & Ea & Eql & Eqg & Ed & Ec & Elv & Efr).
  pose proof (nth_error_lt _ _ _ Hk1) as Hkl.
  assert (Hsk : forall s', In s' (sec Σ1) -> s_mb s' <> s_mb s -> In s' (swap_remove k (sec Σ1))).
  { intros s' Hs' Hne. destruct (In_nth_error _ _ Hs') as (j & Hj). apply (swap_remove_keep k _ j s' Hkl); [|exact Hj].
    intros ->. rewrite Hk1 in Hj. injection Hj as <-. exact (Hne eq_refl). }
  assert (Hsk' : forall s', In s' (swap_remove k (sec Σ1)) -> In s' (sec Σ1) /\ s_mb s' <> s_mb s).
  { intros s' Hs'. destruct (swap_remove_other k _ s' Hkl Hs') as (j & Hj & Ej). split; [exact (nth_error_In _ _ Ej)|].
    intros E. exact (Hj (sec_pos_inj Σ1 j k s' s1 HS Ej Hk1 E)). }
  apply rt_wf_split. split.
  - split; [rewrite El; exact H1|]. split; [unfold regs_wf; rewrite Epr, Eca, Eci; exact HR|].
    split.
    { destruct HV as (V1 & V2 & V3 & V4 & V5). unfold live_wf. rewrite Elv, Epr, El, Es.
      split; [exact V1|]. split; [exact V2|]. split.
      - intros p n0 Hin. destruct (V3 p n0 Hin) as [X|(s' & Hs' & Hq' & Hn' & Ep)]; [left; exact X | right].
        exists s'. split; [|split; [exact Hq' | split; [exact Hn' | exact Ep]]]. apply Hsk; [exact Hs'|].
        intros E. destruct (In_nth_error _ _ Hs') as (j & Hj).
        pose proof (sec_pos_inj Σ1 j k s' s1 HS Hj Hk1 E) as ->. rewrite Hk1 in Hj. injection Hj as <-. cbn [s_quar] in Hq'. discriminate.
      - split; [exact V4|]. intros s' Hs' Hq'. exact (V5 s' (proj1 (Hsk' s' Hs')) Hq'). }
    split; [exact (sec_wf_recs Σ1 k s1 HS Hk1)|].
    split.
    { unfold quar_wf. rewrite Eql, Eqg, El, Epr. unfold qents. rewrite Eql, Eqg.
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
      split.
      { apply Forall_forall. intros e' He'. pose proof (proj1 (Forall_forall _ _) Q6 e' He') as X.
        destruct X as [(c' & j & Hc' & Hj & Ej)|(s' & Hs' & Hq' & Hn' & Es')]; [left | right].
        - exists c', j. rewrite Epr, El. exact (conj Hc' (conj Hj Ej)).
        - exists s'. rewrite Es. split; [|exact (conj Hq' (conj Hn' Es'))]. apply Hsk; [exact Hs'|].
          intros E. apply P2. apply in_map_iff. exists e'. split; [rewrite Es', E; reflexivity | exact He']. }
      split; [exact Q7|].
      intros c' j Hc' Hj. exact (Q8 c' j Hc' Hj). }
    split; [exact H6|].
    split.
    { destruct HB as (B1 & B2 & B3 & B4). unfold budget_wf. rewrite Ea, Ec.
      split; [exact B1|]. split; [exact B2|]. split; [|exact B4].
      unfold pot_ok, rt_pot in *. rewrite Ea, Ec, Elv. rewrite Epr, En.
      pose proof (secsum_recs Σ1 k s1 Hk1) as Ess.
      assert (Hsn : 1 <= s_n s1) by (destruct HS as (_ & _ & _ & HF & _); destruct (proj1 (Forall_forall _ _) HF s1 (nth_error_In _ _ Hk1)) as ((X & _) & _); lia).
      pose proof (RT_state.smsz_pos (s_n s1) Hsn) as Hpos.
      clear - B3 Ess Hpos. unfold MEMK in *. lia. }
    split; [rewrite Ed, El; exact H8|]. split; [rewrite Ed; exact H9|]. split; [rewrite Ed; exact H10|]. split; [rewrite Ed; exact H11|].
    (* ASan 1.4 depot (              ): dep_cnt; recs keeps dep, live and credit *)
    unfold dep_cnt in *. rewrite Ed, Elv, Ec. exact H12.
  - unfold rt_count, qents. rewrite Eql, Eqg, El, Es, Epr. split.
    + intros c' j n' Hc' Hj. apply (P3 c' j n' Hc' Hj).
      exact (hdr_prim_sec Σ1 c' j n' s1 H1 HR HS Hc' Hj (nth_error_In _ _ Hk1)).
    + intros s' Hs' Hq'. destruct (Hsk' s' Hs') as (Hs0 & Hne). apply (P4 s' Hs0 Hq'). intros E. apply Hne. lia.
Qed.

End RecsPass.

(** ** E. From Put's return into Deallocate (       ) to free's return: free_B_spec, then ART at the caller's frame.
    RT_freeH.fin_from_enq's drain-branch W2 (            's tactic text), stated from the entry memory m: the caller's
    frame cells, the client bytes and the fake-stack run are premises at the         memory m6. *)
Definition pass_fin (Σ Σ' : rtsA) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (v t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (m' : mem),
    ms' = MS (mkR ra sp gp (Z_to_bv 64 tpA) t0' t1' t2' s0 s1 v a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom asegs)
    /\ ART_A Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ rt_pres (live Σ') (frames Σ) (bv_unsigned sp) m m' /\ fsb_run (lay Σ) m m'.

Lemma pass_tail : forall (Σ Σ' : rtsA) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (t0' t1' t2' w0 w1 a0' a1' a2' a3' a4' a5' a6' a7' w2 w3 w4 w5 t3' t4' t5' t6' : word) (F : bvmap 5 word) (fc : bv 32)
    (m m6 : mem) (lo : Z),
  lay Σ' = lay Σ -> frames Σ' = frames Σ ->
  l_ACEIL (lay Σ) <= lo -> lo + 0x10000 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  ART_A Σ' m6 -> mem_inv asegs m6 -> stk asegs m6 lo (bv_unsigned sp + -2128) ->
  icpt_frame m6 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5 ->
  rt_pres (live Σ') (frames Σ) (bv_unsigned sp) m m6 -> fsb_run (lay Σ) m m6 ->
  evt asegs (pass_fin Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m)
    (MS (mkR (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (bv_unsigned sp + -2128)) gp (Z_to_bv 64 tpA) t0' t1' t2' w0 w1 a0' a1' a2' a3' a4' a5'
             a6' a7' w2 w3 w4 w5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 0x57aa0) fc None m6 (seg_rom asegs)).
Proof.
  intros Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y0 y1 y2 w0 w1 y3 y4 y5 y6 y7 y8 y9 y10 w2 w3 w4 w5 y11 y12 y13 y14
    F fc m m6 lo ELY EF HLO HLO2 Husp ART6 MI6 ST6 ICF RP FR.
  destruct ICF as (FRs & (jp & FRp) & FRt & (wsb & TB & HTB) & (w & FRb)).
  eapply evt_mono.
  { apply (free_B_spec ra sp gp (Z_to_bv 64 tpA) y0 y1 y2 w0 w1 y3 y4 y5 y6 y7 y8 y9 y10 w2 w3 w4 w5 s6 s7 s8 s9 s10 s11 y11 y12 y13 y14
             (Z_to_bv 64 0x57aa0) s0 s1 s2 s3 s4 s5 F fc m6 lo wsb w jp); try assumption.
    all: try (clear - HLO2; lia). all: try (pose proof (geo_of_ART Σ' m6 ART6) as HGx; pose proof (fk_aceil Σ' HGx) as (X1 & _);
                                           rewrite ELY in X1; clear - X1 HLO; unfold SHB in *; lia). }
  intros ms P7. destruct P7 as (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & m7 & -> & MU7 & WM7 & MI7 & ST7).
  pose proof (ART_wf Σ' m6 ART6) as HW'. pose proof (geo_of_wf Σ' HW') as HG'.
  assert (HA' : l_ACEIL (lay Σ') <= bv_unsigned sp - 2128) by (rewrite ELY; clear - HLO HLO2; lia).
  unfold pass_fin. exists z3, z0, z1, z2, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, F, m7. split; [reflexivity|].
  split.
  { apply c_ART; [exact HW'|]. apply (ARTc_stack Σ' (bv_unsigned sp - 2128) (bv_unsigned sp) HG' HA' m6 m7 (ART_c _ _ ART6) MU7 WM7).
    - destruct HW' as (_ & _ & _ & _ & (_ & _ & QB & _) & _). exact QB.
    - destruct HW' as (_ & _ & _ & _ & _ & _ & _ & DOK & _). exact DOK. }
  split; [exact MI7|]. split; [exact ST7|].
  split; [|apply (fsb_run_r _ m m6 m7 FR WM7); rewrite <- ELY;
           exact (fsb_keep_stk Σ' _ m6 m7 (bv_unsigned sp - 2128) HG' HA' MU7 ltac:(repeat constructor; cbn [fst]; lia))].
  intros a Ha. pose proof HW' as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
  assert (HO : outside [(l_ACEIL (lay Σ'), bv_unsigned sp)] (bv_unsigned a)).
  { apply (aclient_split Σ' (live Σ') (bv_unsigned sp) _ HG' ltac:(rewrite ELY; clear - HLO HLO2; lia)); [|rewrite EF; exact Ha].
    intros p0 n0 Hin. destruct (V3 p0 n0 Hin) as [X|(s & Hs & Hq & Hsn & ->)]; [left; exact X|].
    right. destruct (In_nth_error _ _ Hs) as (k & Hk'). exists k, s. split; [exact Hk' | split; [exact Hq | split; [exact Hsn | reflexivity]]]. }
  rewrite (MU7 a) by (cbn [outside] in HO |- *; clear - HO HA'; split; [lia | exact I]).
  exact (RP a Ha).
Qed.

(** free_postL from pass_fin (fin_from_enq's ending) *)
Lemma pass_fin_post : forall (Σ Σ' : rtsA) PMc (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (p lo : Z)
    (m : mem) c,
  live Σ' = live_remove p (live Σ) -> frames Σ' = frames Σ -> lay Σ' = lay Σ -> credit Σ' = credit Σ ->
  AST SEGTOP_A (rtA_allow Σ') (pass_fin Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m)
    (fun mo => ARTM_A Σ' mo /\ PMc mo) c ->
  free_postL Σ PMc ra sp gp (Z_to_bv 64 0x5fd150) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c.
Proof.
  intros Σ Σ' PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc p lo m c EL EF ELY EC Hc1.
  apply AST_exI in Hc1 as [v Hc1].
  exists Σ', v. split; [|split; [exact EL | split; [exact EF | split; [unfold rt_sp0, RTA, rtA_sp0; cbn; rewrite ELY; reflexivity
                                  | split; [cbn; rewrite ELY; reflexivity | split; [exact EC | exact ELY]]]]]].
  unfold ASTA. eapply AST_conseq; [exact Hc1| |intros mo H; exact H].
  intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & m' & -> & ART' & MI' & ST' & RP' & FR').
  exists m'. split; [exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity|].
  split; [split; [exact ART' | split; [exact MI' | exact ST']]|]. exact (conj RP' FR').
Qed.

(** ** F. The pass-through case of a secondary free, at the cps level.  After the release, Put drains when the local
    cache holds more than max_cache_size (rt_wf allows up to QMAX_L +        ): that branch is drain_stmt from Put's
    other return point (drain_stmt_p, pc        ); both return points reach the same Drain call (       ) after two
    instructions.              's note 2022-passdrain (                 ). *)
Definition drain_stmt_p : Prop :=
  forall (Σ : rtsA) (PMc : Model -> Prop) (ra0 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo usp : Z) (w0 w1 w2 w3 w4 w5 s6 : word),
  vmkeep_stable PMc -> mat_stable PMc ->
  ARTc Σ m -> rt_wfx Σ -> rt_count Σ -> 0x100000 < qbytes (ql Σ) ->
  qput_frame m (usp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (usp + -2128)) (Z_to_bv 64 0x57aa0) w0 w1 w2 w3 w4 w5 s6 ->
  stk asegs m lo (usp + -2208) -> l_ACEIL (lay Σ) <= lo -> lo + 0x4000 <= usp + -2208 -> usp <= 2 ^ 47 ->
  mem_inv asegs m ->
  cps asegs
    (ASTA RTA Σ PMc (eq (MS (mkR ra0 (Z_to_bv 64 (usp + -2208)) gp (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 QUAR)
                                 (Z_to_bv 64 (l_T (lay Σ) + 80)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0x100000)
                                 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x3a294) fc None m (seg_rom asegs))))
    (fun cf => exists Σ' : rtsA,
       ASTA RTA Σ' PMc (fun ms => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word)
                                         (m' : mem),
           ms = MS (mkR (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (usp + -2128)) gp (Z_to_bv 64 tpA) t0' t1' t2' w0 w1 a0' a1' a2' a3' a4' a5'
                        a6' a7' w2 w3 w4 w5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (Z_to_bv 64 0x57aa0) fc None m' (seg_rom asegs)
           /\ ART_A Σ' m' /\ mem_inv asegs m' /\ stk asegs m' lo (usp + -2128)
           /\ rt_pres (live Σ) (frames Σ) (usp + -2128) m m' /\ fsb_run (lay Σ) m m') cf
       /\ live Σ' = live Σ /\ frames Σ' = frames Σ /\ lay Σ' = lay Σ /\ credit Σ' = credit Σ).

Lemma fp_wfx : forall Σ, rt_wf Σ -> rt_wfx Σ.
Proof.
  intros Σ (H1 & H2 & H3 & H4 & (Q1 & Q2 & Q3) & H6 & H7 & H8 & H9 & H10 & H11 & _ & H13).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [split; [unfold QMAX_L in *; lia | exact (conj Q2 Q3)]|].
  exact (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 H13)))))).
Qed.

Lemma fp_ret_39ed0 : ret_pc (Z_to_bv 64 0x3a294) = Z_to_bv 64 0x3a294.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma fp_ret_570e0 : ret_pc (Z_to_bv 64 0x57aa0) = Z_to_bv 64 0x57aa0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** the caller's frame cells and Put's frame cells, from any memory that agrees on them *)
Lemma fp_icpt_agree : forall (m m' : mem) usp ra s0 s1 s2 s3 s4 s5, icpt_frame m usp ra s0 s1 s2 s3 s4 s5 ->
  (forall a : word, usp - 2128 <= bv_unsigned a < usp -> m' a = m a) -> icpt_frame m' usp ra s0 s1 s2 s3 s4 s5.
Proof.
  intros m m' usp ra s0 s1 s2 s3 s4 s5 (FRs & (jp & FRp) & FRt & (wsb & TB & HTB) & (w & FRb)) AG.
  split; [exact (rw_cells_agree_nw asegs m m' _ _ FRs ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia))|].
  split; [exists jp; exact (rw_cells_agree_nw asegs m m' _ _ FRp ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia))|].
  split; [exact (rw_cells_agree_nw asegs m m' _ _ FRt ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia))|].
  split; [exists wsb; split; [exact (u64arr_agree_nw asegs m m' _ _ TB ltac:(intros a Ha; apply AG; rewrite HTB in Ha; cbn in Ha; lia)) | exact HTB]|].
  exists w. exact (rw_cells_agree_nw asegs m m' _ _ FRb ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia)).
Qed.

Lemma fp_qframe_agree : forall (m m' : mem) A cache stack ra s0 s1 s2 s3 s4 s5 s6, qput_frame m A cache stack ra s0 s1 s2 s3 s4 s5 s6 ->
  (forall a : word, A <= bv_unsigned a < A + 80 -> m' a = m a) -> qput_frame m' A cache stack ra s0 s1 s2 s3 s4 s5 s6.
Proof.
  intros m m' A cache stack ra s0 s1 s2 s3 s4 s5 s6 FR AG. unfold qput_frame in *.
  exact (rw_cells_agree_nw asegs m m' _ _ FR ltac:(intros a Ha; apply AG; cbn [cells_size csize Nat.add] in Ha; lia)).
Qed.

Lemma fp_aclient_sp : forall live frames sp sp' a, sp' <= sp -> aclient live frames sp a -> aclient live frames sp' a.
Proof. intros live frames sp sp' a H [X|X]; [left; lia | right; exact X]. Qed.

(** the release's write set keeps the stack from SP up *)
Lemma fp_keepF_stack : forall (Σ : rtsA) (k : nat) (s : secst) (m m' : mem) SP, (exists W, munch W m m' /\ wmono_but (s_mb s) (s_mb s + smsz (s_n s)) m m'
    /\ (forall a n0, SP <= a -> a + n0 <= USTACK_TOP -> disjoint_from W a n0)
    /\ (forall x, aclient (live Σ) (frames Σ) SP x -> outside W x) /\ fsb_miss_pair (lay Σ) W) ->
  forall a : word, SP <= bv_unsigned a < USTACK_TOP -> m' a = m a.
Proof.
  intros Σ k s m m' SP (W & MU & _ & SAV & _) a Ha. apply MU.
  apply (disjoint_outside W (bv_unsigned a) 1); [apply SAV; lia | lia].
Qed.

(** the pass-through, discharged *)
Theorem free_pass : munmap_nodeK -> madvise_nodeK -> drain_stmt_p -> free_pass_stmt.
Proof.
  intros MN AN DRAINP Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo k s
    FDO MST -> -> ART0 MI0 CALL UWOK Hk Hq HnP.
  intros TT cf Hc0 Hk'.
  pose proof CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  assert (HLO : l_ACEIL (lay Σ) <= lo) by (clear - LOW; unfold l_ACEIL, STACK_WIN in *; lia).
  assert (HLO2 : lo + 0x10000 <= bv_unsigned sp) by (clear - LOR; unfold RT_STACK in *; lia).
  assert (Husp : bv_unsigned sp + 16 <= USTACK_TOP) by exact SPT.
  pose proof (ART_wf Σ m ART0) as HW0. pose proof (geo_of_wf Σ HW0) as HG0.
  pose proof (ss_geo Σ m k s ART0 Hk) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34).
  assert (RSP1 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -2128)) = bv_unsigned sp + -2128)
    by (apply unsigned_lit; clear - HLO2 Husp HLO K32; unfold USTACK_TOP, SHB in *; lia).

  (** 1. the front, to Put's call of Recycle *)
  assert (W1 : forall ms, eq (entry_st ra sp gp (Z_to_bv 64 0x5fd150) t0 t1 t2 s0 s1 (Z_to_bv 64 (s_ubeg s)) a1 a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m) ms ->
                       evt asegs (pass_fpost Σ k s ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m) ms)
    by (intros ms <-; exact (pass_front Σ k s ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                               m lo ART0 MI0 CALL UWOK Hk Hq HnP)).
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1) Hc0).
  intros c1 Hc1.
  apply AST_exI in Hc1 as [tr Hc1]. apply AST_exI in Hc1 as [y0 Hc1]. apply AST_exI in Hc1 as [y1 Hc1]. apply AST_exI in Hc1 as [y2 Hc1].
  apply AST_exI in Hc1 as [y3 Hc1]. apply AST_exI in Hc1 as [y4 Hc1]. apply AST_exI in Hc1 as [y5 Hc1]. apply AST_exI in Hc1 as [y6 Hc1].
  apply AST_exI in Hc1 as [y7 Hc1]. apply AST_exI in Hc1 as [y8 Hc1]. apply AST_exI in Hc1 as [y9 Hc1]. apply AST_exI in Hc1 as [y10 Hc1].
  apply AST_exI in Hc1 as [y11 Hc1]. apply AST_exI in Hc1 as [m4 Hc1].
  pose proof Hc1 as (_ & (_ & ARTk4 & SC4 & Htr & MI4 & WM4 & ST4 & RP4 & ICF4 & FR4 & FK4) & _ & _).
  destruct (fe_dep Σ m tr ART0 Htr) as (Dok & Dinv).
  set (D' := fst (depot_put (dep Σ) tr)) in *.
  pose proof (free_s_wf Σ m k s D' ART0 Hk Hq Dok Dinv (depot_put_n (dep Σ) tr)) as HW1.
  pose proof (rp_nth Σ k s D' Hk) as Hk1.
  pose proof (geo_of_wf0 (free_s Σ k s D') HW1) as HG1.
  pose proof HW1 as (_ & _ & HV1 & _ & (_ & _ & HQB1 & _) & _ & HB1 & HD1 & _).
  assert (Hc1' : ASTA RTA (free_s Σ k s D') PMc
                   (eq (dg_ms (mkSec (s_mb s) (s_n s) true) m4 (bv_unsigned sp + -2208) (bv_unsigned sp + -2208)
                          (Z_to_bv 64 0x3a294) gp (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
                          (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11
                          F fc y0 y1 y2 y3 y4 (Z_to_bv 64 (s_mb s + 6128)) y5 y6 y7 y8 y9 y10 y11)) c1).
  { eapply AST_conseq; [exact Hc1 | intros ms (E & _); symmetry; exact E |].
    intros mo (HM & HP'). split; [|exact HP']. apply (artm_maps Σ); [reflexivity | apply (rt_maps_fs Σ k s _ Hk) | apply (rt_eager_fs Σ k s _ Hk) | exact HM]. }

  (** 2. the release (Recycle of chunk k, then the return to        ) *)
  apply (cps_realizes asegs _ _ _ c1
           (dg_releaseK (free_s Σ k s D') k (mkSec (s_mb s) (s_n s) true) m4 lo (bv_unsigned sp + -2208) (bv_unsigned sp + -2208)
              (Z_to_bv 64 0x3a294) gp (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ) + 80)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
              (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11
              F fc y0 y1 y2 y3 y4 (Z_to_bv 64 (s_mb s + 6128)) y5 y6 y7 y8 y9 y10 y11
              HG1 HV1 HD1 HQB1 Hk1 eq_refl ARTk4 SC4 MI4 ST4 HLO
              ltac:(clear - HLO K32; unfold SHB in *; lia) ltac:(clear - HLO2; lia) ltac:(clear - Husp; unfold USTACK_TOP in *; lia)
              MN AN PMc FDO MST HB1) Hc1').
  intros c2 Hc2.
  apply AST_exI in Hc2 as [z0 Hc2]. apply AST_exI in Hc2 as [z1 Hc2]. apply AST_exI in Hc2 as [z2 Hc2]. apply AST_exI in Hc2 as [z3 Hc2].
  apply AST_exI in Hc2 as [z4 Hc2]. apply AST_exI in Hc2 as [z5 Hc2]. apply AST_exI in Hc2 as [z6 Hc2]. apply AST_exI in Hc2 as [z7 Hc2].
  apply AST_exI in Hc2 as [z8 Hc2]. apply AST_exI in Hc2 as [z9 Hc2]. apply AST_exI in Hc2 as [z10 Hc2]. apply AST_exI in Hc2 as [z11 Hc2].
  apply AST_exI in Hc2 as [z12 Hc2]. apply AST_exI in Hc2 as [z13 Hc2]. apply AST_exI in Hc2 as [z14 Hc2]. apply AST_exI in Hc2 as [m5 Hc2].
  pose proof Hc2 as (_ & (_ & ART5 & MI5 & ST5 & KF5) & _ & _).
  pose proof (rt_wf_recs_pass Σ m k s D' ART0 Hk Hq Dok Dinv (depot_put_n (dep Σ) tr)) as HW2.
  pose proof (recs_fields (free_s Σ k s D') k) as (El & _ & _ & _ & _ & _ & _ & Eql & _ & _ & Ec & Elv & Efr).
  set (Σ2 := recs (free_s Σ k s D') k) in *.
  pose proof (geo_of_wf Σ2 HW2) as HG2.
  (* the memory facts at        , from the entry memory *)
  pose proof (fp_keepF_stack (free_s Σ k s D') k (mkSec (s_mb s) (s_n s) true) m4 m5 (bv_unsigned sp + -2208) KF5) as AG5.
  assert (ICF5 : icpt_frame m5 (bv_unsigned sp) ra s0 s1 s2 s3 s4 s5)
    by (apply (fp_icpt_agree m4 m5 _ _ _ _ _ _ _ _ ICF4); intros a Ha; apply AG5; clear - Ha Husp; unfold USTACK_TOP in *; lia).
  assert (FR5 : qput_frame m5 (bv_unsigned sp + -2208) (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128))
                  (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
                  (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6)
    by (apply (fp_qframe_agree m4 m5 _ _ _ _ _ _ _ _ _ _ _ FR4); intros a Ha; apply AG5; clear - Ha Husp; unfold USTACK_TOP in *; lia).
  assert (RP5 : rt_pres (live Σ2) (frames Σ) (bv_unsigned sp) m m5).
  { intros a Ha. destruct KF5 as (W5 & MU5 & _ & _ & CLI5 & _).
    rewrite (MU5 a); [exact (RP4 a Ha)|]. apply CLI5. apply (fp_aclient_sp _ _ (bv_unsigned sp)); [clear; lia|]. exact Ha. }
  assert (FS5 : fsb_run (lay Σ) m m5).
  { apply (fsb_run_l _ m m4 m5 WM4 FK4).
    destruct KF5 as (W5 & MU5 & WB5 & _ & _ & FW5).
    pose proof HG0 as (LO0 & _ & SW0 & _). destruct SW0 as (_ & _ & _ & SF0 & _).
    pose proof (proj1 (Forall_forall _ _) SF0 s (nth_error_In _ _ Hk)) as (_ & GB0 & _ & AF0 & _).
    exists [(s_mb s, s_mb s + smsz (s_n s))]. split.
    - intros x Hx Ho. apply (WB5 x); [|exact Hx]. cbn [outside] in Ho. destruct Ho as (Ho & _).
      destruct (Z_lt_le_dec (bv_unsigned x) (s_mb s)) as [X|X]; [left; exact X | right].
      apply Z.nlt_ge. intros HH. apply Ho. split; [exact X | exact HH].
    - split; [apply fsb_miss_of_pair; apply (fsb_grant_k' (lay Σ) LO0 (s_mb s) (smsz (s_n s)));
              [exact GB0 | unfold apart, kFakeStackSize in *; lia | lia | lia | exact (fsb_miss_pair_nil _)]|].
      exact (fsb_keep_of_pair _ W5 m4 m5 MU5 FW5). }
  replace (ret_pc (Z_to_bv 64 0x3a294)) with (Z_to_bv 64 0x3a294) in Hc2 by (symmetry; exact fp_ret_39ed0).
  destruct (Z_le_gt_dec (RT_state.qbytes (ql Σ2)) 0x100000) as [HBY|HBY].
  - (** 3a. no Drain: Put's tail (qput_pass_ret_spec), then free_B *)
    pose proof ART5 as (_ & _ & _ & _ & _ & (QL5 & _) & _).
    destruct QL5 as (QL5 & _).
    pose proof (qwf_ql_x Σ2 (fp_wfx Σ2 HW2)) as QW2.
    pose proof (R_quar_defs.qbytes_nonneg _ _ QW2) as HB0.
    assert (EQB : R_quar_defs.qbytes (ql Σ2) = RT_state.qbytes (ql Σ2))
      by (first [exact (RT_freeD.qbytes_eq (ql Σ2)) | exact (eq_sym (RT_drain_start.qbytes_eq (ql Σ2)))]).
    pose proof HW2 as (_ & _ & HV2 & _ & (_ & _ & QB2 & _) & _ & _ & DOK2 & _).
    refine (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ2) _ _
              (pass_fin Σ Σ2 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m) (fl_ASTA_mat_stable Σ2 PMc MST) _) Hc2 _).
    + intros ms (E & _ & _ & _ & _). subst ms.
      replace (Z_to_bv 64 (bv_unsigned sp + -2208)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -2128)) + -80))
        by (rewrite RSP1; f_equal; lia).
      eapply evt_cut.
      { apply (qput_pass_ret_spec (Z_to_bv 64 0x57aa0) (Z_to_bv 64 (bv_unsigned sp + -2128)) gp (Z_to_bv 64 tpA) z0 z1 z2
                 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81))
                 z3 z4 z5 z6 z7 z8 z9 z10 s7 s8 s9 s10 s11 z11 z12 z13 z14
                 (Z_to_bv 64 0x3a294) (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
                 (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
                 (Z_to_bv 64 (l_T (lay Σ) + 208)) (Z_to_bv 64 (bv_unsigned sp + -2128)) F fc m5 (l_T (lay Σ) + 80)
                 (R_quar_defs.qbytes (ql Σ2)) lo _ _ _ QL5); rewrite ?RSP1.
        - clear - HB0 HBY EQB. lia.
        - replace (bv_unsigned sp + -2128 - 80) with (bv_unsigned sp + -2208) by lia. exact FR5.
        - replace (bv_unsigned sp + -2128 - 80) with (bv_unsigned sp + -2208) by lia. exact ST5.
        - clear - HLO2; lia.
        - clear - HLO K32. unfold SHB in *. lia.
        - exact MI5. }
      intros ms6 P6. destruct P6 as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & m6 & -> & MU6 & WM6 & MI6 & ST6).
      rewrite RSP1 in MU6, ST6. rewrite fp_ret_570e0.
      assert (HA6 : l_ACEIL (lay Σ2) <= bv_unsigned sp + -2128 - 80) by (rewrite El; clear - HLO HLO2; cbn [free_s lay]; lia).
      apply (pass_tail Σ Σ2 ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x0 x1 x2 (Z_to_bv 64 (bv_unsigned sp))
               (Z_to_bv 64 (s_mb s + 6128 + 16)) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
               (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) x11 x12 x13 x14 F fc m m6 lo).
      * exact El.
      * exact Efr.
      * exact HLO.
      * exact HLO2.
      * exact Husp.
      * apply c_ART; [exact HW2|].
        exact (ARTc_stack Σ2 (bv_unsigned sp + -2128 - 80) (bv_unsigned sp + -2128) HG2 HA6 m5 m6 ART5 MU6 WM6 QB2 DOK2).
      * exact MI6.
      * exact ST6.
      * apply (fp_icpt_agree m5 m6 _ _ _ _ _ _ _ _ ICF5). intros a Ha. apply MU6. cbn [outside]. clear - Ha. split; [lia | exact I].
      * intros a Ha. destruct HV2 as (_ & _ & V3 & _).
        assert (HO : outside [(l_ACEIL (lay Σ2), bv_unsigned sp)] (bv_unsigned a)).
        { apply (aclient_split Σ2 (live Σ2) (bv_unsigned sp) _ HG2 ltac:(rewrite El; clear - HLO HLO2; cbn [free_s lay]; lia));
            [|rewrite Efr; exact Ha].
          intros p0 n0 Hin. destruct (V3 p0 n0 Hin) as [X|(s' & Hs & Hq' & Hsn & ->)]; [left; exact X|].
          right. destruct (In_nth_error _ _ Hs) as (k' & Hk2). exists k', s'.
          split; [exact Hk2 | split; [exact Hq' | split; [exact Hsn | reflexivity]]]. }
        rewrite (MU6 a) by (cbn [outside] in HO |- *; clear - HO HA6; split; [lia | exact I]).
        exact (RP5 a Ha).
      * apply (fsb_run_r _ m m5 m6 FS5 WM6).
        exact (fsb_keep_stk Σ2 _ m5 m6 (bv_unsigned sp + -2128 - 80) HG2 HA6 MU6 ltac:(repeat constructor; cbn [fst]; lia)).
    + intros c3 Hc3. apply Hk'.
      exact (pass_fin_post Σ Σ2 PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (s_ubeg s) lo m c3 Elv Efr El Ec Hc3).
  - (** 3b. Put drains after the pass-through (drain_stmt_p) *)
    assert (Hc2e : ASTA RTA Σ2 PMc (eq (MS (mkR (Z_to_bv 64 0x3a294) (Z_to_bv 64 (bv_unsigned sp + -2208)) gp (Z_to_bv 64 tpA) z0 z1 z2
                                             (Z_to_bv 64 QUAR) (Z_to_bv 64 (l_T (lay Σ2) + 80)) z3 z4 z5 z6 z7 z8 z9 z10
                                             (Z_to_bv 64 0x57a30) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128))
                                             (Z_to_bv 64 (bv_unsigned sp + -81)) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 z11 z12 z13 z14)
                                         F (Z_to_bv 64 0x3a294) fc None m5 (seg_rom asegs))) c2).
    { eapply AST_conseq; [exact Hc2 | intros ms (E & _); symmetry; exact E | intros mo H; exact H]. }
    apply (DRAINP Σ2 PMc (Z_to_bv 64 0x3a294) gp z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
             (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s7 s8 s9 s10 s11 z11 z12 z13 z14 F fc m5 lo
             (bv_unsigned sp)
             (Z_to_bv 64 (bv_unsigned sp)) (Z_to_bv 64 (s_mb s + 6128 + 16)) (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
             (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) s6
             FDO MST ART5 (fp_wfx Σ2 HW2) (proj2 (proj1 (rt_wf_split Σ2) HW2)) (Z.gt_lt _ _ HBY) FR5 ST5 ltac:(rewrite El; exact HLO)
             ltac:(clear - HLO2; lia) ltac:(clear - Husp; unfold USTACK_TOP in *; lia) MI5 TT c2 Hc2e).
    intros c3 (Σ' & Hc3 & EL' & EF' & ELY' & EC').
    refine (cps_realizes asegs _ _ _ c3 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ') _ _
              (pass_fin Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m) (fl_ASTA_mat_stable Σ' PMc MST) _) Hc3 _).
    + intros ms (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & F' & m6 & -> & ART6 & MI6 & ST6 & RP6 & FR6).
      apply (pass_tail Σ Σ' ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x0 x1 x2 (Z_to_bv 64 (bv_unsigned sp))
               (Z_to_bv 64 (s_mb s + 6128 + 16)) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 0x57a30) (Z_to_bv 64 1)
               (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81)) x11 x12 x13 x14 F' fc m m6 lo).
      * rewrite ELY'. exact El.
      * rewrite EF'. exact Efr.
      * exact HLO.
      * exact HLO2.
      * exact Husp.
      * exact ART6.
      * exact MI6.
      * exact ST6.
      * apply (fp_icpt_agree m5 m6 _ _ _ _ _ _ _ _ ICF5). intros a Ha. apply RP6. left. clear - Ha Husp. unfold USTACK_TOP in *. lia.
      * intros a Ha. rewrite EL' in Ha.
        rewrite (RP6 a); [exact (RP5 a Ha)|].
        apply (fp_aclient_sp _ _ (bv_unsigned sp)); [clear; lia|]. rewrite Efr. exact Ha.
      * exact (fsb_run_trans _ m m5 m6 FS5 FR6).
    + intros c4 Hc4. apply Hk'.
      exact (pass_fin_post Σ Σ' PMc ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (s_ubeg s) lo m c4
               ltac:(rewrite EL'; exact Elv) ltac:(rewrite EF'; exact Efr) ltac:(rewrite ELY'; exact El) ltac:(rewrite EC'; exact Ec) Hc4).
Qed.

