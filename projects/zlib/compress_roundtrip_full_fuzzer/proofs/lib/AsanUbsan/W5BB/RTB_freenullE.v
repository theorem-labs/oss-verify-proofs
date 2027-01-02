(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BB/RTB_freenullE.v from W5AB/RTB_freenullE.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (               the FRN slot is the MACHINE evt form).  NEW.
   free(NULL) as       's                                  (the machine twin of W5A's free_null_contract_ok: an evt over
   the entry state, no model, the premise unwind_ok, the post rt_after / rt_pres), at RTB_LDf L for every layout-only
   guard L, so at       's RTBA r2 (drv_consts in ART) by conversion:
     exact (rtbLD_free_null_evt (fun l => l_SB l = RMSA.a_rb /\ l_PAB l = RMSA.a_pab)).
   The proof is RTB_freenull.rtb_free_null_core's text up to W1 (free_null_spec), then evt_mono with the same post block:
   rtb_carry_w carries ART_B, rtb_pres_k gives RTB's rt_pres, drv_keep_munch and drv_consts_keep give drv_consts. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_leaves.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_sec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_intalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_asan_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_asan_free.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malpre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sites.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_free_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_carry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_drv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Theorem rtbLD_free_null_evt : forall (L : layoutA -> Prop), free_null_evtA (RTB_LDf L).
Proof.
  intros L [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    -> -> (HB & HL & HD) MI0 CALL UWOK0.
  pose proof (unwind_ok_ch m ra s0 sp UWOK0) as UWOK.
  pose proof HB as (ART0 & FR & _).
  pose proof (mp_cells S m ART0) as (G60 & GCF & _ & _ & AI & MCS & _ & PSC & FUM & TC & SC & UB).
  pose proof (mp_layout S m sp lo ART0 CALL) as (HTCX & HTCXl & HTl & HTT & HLOH & Hbt & Htop & HT).
  pose proof (geo_grant S m ART0 (l_T (lay S)) 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (GT1 & _ & _ & _ & GT5).
  pose proof (geo_grant S m ART0 (l_TCX (lay S)) 0x10000 ltac:(unfold startup_grants; right; right; right; left; reflexivity)) as (GX1 & _ & _ & _ & GX5).
  destruct CALL as (ST & LOW & LOR & SPT & SPA). cbn [rt_sp0 RTB_LDf] in LOW. unfold sp0_B in LOW. cbn [fst] in LOW.
  set (usp := bv_unsigned sp) in *.
  destruct (ART_ia S m ART0) as (b & IS).
  destruct (site_trace_main m free_pc (l_top (lay S) - 0x800000) (l_top (lay S)) ra s0 sp ltac:(right; left; reflexivity) UWOK ltac:(lia))
    as (ch & tr & CHC & TR & _ & _).
  assert (W1 : evt asegs (free_null_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (l_T (lay S)) lo m)
                 (entry_st ra sp gp (Z_to_bv 64 0x5fd150) t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)).
  { apply (free_null_spec ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             (l_TCX (lay S)) (l_T (lay S)) (l_top (lay S)) (l_top (lay S) - 0x800000) lo b ch tr);
      try assumption; unfold RT_STACK, USTACK_TOP, img_hull_lo, img_hull_hi, SEGTOP_A in *; lia. }
  unfold TP_A. eapply evt_mono; [exact W1|].
  intros ms PO. unfold free_null_post in PO.
  destruct PO as (z0 & z1 & z2 & a0' & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & m' & -> & MU & WM & MI & IS' & TB & ST').
  exists a0', m'. split; [do 16 eexists; reflexivity|].
  assert (Hsp : l_ACEIL (lay S) + 0xF000 <= usp) by (unfold l_ACEIL, RT_STACK in *; lia).
  pose proof (fn_fsb S m usp ART0 Hsp) as FW.
  pose proof (fsb_keep_of_pair (lay S) _ m m' MU FW) as FK.
  assert (PR : rt_pres (live S) (frames S) usp m m').
  { intros a Ha. apply MU. exact (fn_client S m usp ART0 Hsp _ Ha). }
  pose proof (geo_of_ART S m ART0) as (LOg & _).
  pose proof (fg_facts (lay S) LOg) as (_ & _ & _ & _ & (PR0 & _ & PR2 & _ & PR4) & _ & _ & (TG0 & _ & TG2 & _ & TG4) & _ & _).
  assert (DK : drv_keep m m').
  { apply (drv_keep_munch _ m m' MU); cbn [disjoint_from]; unfold SEGTOP_A in *; repeat split; lia. }
  pose proof (fn_ART S m usp ART0 Hsp m' MU WM IS' TB) as HA'.
  split; [split; [|split; [exact MI | split; [exact WM | exact ST']]]|].
  - split; [exact (rtb_carry_w S S g m m' _ HB HA' FR eq_refl MU WM (fsb_miss_of_pair _ _ FW))|].
    split; [exact HL| exact (drv_consts_keep S m m' HD DK HA')].
  - exact (rtb_pres_k S g m m' usp HB FK PR).
Qed.
