(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the stack floor raised to the 0x5D0000 bytes below sp that the launch guarantees ([STACK_GAP])). *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_atpointer/proofs/lib/A/D_tr3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 121 of its 203 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzADrv/D_tr3G.v of this fuzz target, with its module paths changed; 84 of its 141 lines of code are new or changed and 146 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_rlkit B.D_trpro B.D_trwalk B.D_trdefs B.D_tr1 B.D_tr2 B.D_tr3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.SoLines GzA.RzCPSI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.IcptVpB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_trwalkG GzBDrv.D_tr2G GzBDrv.D_tr3G GzBDrv.D_tr2GW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** A list of words read as its first word and the rest. *)
Lemma words_split_surj : forall p : list bool * list (list bool), exists ws, (hd [] ws, tl ws) = p.
Proof. intros [w ws]. exists (w :: ws). reflexivity. Qed.

Section Tr3GW.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis FUZZ : fuzz_one_gW RT OUT_rep ERR_rep IO_FP LIB rc_of_w fs_of_w FSOK.
Hypothesis VPRL : GzB.IcptVpB.vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis RC01 : forall d FS w, rc_of_w d FS w = 0 \/ rc_of_w d FS w = -1.
Hypothesis FSOK_of : forall d FS w, FSOK FS -> FSOK (fs_of_w d FS w).
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Notation TLOOPg' := (TLOOPg RT OUT_rep ERR_rep XENV XENV_FP LIB).
Local Notation TFREEg' := (TFREEg RT OUT_rep ERR_rep XENV LIB).

(** The calls after the first: no event (each line only fills the buffer), one word per call. *)
Lemma tr_later_gW : forall pl n k fs L usp buf cap x0 x1 x2 x3 x4 x5 x6 x7, FSOK fs ->
  Z.to_nat k = n -> 1 <= k <= 4 -> zlength L + 3 * k <= 1000 ->
  cpsIE bsegs (TLOOPg' fs pl k (so_lines_l L) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7) (fun _ : list (list bool) => [])
    (fun ws => TFREEg' (fs_iterW fs_of_w pl n fs ws) (so_lines_l (L ++ gz_linesW rc_of_w fs_of_w pl n fs ws))
                 usp buf cap x0 x1 x2 x3 x4 x5 x6 x7).
Proof using AF AF_DRV FUZZ VPRL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros pl. induction n as [|n IH]; intros k fs L usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 HFS Hn Hk HL; [lia|].
  assert (HSO : so_room k (so_lines_l L)) by (right; exists L; split; [exact HL| reflexivity]).
  pose proof (tr_iter_gW RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB rc_of_w fs_of_w FSOK AF AF_DRV FUZZ VPRL RC01 OUT_loc
                ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR fs pl k (so_lines_l L) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 HFS HSO)
    as ITER.
  assert (REST : forall w, cpsIE bsegs
      (fun c => (1 < k /\ TLOOPg' (fs_of_w pl fs w) pl (k - 1) (emit_next (so_lines_l L) (dec_line (rc_of_w pl fs w)))
                                 usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c)
             \/ (k = 1 /\ TFREEg' (fs_of_w pl fs w) (emit_next (so_lines_l L) (dec_line (rc_of_w pl fs w)))
                                 usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c))
      (fun _ : list (list bool) => [])
      (fun ws' => TFREEg' (fs_iterW fs_of_w pl n (fs_of_w pl fs w) ws')
                    (so_lines_l ((L ++ dec_line (rc_of_w pl fs w)) ++ gz_linesW rc_of_w fs_of_w pl n (fs_of_w pl fs w) ws'))
                    usp buf cap x0 x1 x2 x3 x4 x5 x6 x7)).
  { intros w T c [(K1 & HLp)|(K1 & HF)] Hk'.
    - pose proof (dec_line_len (rc_of_w pl fs w) (RC01 pl fs w)) as LL.
      refine (IH (k - 1) (fs_of_w pl fs w) (L ++ dec_line (rc_of_w pl fs w)) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7
                (FSOK_of pl fs w HFS) ltac:(lia) ltac:(lia) _ T c HLp Hk').
      unfold zlength in *. rewrite length_app, Nat2Z.inj_add. lia.
    - assert (n = 0%nat) by lia. subst n. cbn [fs_iterW gz_linesW] in Hk'. rewrite app_nil_r in Hk'.
      exact (cpsIE_of_cpsE bsegs [] _ _ [] (cpsE_nil bsegs _ _ (cps_refl bsegs _)) T c HF Hk'). }
  pose proof (cpsIE_seq bsegs [] _ _ _ _ _ ITER REST) as SEQ.
  pose proof (cpsIE_pull bsegs (fun ws : list (list bool) => (hd [] ws, tl ws)) _ _ _ words_split_surj SEQ) as PULL.
  apply (cpsIE_ext bsegs _ _ _ _ _ PULL).
  - intros ws. cbn [fst snd]. rewrite app_nil_r. reflexivity.
  - intros ws c Hc. cbv beta in Hc. cbn [fst snd] in Hc. cbn [fs_iterW gz_linesW]. rewrite <- app_assoc in Hc. exact Hc.
Qed.

(** target_run over gzio's harness at may-fail: the first call's line (its word), then the others into the buffer,
    back to its frame at the file system the calls leave. *)
Theorem target_run_cpsE_gW : forall fs (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
    (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  FSOK fs ->
  TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  cpsIE bsegs (ASTA RT Σ (PMfd fds0 fs)
               (eq (entry_st (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
                     (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc e_target_run m)))
    (fun ws => evw 1 (dec_line (rc_of_w (map bv_unsigned payload) fs (hd [] ws))))
    (fun ws => TRET RT OUT_rep ERR_rep XENV LIB (fs_iterW fs_of_w (map bv_unsigned payload) (Z.to_nat (tr_calls L c0b)) fs ws)
       (so_lines_l (gz_linesW rc_of_w fs_of_w (map bv_unsigned payload) (Z.to_nat (tr_calls L c0b) - 1)
                      (fs_of_w (map bv_unsigned payload) fs (hd [] ws)) (tl ws)))
       usp buf cap x0 x1 x2 x3 x4 x5).
Proof using AF AF_DRV MAL FRE FRN MCP FUZZ VPRL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros fs Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m HFS HP.
  pose proof (tr_calls_range L c0b) as TCR.
  set (pl := map bv_unsigned payload).
  set (k := tr_calls L c0b) in *.
  eapply cps_cpsIE; [exact (tr_start RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV MAL MCP OUT_loc ERR_loc XENV_loc LIB_loc
                              IO_img XENV_img XTR Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5
                              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m HP)|].
  intros T c HL0 Hk0.
  pose proof (TLOOPg_of RT OUT_rep ERR_rep XENV XENV_FP LIB AF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL0) as HL. clear HL0.
  fold pl in HL. fold k in HL.
  pose proof (tr_iter_gW RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB rc_of_w fs_of_w FSOK AF AF_DRV FUZZ VPRL RC01 OUT_loc
                ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR fs pl k stdout_init usp buf cap x0 x1 x2 x3 x4 x5 s6 s7 HFS
                (or_introl eq_refl)) as ITER.
  assert (REST : forall w, cpsIE bsegs
      (fun c => (1 < k /\ TLOOPg' (fs_of_w pl fs w) pl (k - 1) (emit_next stdout_init (dec_line (rc_of_w pl fs w)))
                                 usp buf cap x0 x1 x2 x3 x4 x5 s6 s7 c)
             \/ (k = 1 /\ TFREEg' (fs_of_w pl fs w) (emit_next stdout_init (dec_line (rc_of_w pl fs w)))
                                 usp buf cap x0 x1 x2 x3 x4 x5 s6 s7 c))
      (fun _ : list (list bool) => [])
      (fun ws' => TRET RT OUT_rep ERR_rep XENV LIB (fs_iterW fs_of_w pl (Z.to_nat k - 1) (fs_of_w pl fs w) ws')
                    (so_lines_l (gz_linesW rc_of_w fs_of_w pl (Z.to_nat k - 1) (fs_of_w pl fs w) ws'))
                    usp buf cap x0 x1 x2 x3 x4 x5)).
  { intros w T' c' [(K1 & HL1)|(K1 & HF)] Hk'.
    - assert (EK : Z.to_nat (k - 1) = (Z.to_nat k - 1)%nat) by lia. rewrite <- EK in Hk'.
      exact (cpsIE_cps bsegs _ _ _ _
               (tr_later_gW pl (Z.to_nat (k - 1)) (k - 1) (fs_of_w pl fs w) [] usp buf cap x0 x1 x2 x3 x4 x5 s6 s7
                  (FSOK_of pl fs w HFS) eq_refl ltac:(lia) ltac:(unfold zlength; cbn [length Z.of_nat]; lia))
               (fun ws' => tr_end_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF FRE FRN OUT_loc ERR_loc XENV_loc LIB_loc
                             IO_img XENV_img _ _ usp buf cap x0 x1 x2 x3 x4 x5 s6 s7)
               T' c' HL1 Hk').
    - rewrite K1 in Hk'. cbn [Z.to_nat Pos.to_nat fs_iterW gz_linesW Nat.sub] in Hk'.
      exact (cpsIE_of_cpsE bsegs [] _ _ []
               (cpsE_nil bsegs _ _ (tr_end_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF FRE FRN OUT_loc ERR_loc XENV_loc
                                      LIB_loc IO_img XENV_img (fs_of_w pl fs w) (so_lines_l []) usp buf cap x0 x1 x2 x3 x4 x5 s6 s7))
               T' c' HF Hk'). }
  pose proof (cpsIE_seq bsegs [] _ _ _ _ _ ITER REST) as SEQ.
  pose proof (cpsIE_pull bsegs (fun ws : list (list bool) => (hd [] ws, tl ws)) _ _ _ words_split_surj SEQ) as PULL.
  refine (cpsIE_ext bsegs _ _ _ _ _ PULL _ _ T c HL Hk0).
  - intros ws. cbn [fst snd]. rewrite app_nil_r. reflexivity.
  - intros ws c' Hc. cbv beta in Hc. cbn [fst snd] in Hc.
    rewrite (fs_iterW_pred fs_of_w pl (Z.to_nat k) fs ws) by lia. exact Hc.
Qed.

End Tr3GW.
