(** * MgH.MgBridges4 — minigzip S2 (       ): the two snprintf callee shapes (MgCallees2's [mgc_snprintf_ss],
    [mgc_snprintf_s]), discharged from MgSnpD's [snprintf_snD_proof] (       's P/F_snprintf_sn at 0x28cb4 with the
    destination in the caller's frame) and the env / frame through [MgU.MgH.MgBridges2.bridge_munch] at X = the buffer.
    No model step: the model returns the count. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge Ceiling Frame ITree ITreeLeaf
  MonadX Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio Prog PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vsnprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_snprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_vsnprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_vfprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PFetchGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzBridgesOW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBridgesRW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzGhost.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgEnvKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgBridges.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgBridges2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgVsnD.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgSnpD.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** "%s%s" with its NUL, and its pieces at two strings (F_snprintf_sn's pieces_sss, two conversions). *)
Definition snp_fmt_ss : list Z := [37; 115; 37; 115; 0].

Local Ltac zl_decide :=
  repeat (first [ progress (change (zlength (@nil Z)) with 0)
                | progress (rewrite ?orb_true_r)
                | match goal with
                  | |- context [?a <? ?b] =>
                      first [ replace (a <? b) with false by (symmetry; apply Z.ltb_ge; unfold zlength in *; lia)
                            | replace (a <? b) with true by (symmetry; apply Z.ltb_lt; unfold zlength in *; lia) ]
                  | |- context [?a <=? ?b] =>
                      first [ replace (a <=? b) with false by (symmetry; apply Z.leb_gt; unfold zlength in *; lia)
                            | replace (a <=? b) with true by (symmetry; apply Z.leb_le; unfold zlength in *; lia) ]
                  end ]; cbn).

Lemma pieces_ss : forall FPP s1 s2, zlength s1 + zlength s2 < PrintfModel.INT_MAX ->
  printf_pieces_f FPP snp_fmt_ss [PA_s s1; PA_s s2] = Some ([[]; []; s1; []; []; s2], zlength s1 + zlength s2).
Proof.
  intros FPP s1 s2 Hs.
  assert (H1 : 0 <= zlength s1) by (unfold zlength; lia). assert (H2 : 0 <= zlength s2) by (unfold zlength; lia).
  unfold printf_pieces_f, snp_fmt_ss. cbn. change (zlength (@nil Z)) with 0. cbn.
  rewrite !firstn_all2 by (unfold zlength in *; lia).
  unfold tail_pieces, pad_pieces. cbn. zl_decide.
  f_equal. f_equal. unfold zlength in *. lia.
Qed.

Lemma fp_calls_ss : forall s1 s2, fp_calls (length snp_fmt_ss) snp_fmt_ss [PA_s s1; PA_s s2] = [].
Proof. intros s1 s2. reflexivity. Qed.

Lemma snp_fmt_ss_range : Forall (fun c => 0 <= c < 256) snp_fmt_ss.
Proof. repeat (apply Forall_cons; [lia|]). apply Forall_nil. Qed.
Lemma snp_fmt_s_range : Forall (fun c => 0 <= c < 256) snp_fmt_s.
Proof. repeat (apply Forall_cons; [lia|]). apply Forall_nil. Qed.

(** After musl's snprintf of [out] into an n-byte buffer it fits: the text and its NUL, then the old tail. *)
Lemma dst_after : forall (m : mem) (D : Z) (out : list Z) (n : Z) (jd : list byte),
  zlength out <= n - 1 -> 1 <= n ->
  rw_cells usegs m D [CB (Z.to_nat (Z.min (n - 1) (zlength out))) (firstn (Z.to_nat (Z.min (n - 1) (zlength out)))
                                                                    (MgU.P.Printf_lib.zb out));
                      C1 (Z_to_bv 8 0);
                      CB (Z.to_nat (n - 1 - Z.min (n - 1) (zlength out)))
                         (skipn (S (Z.to_nat (Z.min (n - 1) (zlength out)))) jd)] ->
  exists j, rw_cells usegs m D [CB (length (out ++ [0])) (to_bytes (out ++ [0])); CB (Z.to_nat n - length (out ++ [0])) j].
Proof.
  intros m D out n jd Hl Hn H.
  replace (Z.min (n - 1) (zlength out)) with (zlength out) in H by lia.
  unfold zlength in H, Hl. rewrite Nat2Z.id in H.
  rewrite firstn_all2 in H by (unfold MgU.P.Printf_lib.zb; rewrite length_map; lia).
  exists (skipn (S (length out)) jd).
  destruct H as [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (_ & _ & H3 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [unfold to_bytes; rewrite length_map; reflexivity|].
    split; [rewrite H3, length_app; cbn [length]; lia | exact I].
  - cbn [cells_bytes cbytes] in Hb |- *.
    replace (to_bytes (out ++ [0])) with (MgU.P.Printf_lib.zb out ++ [Z_to_bv 8 0])
      by (unfold to_bytes, MgU.P.Printf_lib.zb; rewrite map_app; reflexivity).
    rewrite <- app_assoc. exact Hb.
  - cbn [cells_size csize] in Hw |- *. rewrite length_app. cbn [length].
    lazymatch type of Hw with wr_at _ _ _ ?a => lazymatch goal with |- wr_at _ _ _ ?b =>
      replace b with a by lia; exact Hw end end.
Qed.

Section Br4.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The common tail: after the raw snprintf, the env and the frame at X = the buffer. *)
Lemma snp_env_after : forall (c : gcl) (s : GSt) (m m' : mem) (sp tp : word) (lo D : Z),
  genvW c s m [] sp tp lo -> bv_unsigned sp <= D -> D + 1024 <= cl_B c ->
  munch [(lo, bv_unsigned sp); (D, D + 1024)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  stk usegs m' lo (bv_unsigned sp) ->
  genvW c s m' [] sp tp lo /\ gframeW c s s m m' sp [(D, D + 1024)].
Proof.
  intros c s m m' sp tp lo D Henv HspD HDB MU WM MI' ST'.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT.
  pose proof Henv as Henv0. apply genvW_genv in Henv0. destruct Henv0 as [E Hloc].
  pose proof E as (HR & Hrel & Hax & HspB & HB62 & Hst0 & HloS & Hac & Hgt & (errv & Herrno) & Htp & Hmi0 & Hgfd
                   & H47).
  assert (WOK : Forall (rclient_write_ok (oblocks [] ++ cl_LB c)) [(lo, bv_unsigned sp); (D, D + 1024)]).
  { apply Forall_cons; [left; cbn [fst]; lia|]. apply Forall_cons; [left; cbn [fst]; lia| constructor]. }
  assert (OUT : forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI
                           \/ LOCALE_CELL <= a < LOCALE_CELL + 8) ->
                outside [(lo, bv_unsigned sp); (D, D + 1024)] a).
  { intros a Ha. cbn [outside]. unfold RAUXV_CELL, RELRO_LO, RELRO_HI, LOCALE_CELL, RATP in *.
    repeat split; lia. }
  assert (KEPT : forall a, gkept c (bv_unsigned sp) a -> outside [(D, D + 1024)] a ->
                 outside [(lo, bv_unsigned sp); (D, D + 1024)] a).
  { intros a Hk Ho. destruct (gkept_split c s m [] sp tp lo a Henv Hk) as [Ha|Ha];
      cbn [outside] in *; destruct Ho as [Ho _]; repeat split; lia. }
  assert (Herr2 : exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]).
  { exists errv. rewrite NTP in Herrno |- *. apply (rw_cells_transport usegs _ m m' _ _ Herrno MU WM).
    cbn [disjoint_from cells_size csize Nat.add]. rewrite unsigned_lit by (unfold RATP; lia).
    unfold RATP. split; [lia| split; [lia| exact I]]. }
  exact (bridge_munch c s s m m' [] sp tp lo _ [(D, D + 1024)] Henv MU WM MI' WOK OUT KEPT ST' Herr2 eq_refl
           (rd_keepW_refl s)).
Qed.

(** snprintf(D, 1024, "%s", P), P in rodata, D in the caller's frame. *)
Theorem mgc_snprintf_s_ok : mgc_snprintf_s SNP_DEPTH.
Proof.
  intros D P bs st0 Hbl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & (j & Hj) & HspD & HDB & -> & -> & -> & Hro & Hslk & ->) Hlo Hsp Hfc. subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. unfold zlen in Hbl.
  unfold SNP_DEPTH, VSN_DEPTH, VF_DEPTH in Hlo.
  destruct (ro_path_at m P bs Hmi Hro Hslk) as (sl & HPb & Hpad & HP1 & HPt & Hnn).
  assert (Lb : length (bytes_of bs) = length bs) by (unfold bytes_of; apply length_map).
  rewrite Lb in Hpad, HPt.
  pose proof (snprintf_snD_proof FPP_none) as SN. unfold snprintf_snD_stmt in SN. cbv zeta in SN.
  apply implM_ret.
  eapply evt_mono.
  { eapply SN with (Sd := D) (n := 1024) (A := FMT_S) (jd := j) (fmt := snp_fmt_s) (args := [PA_s bs])
      (lo := lo) (canary := rr_guard); clear SN.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact Hj.
    - lia.
    - right. unfold GLOBALS_TOP. lia.
    - right. lia.
    - lia.
    - apply MgU.P.F_vsnprintf.fmt_bytes_at; [exact Hmi | vm_compute; reflexivity | unfold FMT_S; lia
                                      | unfold FMT_S; vm_compute; discriminate].
    - exact snp_fmt_s_range.
    - vm_compute. reflexivity.
    - cbn [args_ok]. split; [| exact I]. cbn [arg_ok]. rewrite unsigned_lit by lia.
      exists sl. unfold zlength, MgU.P.F_vfprintf.VF_FRAME.
      split; [exact HPb|]. split; [exact (proj2 Hro)|]. split; [exact Hpad|]. split; [lia|].
      split; [left; lia|]. split; [left; lia|]. split; [left; lia| left; lia].
    - cbn [args_off arg_off]. split; [| exact I]. rewrite unsigned_lit by lia. unfold zlength. left.
      pose proof (Z.mod_pos_bound (- (P + Z.of_nat (length bs) + 1)) 8 ltac:(lia)). lia.
    - apply pieces_s. unfold zlength, PrintfModel.INT_MAX. lia.
    - cbn [concat app]. rewrite app_nil_r. unfold SN_CAP, zlength. lia.
    - rewrite fp_calls_s. apply Forall_nil.
    - exact Hst.
    - unfold SNP_DEPTH, VSN_DEPTH, VF_DEPTH. lia.
    - unfold GLOBALS_TOP. lia.
    - lia.
    - exact (genvW_ssp _ _ _ _ _ _ _ Henv).
    - exact Hmi.
    - exact Hfc.
    - unfold FMT_S. lia.
    - unfold FMT_S, STATIC_SPLIT, snp_fmt_s, zlength. cbn [length Z.of_nat]. lia. }
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & Ems & MU & WM
              & MI' & Hfc' & HF & ST' & DST' & SSP').
  replace (concat [[]; []; bs]) with bs in DST' by (cbn [concat app]; rewrite app_nil_r; reflexivity).
  destruct (dst_after m' D bs 1024 j ltac:(unfold zlength; lia) ltac:(lia) DST') as (j' & Hj').
  destruct (snp_env_after c s m m' sp tp lo D Henv HspD HDB MU WM MI' ST') as [Henv' Hfr].
  unfold gz_post. exists u0, u1, u2, (wz (zlength bs)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', m'.
  split; [exact Ems|]. split; [exact Hfc'|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil|]. split; [reflexivity|]. exists j'. exact Hj'.
Qed.

(** snprintf(D, 1024, "%s%s", P1, P2), both strings in rodata, D in the caller's frame. *)
Theorem mgc_snprintf_ss_ok : mgc_snprintf_ss SNP_DEPTH.
Proof.
  intros D P1 P2 bs1 bs2 st0 Hbl. unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Es & (j & Hj) & HspD & HDB & -> & -> & -> & Hro1 & Hslk1 & -> & Hro2 & Hslk2 & ->) Hlo Hsp Hfc. subst st0.
  pose proof gW_env_laws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono
                             & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  destruct (genvW_nums _ _ _ _ _ _ _ Henv) as (NGT & NAC & NLO & NB & NB62 & N47 & NTP).
  unfold GLOBALS_TOP in NGT. unfold zlen in Hbl.
  unfold SNP_DEPTH, VSN_DEPTH, VF_DEPTH in Hlo.
  destruct (ro_path_at m P1 bs1 Hmi Hro1 Hslk1) as (sl1 & HPb1 & Hpad1 & HP11 & HPt1 & Hnn1).
  destruct (ro_path_at m P2 bs2 Hmi Hro2 Hslk2) as (sl2 & HPb2 & Hpad2 & HP12 & HPt2 & Hnn2).
  assert (Lb1 : length (bytes_of bs1) = length bs1) by (unfold bytes_of; apply length_map).
  assert (Lb2 : length (bytes_of bs2) = length bs2) by (unfold bytes_of; apply length_map).
  rewrite Lb1 in Hpad1, HPt1. rewrite Lb2 in Hpad2, HPt2.
  pose proof (snprintf_snD_proof FPP_none) as SN. unfold snprintf_snD_stmt in SN. cbv zeta in SN.
  apply implM_ret.
  eapply evt_mono.
  { eapply SN with (Sd := D) (n := 1024) (A := FMT_SS) (jd := j) (fmt := snp_fmt_ss) (args := [PA_s bs1; PA_s bs2])
      (lo := lo) (canary := rr_guard); clear SN.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact Hj.
    - lia.
    - right. unfold GLOBALS_TOP. lia.
    - right. lia.
    - lia.
    - apply MgU.P.F_vsnprintf.fmt_bytes_at; [exact Hmi | vm_compute; reflexivity | unfold FMT_SS; lia
                                      | unfold FMT_SS; vm_compute; discriminate].
    - exact snp_fmt_ss_range.
    - vm_compute. reflexivity.
    - cbn [args_ok]. split; [| split; [| exact I]]; cbn [arg_ok]; rewrite unsigned_lit by lia.
      + exists sl1. unfold zlength, MgU.P.F_vfprintf.VF_FRAME.
        split; [exact HPb1|]. split; [exact (proj2 Hro1)|]. split; [exact Hpad1|]. split; [lia|].
        split; [left; lia|]. split; [left; lia|]. split; [left; lia| left; lia].
      + exists sl2. unfold zlength, MgU.P.F_vfprintf.VF_FRAME.
        split; [exact HPb2|]. split; [exact (proj2 Hro2)|]. split; [exact Hpad2|]. split; [lia|].
        split; [left; lia|]. split; [left; lia|]. split; [left; lia| left; lia].
    - cbn [args_off arg_off]. split; [| split; [| exact I]]; rewrite unsigned_lit by lia; unfold zlength; left.
      + pose proof (Z.mod_pos_bound (- (P1 + Z.of_nat (length bs1) + 1)) 8 ltac:(lia)). lia.
      + pose proof (Z.mod_pos_bound (- (P2 + Z.of_nat (length bs2) + 1)) 8 ltac:(lia)). lia.
    - apply pieces_ss. unfold zlength, PrintfModel.INT_MAX. lia.
    - cbn [concat app]. rewrite app_nil_r. unfold SN_CAP, zlength. rewrite length_app. lia.
    - rewrite fp_calls_ss. apply Forall_nil.
    - exact Hst.
    - unfold SNP_DEPTH, VSN_DEPTH, VF_DEPTH. lia.
    - unfold GLOBALS_TOP. lia.
    - lia.
    - exact (genvW_ssp _ _ _ _ _ _ _ Henv).
    - exact Hmi.
    - exact Hfc.
    - unfold FMT_SS. lia.
    - unfold FMT_SS, STATIC_SPLIT, snp_fmt_ss, zlength. cbn [length Z.of_nat]. lia. }
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & Ems & MU & WM
              & MI' & Hfc' & HF & ST' & DST' & SSP').
  replace (concat [[]; []; bs1; []; []; bs2]) with (bs1 ++ bs2) in DST'
    by (cbn [concat app]; rewrite app_nil_r; reflexivity).
  destruct (dst_after m' D (bs1 ++ bs2) 1024 j ltac:(unfold zlength; rewrite length_app; lia) ltac:(lia) DST')
    as (j' & Hj').
  rewrite <- app_assoc in Hj'.
  destruct (snp_env_after c s m m' sp tp lo D Henv HspD HDB MU WM MI' ST') as [Henv' Hfr].
  unfold gz_post.
  exists u0, u1, u2, (wz (zlength bs1 + zlength bs2)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', m'.
  split; [exact Ems|]. split; [exact Hfc'|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil|]. split; [reflexivity|]. exists j'. exact Hj'.
Qed.

End Br4.
