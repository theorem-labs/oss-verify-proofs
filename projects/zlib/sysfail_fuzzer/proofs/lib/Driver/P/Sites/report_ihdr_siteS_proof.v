(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A_rihL.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame SSpInv ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RihLinesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepRih_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require A_noteGO.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require report_siteGPS_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import report_ihdr_walkS report_ihdr_siteS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rih_cells := LibRepRih_r2.rih_cells_r2.
#[local] Abbreviation rih_buf := LibRepRih_r2.rih_buf_r2.

Section RihSiteS.
Context {rc : runConstT}.

 
 
 
Lemma vnotes_d_S_snoc : forall ls l d, vnotes_d_S (ls ++ [l]) d = vnote_d_S true l (vnotes_d_S ls d).
Proof. intros. unfold vnotes_d_S. rewrite fold_left_app. reflexivity. Qed.
Lemma vnotes_vmc_S_snoc : forall ls l c,
  vnotes_vmc_S (ls ++ [l]) c = vnote_vmc_f_S true l (vnotes_vmc_S ls c) (zlength l) (vnote_emitted_S (vnotes_vmc_S ls c) (zlength l)).
Proof. intros. unfold vnotes_vmc_S. rewrite fold_left_app. reflexivity. Qed.

Lemma vnote_d_S_out_bytes : forall l (d : DS), d_out_bytes (vnote_d_S true l d) = d_out_bytes d + zlength l.
Proof. intros l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; reflexivity. Qed.
Lemma vnote_d_S_t : forall l (d : DS), d_t (vnote_d_S true l d) = d_t d.
Proof. intros l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; reflexivity. Qed.

Lemma vnotes_S_out_bytes : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes (vnotes_d_S ls d) <= d_out_bytes d + 239 * Z.of_nat (length ls).
Proof.
  induction ls as [|l ls IH]; intros d HF; [cbn; lia|]. inversion HF as [|? ? H1 H2]; subst.
  unfold vnotes_d_S in *. cbn [fold_left length]. pose proof (IH (vnote_d_S true l d) H2) as X. rewrite vnote_d_S_out_bytes in X. lia.
Qed.
Lemma vnotes_d_S_t : forall ls (d : DS), d_t (vnotes_d_S ls d) = d_t d.
Proof. induction ls as [|l ls IH]; intros d; [reflexivity|]. unfold vnotes_d_S in *. cbn [fold_left]. rewrite IH. apply vnote_d_S_t. Qed.

 
 
 
Lemma rih_note_line_lenS : forall g, 0 <= gzh_time g < 2^64 -> 0 <= gzh_extra_len g < 2^32 -> 1 <= zlength (rih_note_line g) <= 239.
Proof.
  intros g T X. unfold rih_note_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length (gzh_time g)) as L1. pose proof (PA_model.udecZ_length (gzh_extra_len g)) as L2.
  pose proof (PA_model.sdecZ_length (gzh_done g)) as L3. pose proof (PA_model.sdecZ_length (gzh_text g)) as L4.
  pose proof (PA_model.sdecZ_length (gzh_xflags g)) as L5. pose proof (PA_model.sdecZ_length (gzh_os g)) as L6.
  pose proof (PA_model.sdecZ_length (gzh_hcrc g)) as L7.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (udecZ (gzh_time g)). generalize dependent (udecZ (gzh_extra_len g)).
  generalize dependent (sdecZ (gzh_done g)). generalize dependent (sdecZ (gzh_text g)). generalize dependent (sdecZ (gzh_xflags g)).
  generalize dependent (sdecZ (gzh_os g)). generalize dependent (sdecZ (gzh_hcrc g)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma rih_note_line_bytesS : forall g, Forall (fun ch => 0 <= ch < 256) (rih_note_line g).
Proof.
  intros. unfold rih_note_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

Lemma rih_mod64_mod32S : forall x, bv_unsigned (Z_to_bv 64 x) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.
 
Lemma rih_sx32_mod32S : forall x, bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 x)) mod 2^32 = x mod 2^32.
Proof.
  intros x. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32. rewrite rih_mod64_mod32S. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma rih_opt_okS : forall w o, Forall (fun l => zlength l <= 239) (rih_opt w o) /\ (length (rih_opt w o) <= 1)%nat.
Proof.
  intros w [bs|]; cbn [rih_opt length].
  - split; [| lia]. constructor; [| constructor]. unfold zlength. rewrite length_firstn. lia.
  - split; [constructor| lia].
Qed.

 
 
 
 
Definition rih_wokS (W : list (Z * Z)) : Prop :=
  Forall (fun iv => ATOP <= fst iv \/ (AddrPS.img_lo <= fst iv /\ snd iv <= AddrPS.img_hi
                                       /\ (snd iv <= PDSL_STATICS + 40 \/ PDSL_STATICS + 88 <= fst iv))) W.

Lemma rih_disjointS : forall (W : list (Z * Z)) A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof. induction W as [|[l h] W IH]; cbn; intros A n HF; [exact I|]. inversion HF; subst. split; [assumption| apply IH; assumption]. Qed.

Lemma rih_disj_heapS : forall W A n, rih_wokS W -> 0 <= n -> A + n <= ATOP -> (A + n <= AddrPS.img_lo \/ AddrPS.img_hi <= A) ->
  disjoint_from W A n.
Proof.
  intros W A n WOK N0 HA HI. apply rih_disjointS. eapply Forall_impl; [| exact WOK]. intros [lo hi] X. cbn [fst snd] in *. lia.
Qed.

Lemma rih_disj_staticsS : forall W k n, rih_wokS W -> 40 <= k -> k + n <= 88 -> 0 <= n ->
  disjoint_from W (PDSL_STATICS + k) n.
Proof.
  intros W k n WOK K1 K2 N0. pose proof ATOP_lo as AL. apply rih_disjointS. eapply Forall_impl; [| exact WOK].
  intros [lo hi] X. cbn [fst snd] in *. unfold PDSL_STATICS in *. lia.
Qed.

Lemma rih_buf_transportS : forall m m' W o p cap, rih_buf m o p cap -> munch W m m' -> rih_wokS W -> rih_buf m' o p cap.
Proof.
  intros m m' W [l|] p cap B MU WOK; [| exact B].
  destruct B as (P0 & PB & FB & CP & LL & HA & HI). refine (conj P0 (conj _ (conj FB (conj CP (conj LL (conj HA HI)))))).
  pose proof (zlength_nonneg' l) as ZL.
  eapply bytes_at_transport; [exact PB| exact MU|]. rewrite to_bytes_length. fold (zlength l).
  apply rih_disj_heapS; [exact WOK| unfold zlength in *; lia| exact HA| exact HI].
Qed.

Lemma rih_cells_transportS : forall m m' W t, rih_cells m t -> munch W m m' -> wmono psegsS m m' -> rih_wokS W -> rih_cells m' t.
Proof.
  intros m m' W t RC MU WM WOK.
  destruct RC as (h & e & n & c & emax & nmax & cmax & pad & IH & RCASE).
  exists h, e, n, c, emax, nmax, cmax, pad. split.
  { eapply rw_cells_transport; [exact IH| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply rih_disj_staticsS; [exact WOK| lia| lia| lia]. }
  destruct (zt_ihdr t =? 0); [exact RCASE|].
  destruct RCASE as (H0 & H8 & HA & HI & CT & CTI & CX & CO & CXL & CH & CD & RT & RTI & RX & RO & RXL & RH & RD & BE & BN & BC).
  assert (TR : forall k cs, 0 <= k -> k + Z.of_nat (cells_size cs) <= 80 -> rw_cells psegsS m (h + k) cs -> rw_cells psegsS m' (h + k) cs).
  { intros k cs K0 K1 Hc. eapply rw_cells_transport; [exact Hc| exact MU| exact WM|]. apply rih_disj_heapS; [exact WOK| lia| lia| lia]. }
  refine (conj H0 (conj H8 (conj HA (conj HI (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj RT (conj RTI (conj RX (conj RO (conj RXL (conj RH (conj RD (conj _ (conj _ _)))))))))))))))))))).
  - rewrite <- (Z.add_0_r h). apply TR; [lia| cbn; lia| rewrite Z.add_0_r; exact CT].
  - apply TR; [lia| cbn; lia| exact CTI].
  - apply TR; [lia| cbn; lia| exact CX].
  - apply TR; [lia| cbn; lia| exact CO].
  - apply TR; [lia| cbn; lia| exact CXL].
  - apply TR; [lia| cbn; lia| exact CH].
  - apply TR; [lia| cbn; lia| exact CD].
  - eapply rih_buf_transportS; [exact BE| exact MU| exact WOK].
  - eapply rih_buf_transportS; [exact BN| exact MU| exact WOK].
  - eapply rih_buf_transportS; [exact BC| exact MU| exact WOK].
Qed.

Lemma rih_wok_noteW_GS : forall F sp, sactx_ok F -> sp <= ac_sp F -> rih_wokS (noteW_GS F sp).
Proof.
  intros F sp AOK SP. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
  unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. unfold rih_wokS, noteW_GS, PDSL_STATICS. unfold S_V_OFF.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

Lemma rih_wok_stkS : forall F lo hi, sactx_ok F -> ac_lo F <= lo -> rih_wokS [(lo, hi)].
Proof.
  intros F lo hi AOK LO. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
  unfold rih_wokS. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil].
Qed.

Lemma rih_cells_peelS : forall m A c cs, rw_cells psegsS m A (c :: cs) -> rw_cells psegsS m A [c] /\ rw_cells psegsS m (A + Z.of_nat (cells_size [c])) cs.
Proof. intros m A c cs H. exact (proj1 (rw_cells_app psegsS m A [c] cs) H). Qed.

Lemma rih_ihdr_splitS : forall m A wh we wn wc wem wnm wcm pad,
  rw_cells psegsS m A [C8 wh; C8 we; C8 wn; C8 wc; C4 wem; C4 wnm; C4 wcm; CB 4 pad] ->
  rw_cells psegsS m A [C8 wh] /\ rw_cells psegsS m (A + 8) [C8 we] /\ rw_cells psegsS m (A + 16) [C8 wn]
  /\ rw_cells psegsS m (A + 24) [C8 wc] /\ rw_cells psegsS m (A + 32) [C4 wem] /\ rw_cells psegsS m (A + 36) [C4 wnm]
  /\ rw_cells psegsS m (A + 40) [C4 wcm].
Proof.
  intros m A wh we wn wc wem wnm wcm pad H.
  destruct (rih_cells_peelS _ _ _ _ H) as [H1 H']. change (Z.of_nat (cells_size [C8 wh])) with 8 in H'.
  destruct (rih_cells_peelS _ _ _ _ H') as [H2 H'']. change (Z.of_nat (cells_size [C8 we])) with 8 in H''. clear H'.
  destruct (rih_cells_peelS _ _ _ _ H'') as [H3 H']. change (Z.of_nat (cells_size [C8 wn])) with 8 in H'. clear H''.
  destruct (rih_cells_peelS _ _ _ _ H') as [H4 H'']. change (Z.of_nat (cells_size [C8 wc])) with 8 in H''. clear H'.
  destruct (rih_cells_peelS _ _ _ _ H'') as [H5 H']. change (Z.of_nat (cells_size [C4 wem])) with 4 in H'. clear H''.
  destruct (rih_cells_peelS _ _ _ _ H') as [H6 H'']. change (Z.of_nat (cells_size [C4 wnm])) with 4 in H''. clear H'.
  destruct (rih_cells_peelS _ _ _ _ H'') as [H7 _].
  replace (A + 8 + 8) with (A + 16) in H3 by lia. replace (A + 8 + 8 + 8) with (A + 24) in H4 by lia.
  replace (A + 8 + 8 + 8 + 8) with (A + 32) in H5 by lia. replace (A + 8 + 8 + 8 + 8 + 4) with (A + 36) in H6 by lia.
  replace (A + 8 + 8 + 8 + 8 + 4 + 4) with (A + 40) in H7 by lia.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 H7)))))).
Qed.

Lemma rih_frame_splitS : forall m S (wa wb x9 x8 x1 : word) (j : list byte) (frame : list cell),
  rw_cells psegsS m S ([C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1] ++ frame) ->
  rw_cells psegsS m S [C8 wa; C8 wb] /\ rw_cells psegsS m (S + 24) [C8 x9; C8 x8; C8 x1] /\ rw_cells psegsS m (S + 48) frame.
Proof.
  intros m S wa wb x9 x8 x1 j frame H.
  destruct (proj1 (rw_cells_app psegsS m S [C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1] frame) H) as [H6 Hf].
  change (Z.of_nat (cells_size [C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1])) with 48 in Hf.
  destruct (proj1 (rw_cells_app psegsS m S [C8 wa; C8 wb] [CB 8 j; C8 x9; C8 x8; C8 x1]) H6) as [H1 H4].
  change (Z.of_nat (cells_size [C8 wa; C8 wb])) with 16 in H4.
  destruct (rih_cells_peelS _ _ _ _ H4) as [_ H3]. change (Z.of_nat (cells_size [CB 8 j])) with 8 in H3.
  replace (S + 16 + 8) with (S + 24) in H3 by lia.
  exact (conj H1 (conj H3 Hf)).
Qed.

Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
Variable hp : option DslZlibS.zobj -> Z -> Prop.
Hypothesis LR_FRAME : LR_FRAME_lawS librep.
Hypothesis LR_VM : LR_VM_lawS librep.
Hypothesis LR_RIH : LibRepRih_r2.LR_RIH_stmt librep.
Hypothesis TW : towrite_stmt.


Let NOTE : note_siteGS_stmt := A_noteGO.note_siteGS_proof.
Let REPORT : report_siteGPS_stmt := report_siteGPS_proof.report_siteGPS_proof.
#[local] Abbreviation MINVC := (MemInvSc librep hp).

Lemma rih_minvc_miS : forall F (d : DS) st m c, MINVC F d st m c -> mem_inv psegsS m.
Proof.
  intros F d st m c MC.
  pose proof MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _ & _). exact MEMI.
Qed.

 
Lemma rih_cells_of_minvc : forall F (d : DS) st m c, MINVC F d st m c -> rih_cells m (d_t d).
Proof.
  intros F d st m c MC.
  pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & HP & _ & LR & _).
  exact (LR_RIH st (ac_lb F) m d (pws c) LA LBL LR HP).
Qed.

 
Lemma rih_presS_stk : forall F st LA LBL m m' lo hi,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> sactx_ok F -> munch [(lo, hi)] m m' -> wmono psegsS m m' ->
  ac_lo F <= lo -> hi <= ac_sp F - S_DS_FRAME -> presS F (winVS F) m m'.
Proof.
  intros F st LA LBL m m' lo hi HP AOK MU WM LO HI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  unfold pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, S_V_OFF, S_DS_FRAME in *.
  cbn [outside]. split; [| exact I].
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5). lia.
  - lia.
Qed.

 
Lemma rih_minvc_stkS : forall F (d : DS) st m m' c lo hi,
  sactx_ok F -> MINVC F d st m c ->
  munch [(lo, hi)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> ac_lo F <= lo -> hi <= ac_sp F - S_DS_FRAME ->
  stk psegsS m' (ac_lo F) (ac_sp F) ->
  MINVC F d st m' c /\ presS F (winVS F) m m'.
Proof.
  intros F d st m m' c lo hi AOK MC MU WM MI' LO HI STF'.
  pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME in *.
  assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
  { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply rih_disjointS.
    apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF; lia| apply Forall_nil]. }
  split.
  - eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m' [(lo, hi)] c c LA LBL);
      try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact CBK| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact GZ| exact AOK| exact MU| exact WM
                | exact MI'| exact STF'| exact V'| reflexivity].
    all: try (eapply arena_chain_blocks_of; exact CH).
    all: try (unfold wbelow; apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF; lia| apply Forall_nil]).
    all: unfold zlength in *; lia.
  - exact (rih_presS_stk F st LA LBL m m' lo hi HP AOK MU WM LO HI).
Qed.

 
Definition rihMS (F : actxS) (sp : Z) (d0 : DS) (c0 : vmc) (m0 : mem) (frame : list cell) (t : DslZlibS.zt) (pc : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ls : list (list Z)) : unit * DS -> PState -> machine_state -> Prop :=
  fun r st' ms' => exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 wa wb : word) (j : list byte) (FR' : bvmap 5 word)
                          (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra (wz (sp + -48)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz (ac_sp F + S_V_OFF)) (wz PDSL_STATICS)
                 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (wz pc) fc' None m' (seg_rom psegsS)
    /\ frm0 fc' /\ snd r = vnotes_d_S ls d0 /\ MINVC F (snd r) st' m' (vnotes_vmc_S ls c0)
    /\ rw_cells psegsS m' (sp + -48) ([C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1] ++ frame)
    /\ rih_cells m' t
    /\ presS F (winVS F) m0 m' /\ munch (noteW_GS F sp) m0 m' /\ wmono psegsS m0 m'.

 
Lemma rihMS_step : forall F sp (d0 : DS) c0 m0 frame t (pc : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) ls ls' l
    (d1 : DS) c1 m1 (wa wb : word) (j : list byte) r st2 ms2,
  sactx_ok F -> sp <= ac_sp F -> ls' = ls ++ [l] -> d1 = vnotes_d_S ls d0 -> c1 = vnotes_vmc_S ls c0 -> ret_pc (wz pc) = wz pc ->
  rih_cells m1 t -> presS F (winVS F) m0 m1 -> munch (noteW_GS F sp) m0 m1 -> wmono psegsS m0 m1 ->
  noteG_postS librep hp F (sp + -48) d1 c1 l m1
    ([C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1] ++ frame) (wz pc) (wz (ac_sp F + S_V_OFF)) (wz PDSL_STATICS)
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r st2 ms2 ->
  rihMS F sp d0 c0 m0 frame t pc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ls' r st2 ms2.
Proof.
  intros until ms2. intros AOK SPL -> -> -> RPC RC1 PR1 MU1 WM1 PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & D2 & MC2 & FR2 & PR2 & MU2 & WM2).
  exists (wz pc), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, wa, wb, j, FR', fc', m'.
  split; [rewrite RPC; reflexivity|]. split; [exact FRM'|].
  rewrite vnotes_d_S_snoc, vnotes_vmc_S_snoc. split; [exact D2|]. split; [exact MC2|]. split; [exact FR2|].
  split; [eapply rih_cells_transportS; [exact RC1| exact MU2| exact WM2| apply rih_wok_noteW_GS; [exact AOK| lia]]|].
  split; [eapply presS_trans; [exact PR1| exact PR2]|].
  split; [| eapply wmono_trans; [exact WM1| exact WM2]].
  eapply munch_trans; [exact MU1|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp, noteW_GS; cbn [outside]; intros; lia.
Qed.

 
Lemma rih_stk_back : forall F m m1 sp (cs : list cell),
  stk psegsS m (ac_lo F) (sp + -48) -> stk psegsS m sp (ac_sp F) -> ac_lo F <= sp + -48 -> sp <= ac_sp F ->
  munch [(sp + -48, sp)] m m1 -> wmono psegsS m m1 -> rw_cells psegsS m1 (sp + -48) cs -> Z.of_nat (cells_size cs) = 48 ->
  stk psegsS m1 (ac_lo F) (ac_sp F).
Proof.
  intros F m m1 sp cs S48 SHI L1 L2 MU WM FR SZ.
  assert (S0 : stk psegsS m1 (ac_lo F) (sp + -48)) by (eapply stk_transport_disjoint; [exact S48| exact MU| exact WM| cbn; lia]).
  pose proof (stk_release psegsS m1 (ac_lo F) (sp + -48) _ S0 FR ltac:(lia)) as X. rewrite SZ in X.
  replace (sp + -48 + 48) with sp in X by lia.
  assert (S1 : stk psegsS m1 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SHI| exact MU| exact WM| cbn; lia]).
  exact (stk_merge _ _ _ _ _ X S1 ltac:(lia)).
Qed.

Lemma report_ihdr_siteS_proof_body : report_ihdr_siteS_body librep hp.
Proof.
  unfold report_ihdr_siteS_body.
  intros F sp d st m c frame x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
         AOK MI FRM FSZ SP16 SPV3 DEP OBR FRM0.
  pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold S_RIH_DEPTH, S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME, S_VNOTE_DEPTH in *.
  pose proof (rih_cells_of_minvc F d st m c MI) as RC.
  destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
  destruct (stk_carve psegsS m (ac_lo F) sp 48 STlo ltac:(lia)) as [ST48 [jk FR48]].
  replace (sp - Z.of_nat 48) with (sp + -48) in ST48, FR48 by lia.
  pose proof RC as RC0. destruct RC as (h & e & n & cc & emax & nmax & cmax & pad & IH & RCASE).
  pose proof (rih_ihdr_splitS _ _ _ _ _ _ _ _ _ _ IH) as (IH0 & IH8 & IH16 & IH24 & IH32 & IH36 & IH40).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget.
  apply implMD_pure_bind. cbn [fst snd].
  destruct (zt_ihdr (d_t d) =? 0) eqn:IZ.
  -  
    try rewrite IZ in RCASE. subst h.
    apply implMD_ret.
    eapply (tr_RIS0z _ sp jk m FR fc x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 480))
              x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      [exact SP16| lia| exact MEMI| exact FR48| exact IH0|].
    intros m1 j1 MU1 WM1 MI1 FR1.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F))
      by (eapply (rih_stk_back F m m1 sp); [exact ST48| exact SThi| lia| lia| exact MU1| exact WM1| exact FR1| reflexivity]).
    assert (FRM1 : rw_cells psegsS m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).
    destruct (rih_minvc_stkS F d st m m1 c (sp + -48) sp AOK MI MU1 WM1 MI1 ltac:(lia) ltac:(unfold S_DS_FRAME; lia) ST1) as [MC1 PR1].
    apply evt_done.
    exists x5, x6, x7, (wz (ac_sp F + 480)), (wz 0), x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m1.
    unfold rih_lines. rewrite IZ. cbn [vnotes_d_S vnotes_vmc_S fold_left snd].
    split; [reflexivity|]. split; [exact FRM0|]. split; [reflexivity|]. split; [exact MC1|]. split; [exact FRM1|].
    split; [exact PR1|]. split; [| exact WM1].
    eapply munch_weaken; [| exact MU1]. unfold sub_fp, noteW_GS; cbn [outside]; intros; lia.
  -  
    try rewrite IZ in RCASE.
    set (g := hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) in *.
    set (b := ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) in *.
    destruct RCASE as (H0 & H8 & HA & HI & GT & GTI & GX & GO & GXL & GH & GD & RT & RTI & RX & RO & RXL & RH & RD & BE & BN & BC).
    fold (rih_note_line g).
    assert (L0 : 1 <= zlength (rih_note_line g) <= 239) by (apply rih_note_line_lenS; lia).
     
    eapply implMD_bind with (Q1 := rihMS F sp d c m frame (d_t d) S_RI_NOTED x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 [rih_note_line g]).
    { apply implM_prefix'.
      eapply (tr_RIS0n _ sp (ac_sp F + 480) h jk m FR fc (gzh_text g) (gzh_time g) (gzh_xflags g) (gzh_os g)
                (gzh_extra_len g) (gzh_hcrc g) (gzh_done g) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact SP16| lia| exact MEMI| exact H0| exact H8| lia| exact RT| exact RTI| exact RX| exact RO| lia| exact RH| exact RD
        | exact FR48| exact IH0| exact GT| exact GTI| exact GX| exact GO| exact GXL| exact GH| exact GD|].
      intros m1 j1 MU1 WM1 MI1 FR1. apply evt_done.
      assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F))
        by (eapply (rih_stk_back F m m1 sp); [exact ST48| exact SThi| lia| lia| exact MU1| exact WM1| exact FR1| reflexivity]).
      assert (FRM1 : rw_cells psegsS m1 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU1| exact WM1| cbn; lia]).
      destruct (rih_minvc_stkS F d st m m1 c (sp + -48) sp AOK MI MU1 WM1 MI1 ltac:(lia) ltac:(unfold S_DS_FRAME; lia) ST1) as [MC1 PR1].
      assert (FR1' : rw_cells psegsS m1 (sp + -48)
                       ([C8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g))); C8 (Z_to_bv 64 (gzh_hcrc g)); CB 8 j1; C8 x9; C8 x8; C8 x1]
                        ++ frame)).
      { apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact FR1|].
        change (Z.of_nat (cells_size [C8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g))); C8 (Z_to_bv 64 (gzh_hcrc g)); CB 8 j1; C8 x9;
                                      C8 x8; C8 x1])) with 48.
        replace (sp + -48 + 48) with sp by lia. exact FRM1. }
      destruct (rih_frame_splitS _ _ _ _ _ _ _ _ _ FR1') as [FRA _].
      assert (RC1 : rih_cells m1 (d_t d)) by (eapply rih_cells_transportS; [exact RC0| exact MU1| exact WM1| apply (rih_wok_stkS F); [exact AOK| lia]]).
      eapply P_vnote.implM_post_evt_sp.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (sp + -48) d st m1 c ZF_done (rih_note_line g)
                  [PA_s (s"hdr"); PA_i (gzh_done g); PA_i (gzh_text g); PA_lu (gzh_time g); PA_i (gzh_xflags g); PA_i (gzh_os g);
                   PA_u (gzh_extra_len g); PA_i (gzh_hcrc g)]
                  S_RI_FMT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g)); Z_to_bv 64 (gzh_hcrc g)]).
         
        17: exact FRM0.
        16: lia.
        15: unfold zlength, S_V_OFF; cbn [length Z.of_nat]; lia.
        14: apply rih_note_line_bytesS.
        13: exact L0.
        12: vm_compute; reflexivity.
        11: unfold rih_note_line, nl; apply A_rihL.zline_done; [unfold zlength; cbn; lia| lia| lia| lia| lia| lia| lia| lia].
        10: cbn [Pf_iface.args_static Pf_iface.arg_static app]; repeat split; try lia;
            first [ rewrite rih_sx32_mod32S; apply Z.mod_small; lia | apply rih_mod64_mod32S | rewrite unsigned_lit by lia; first [reflexivity| apply Z.mod_small; lia] | vm_compute; reflexivity ].
        9: vm_compute; reflexivity.
        8: change (u64s [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g)); Z_to_bv 64 (gzh_hcrc g)])
             with (cells_bytes [C8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 (gzh_extra_len g))); C8 (Z_to_bv 64 (gzh_hcrc g))]);
           apply rw_cells_bytes_at; exact FRA.
        7: unfold S_VNOTE_DEPTH; lia.
        6: unfold S_DS_FRAME; lia.
        5: clear -SP16; Z.div_mod_to_equations; lia.
        3: exact FR1'.    
        3: cbn [cells_size csize app]; unfold S_DS_FRAME; lia.
        2: exact MC1.
        1: exact AOK. }
      cbv beta. intros r st2 ms2 PO. apply evt_done.
      eapply (rihMS_step F sp d c m frame (d_t d) S_RI_NOTED x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 [] [rih_note_line g]);
        [ exact AOK | lia | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
        | exact RC1 | exact PR1 | eapply munch_weaken; [| exact MU1]; unfold sub_fp, noteW_GS; cbn [outside]; intros; lia
        | exact WM1 | exact PO ]. }
    cbv beta. intros [] d1 st1 ms1 M1.
     
    eapply implMD_bind with (Q1 := rihMS F sp d c m frame (d_t d) S_RI_EXTRA x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                     ([rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b))).
    { unfold rihMS in M1.
      destruct M1 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & wa & wb & j & FR1 & fc1 & m1
                      & -> & FRM01 & D1 & MC1 & FRS1 & RC1 & PR1 & MU1 & WM1).
      cbn [snd] in D1. subst d1.
      pose proof (rih_minvc_miS _ _ _ _ _ MC1) as MEMI1.
      pose proof RC1 as RC1c. destruct RC1c as (h1 & e1 & n1 & cp1 & em1 & nm1 & cm1 & pad1 & IH1 & RCASE1).
      try rewrite IZ in RCASE1.
      destruct RCASE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BE1 & _ & _).
      pose proof (rih_ihdr_splitS _ _ _ _ _ _ _ _ _ _ IH1) as (_ & IE1 & _ & _ & IEM1 & _ & _).
      assert (OB1 : d_out_bytes (vnotes_d_S [rih_note_line g] d) + 239 < 2^63).
      { pose proof (vnotes_S_out_bytes [rih_note_line g] d ltac:(repeat constructor; lia)) as X. cbn [length Z.of_nat] in X. lia. }
      destruct (ib_extra b) as [le|] eqn:EB.
      -  
        try rewrite EB in BE1. destruct BE1 as (EP & EBY & EF & ECAP & ELEN & EHA & EHI). subst em1.
        apply implM_prefix'.
        eapply (tr_RIS1n _ (sp + -48) (ac_sp F + 480) e1 (zlength le));
          [exact MEMI1| clear -EP EHA AH; unfold zlength in *; lia| clear -ELEN; unfold zlength in *; lia| exact IE1| exact IEM1|].
        apply evt_done.
        eapply P_vnote.implM_post_evt_sp.
        { eapply (REPORT librep hp LR_FRAME LR_VM TW F (sp + -48) (vnotes_d_S [rih_note_line g] d) st1 m1
                    (vnotes_vmc_S [rih_note_line g] c) (s"  hdr_extra") le S_RI_XTAG e1 0
                    ([C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1] ++ frame));
            [ exact AOK | exact MC1 | exact FRS1 | cbn [cells_size csize app]; unfold S_DS_FRAME; lia | clear -SP16; Z.div_mod_to_equations; lia
            | unfold S_DS_FRAME; lia | unfold S_VNOTE_DEPTH; lia
            | vm_compute; reflexivity | cbn; lia | lia
            | exact EF | exact EBY | lia | clear -EHA AH; unfold zlength in *; lia | exact OB1 | exact FRM01 ]. }
        cbv beta. intros r st2 ms2 PO. apply evt_done.
        eapply (rihMS_step F sp d c m frame (d_t d) S_RI_EXTRA x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 [rih_note_line g]);
          [ exact AOK | lia | reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
          | exact RC1 | exact PR1 | exact MU1 | exact WM1 | exact PO ].
      -  
        try rewrite EB in BE1. cbn [LibRepRih_r2.rih_buf_r2] in BE1. subst e1. apply implMD_ret.
        eapply (tr_RIS1z _ (sp + -48) m1 FR1 fc1); [exact MEMI1| exact IE1|].
        apply evt_done. unfold rihMS.
        exists ra, t0, t1, t2, a0, a1, a2, (wz 0), a4, a5, a6, a7, t3, t4, t5, t6, wa, wb, j, FR1, fc1, m1.
        cbn [rih_opt]. rewrite app_nil_r.
        split; [reflexivity|]. split; [exact FRM01|]. split; [reflexivity|]. split; [exact MC1|]. split; [exact FRS1|].
        split; [exact RC1|]. split; [exact PR1|]. split; [exact MU1| exact WM1]. }
    cbv beta. intros [] d2 st2 ms2 M2.
     
    eapply implMD_bind with (Q1 := rihMS F sp d c m frame (d_t d) S_RI_NAME x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                     ([rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b) ++ rih_opt (s"  hdr_name") (ib_name b))).
    { unfold rihMS in M2.
      destruct M2 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & wa & wb & j & FR2 & fc2 & m2
                      & -> & FRM02 & D2 & MC2 & FRS2 & RC2 & PR2 & MU2 & WM2).
      cbn [snd] in D2. subst d2.
      pose proof (rih_minvc_miS _ _ _ _ _ MC2) as MEMI2.
      pose proof RC2 as RC2c. destruct RC2c as (h2 & e2 & n2 & cp2 & em2 & nm2 & cm2 & pad2 & IH2 & RCASE2).
      try rewrite IZ in RCASE2.
      destruct RCASE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BN2 & _).
      pose proof (rih_ihdr_splitS _ _ _ _ _ _ _ _ _ _ IH2) as (_ & _ & IN2 & _ & _ & INM2 & _).
      set (LE := [rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b)) in *.
      assert (OB2 : d_out_bytes (vnotes_d_S LE d) + 239 < 2^63).
      { destruct (rih_opt_okS (s"  hdr_extra") (ib_extra b)) as [OF OL].
        pose proof (vnotes_S_out_bytes LE d ltac:(unfold LE; apply Forall_app; split; [repeat constructor; lia| exact OF])) as X.
        assert (LL : (length LE <= 2)%nat) by (unfold LE; rewrite length_app; cbn [length]; clear - OL; lia).
        clear - X LL OBR. lia. }
      destruct (ib_name b) as [ln|] eqn:EN.
      -  
        try rewrite EN in BN2. destruct BN2 as (NP & NBY & NF & NCAP & NLEN & NHA & NHI). subst nm2.
        apply implM_prefix'.
        eapply (tr_RIS2n _ (sp + -48) (ac_sp F + 480) n2 (zlength ln));
          [exact MEMI2| clear -NP NHA AH; unfold zlength in *; lia| clear -NLEN; unfold zlength in *; lia| exact IN2| exact INM2|].
        apply evt_done.
        eapply P_vnote.implM_post_evt_sp.
        { eapply (REPORT librep hp LR_FRAME LR_VM TW F (sp + -48) (vnotes_d_S LE d) st2 m2
                    (vnotes_vmc_S LE c) (s"  hdr_name") ln S_RI_NTAG n2 0
                    ([C8 wa; C8 wb; CB 8 j; C8 x9; C8 x8; C8 x1] ++ frame));
            [ exact AOK | exact MC2 | exact FRS2 | cbn [cells_size csize app]; unfold S_DS_FRAME; lia | clear -SP16; Z.div_mod_to_equations; lia
            | unfold S_DS_FRAME; lia | unfold S_VNOTE_DEPTH; lia
            | vm_compute; reflexivity | cbn; lia | lia
            | exact NF | exact NBY | lia | clear -NHA AH; unfold zlength in *; lia | exact OB2 | exact FRM02 ]. }
        cbv beta. intros r st3 ms3 PO. apply evt_done.
        eapply (rihMS_step F sp d c m frame (d_t d) S_RI_NAME x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 LE);
          [ exact AOK | lia | unfold LE; rewrite <- app_assoc; reflexivity | reflexivity | reflexivity | apply bv_eq; vm_compute; reflexivity
          | exact RC2 | exact PR2 | exact MU2 | exact WM2 | exact PO ].
      -  
        try rewrite EN in BN2. cbn [LibRepRih_r2.rih_buf_r2] in BN2. subst n2. apply implMD_ret.
        eapply (tr_RIS2z _ (sp + -48) m2 FR2 fc2); [exact MEMI2| exact IN2|].
        apply evt_done. unfold rihMS.
        exists ra, t0, t1, t2, a0, a1, a2, (wz 0), a4, a5, a6, a7, t3, t4, t5, t6, wa, wb, j, FR2, fc2, m2.
        cbn [rih_opt]. rewrite app_nil_r. fold LE.
        split; [reflexivity|]. split; [exact FRM02|]. split; [reflexivity|]. split; [exact MC2|]. split; [exact FRS2|].
        split; [exact RC2|]. split; [exact PR2|]. split; [exact MU2| exact WM2]. }
    cbv beta. intros [] d3 st3 ms3 M3.
     
    unfold rihMS in M3.
    destruct M3 as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & wa & wb & j & FR3 & fc3 & m3
                    & -> & FRM03 & D3 & MC3 & FRS3 & RC3 & PR3 & MU3 & WM3).
    cbn [snd] in D3. subst d3.
    pose proof (rih_minvc_miS _ _ _ _ _ MC3) as MEMI3.
    pose proof RC3 as RC3c. destruct RC3c as (h3 & e3 & n3 & cp3 & em3 & nm3 & cm3 & pad3 & IH3 & RCASE3).
    try rewrite IZ in RCASE3.
    destruct RCASE3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BC3).
    pose proof (rih_ihdr_splitS _ _ _ _ _ _ _ _ _ _ IH3) as (_ & _ & _ & IC3 & _ & _ & ICM3).
    destruct (rih_frame_splitS _ _ _ _ _ _ _ _ _ FRS3) as (_ & FSV3 & FRF3).
    replace (sp + -48 + 48) with sp in FRF3 by lia.
    set (LN := [rih_note_line g] ++ rih_opt (s"  hdr_extra") (ib_extra b) ++ rih_opt (s"  hdr_name") (ib_name b)) in *.
    assert (OB3 : d_out_bytes (vnotes_d_S LN d) + 239 < 2^63).
    { destruct (rih_opt_okS (s"  hdr_extra") (ib_extra b)) as [OF1 OL1]. destruct (rih_opt_okS (s"  hdr_name") (ib_name b)) as [OF2 OL2].
      pose proof (vnotes_S_out_bytes LN d ltac:(unfold LN; apply Forall_app; split; [repeat constructor; lia| apply Forall_app; split; assumption]))
        as X.
      assert (LL : (length LN <= 3)%nat) by (unfold LN; rewrite !length_app; cbn [length]; clear - OL1 OL2; lia).
      clear - X LL OBR. lia. }
    destruct (ib_comm b) as [lc|] eqn:EC.
    +  
      try rewrite EC in BC3. destruct BC3 as (CP & CBY & CF & CCAP & CLEN & CHA & CHI). subst cm3.
      apply implM_prefix'.
      eapply (tr_RIS3n _ (sp + -48) (ac_sp F + 480) cp3 (zlength lc) m3 FR3 fc3 x1 x8 x9);
        [exact MEMI3| lia| clear -CP CHA AH; unfold zlength in *; lia| clear -CLEN; unfold zlength in *; lia| exact IC3| exact ICM3| exact FSV3|].
      replace (sp + -48 + 48) with sp by lia.
      apply evt_done.
      eapply P_vnote.implM_post_evt_sp.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F sp (vnotes_d_S LN d) st3 m3 (vnotes_vmc_S LN c) (s"  hdr_comm") lc S_RI_CTAG cp3 0
                  frame);
          [ exact AOK | exact MC3 | exact FRF3 | exact FSZ | exact SP16 | exact SPV3 | unfold S_VNOTE_DEPTH; lia
          | vm_compute; reflexivity | cbn; lia | lia
          | exact CF | exact CBY | lia | clear -CHA AH; unfold zlength in *; lia | exact OB3 | exact FRM03 ]. }
      cbv beta. intros r st4 ms4 PO. apply evt_done.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & -> & FRM4 & D4 & MC4 & FRF4
                      & PR4 & MU4 & WM4).
      assert (LSE : rih_lines (d_t d) = LN ++ [firstn 239 (report_line (s"  hdr_comm") 0 lc)]).
      { unfold rih_lines. rewrite IZ. cbv zeta. change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b.
        change (hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) with g. rewrite EC. unfold LN. cbn [rih_opt]. rewrite <- !app_assoc. reflexivity. }
      unfold rih_postS. exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR4, fc4, m4.
      rewrite LSE, vnotes_d_S_snoc, vnotes_vmc_S_snoc.
      split; [reflexivity|]. split; [exact FRM4|]. split; [exact D4|]. split; [exact MC4|]. split; [exact FRF4|].
      split; [eapply presS_trans; [exact PR3| exact PR4]|].
      split; [eapply munch_trans; [exact MU3| exact MU4]| eapply wmono_trans; [exact WM3| exact WM4]].
    +  
      try rewrite EC in BC3. cbn [LibRepRih_r2.rih_buf_r2] in BC3. subst cp3. apply implMD_ret.
      eapply (tr_RIS3z _ (sp + -48) m3 FR3 fc3 x1 x8 x9); [exact MEMI3| lia| exact IC3| exact FSV3|].
      replace (sp + -48 + 48) with sp by lia.
      apply evt_done.
      assert (LSE : rih_lines (d_t d) = LN).
      { unfold rih_lines. rewrite IZ. cbv zeta. change (ib_lookup (zt_ibufs (d_t d)) (zt_ihdr (d_t d))) with b.
        change (hd_lookup (zt_heads (d_t d)) (zt_ihdr (d_t d))) with g. rewrite EC. unfold LN. cbn [rih_opt]. rewrite !app_nil_r. reflexivity. }
      unfold rih_postS. exists t0, t1, t2, a0, a1, a2, (wz 0), a4, a5, a6, a7, t3, t4, t5, t6, FR3, fc3, m3.
      rewrite LSE.
      split; [reflexivity|]. split; [exact FRM03|]. split; [reflexivity|]. split; [exact MC3|]. split; [exact FRF3|].
      split; [exact PR3|]. split; [exact MU3| exact WM3].
Qed.

End RihSiteS.

 
Theorem report_ihdr_siteS_proof {rc : runConstT} : report_ihdr_siteS_stmt.
Proof.
  intros librep hp LRF LRV LRR TW.
  exact (report_ihdr_siteS_proof_body librep hp LRF LRV LRR TW).
Qed.
