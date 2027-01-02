(*                       arm 27 (mutate) on r2 PLAIN, glue part 3: the mutation, the two notes, the report.                  
   w2 D17b/DP/Sp/P_fr_mut3.v (mut_ph2b l.104, mut_ph2 l.274) and P_fr_mut2.v (mut_line l.473). The small lemmas (11-15
   P_fr_mut3.v l.47-74, P_fr_mut2.v mf_note l.459, P_mut_model.v l.98-144) are      's        Tr2/Sp/P_fr_mut3 / P_fr_mut2 and
            's Tr2/Sp/P_mut_model (     one copy; my     restatements of r6/r7a are in attic/P_A27_G3.v.r7a).
   r2 changes: NOTEX = the site anote_sitePx_r2 (      , proved); the format addresses are the r2 ones (P_FMT_MUTATE =
   AddrP.a_target_run_85, P_mut_lib.P_FMT_REPORT = AddrP.a_dsl_report_2; 11-15 used its image literals A_ZF_mutate_kind /
   A_FMT_report); the report walk is tr_M6_r2 (to dsl_report's entry) +       's P_mut_lib.tr_report; the frame is r2's
   (scratch 56 + the saves @56/64/72, op word @264, line CB 240 @280, locals @1168, V @520); the hput step (11-15 mut_ph3) is
   the Section hypothesis PH3 here, proved in part 4 from       's Tr2/Sp/PA_hput.hput_siteP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_vnote P_fr_core PA_model P_u16_u64 P_mut_lib P_tr_M P_mut_model P_fr_note P_fr_mut2 P_fr_mut3.   (*         hexw_length, hex16_length ... *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 anote_siteL_r2 anote_sitePx_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1 P_A27_W2 P_A27_W3 P_A27_W4 P_A27_W5 P_A27_G1 P_A27_G2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

(** the mutate line (11-15 P_fr_mut2.v l.473) *)
Definition mut_line (kf : bool) (mode : N) (sn off lenr mask : Z) : list Z :=
  s"mutate kind=" ++ (if kf then s"zbuf" else s"raw") ++ s" mode=" ++ udecN mode
    ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (mode =? 2)%N then lenr else 0)
    ++ s" mask=" ++ DslZlib.hex2 mask ++ DslZlib.nl.

Section ArmG3.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis TW : towrite_stmt.
  Hypothesis anote_sitePx_r2 : anote_sitePx_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation KILL := (@z_killD PState bptr zkill_def zkill_inf).
  #[local] Abbreviation AINVx := (AINV librep hp).
  #[local] Abbreviation ATT := (AtTail_r2 librep hp).
  #[local] Abbreviation NOTEX := (anote_sitePx_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM TW).

  (* ==================================================================== *)
  (** ** PH3 (proved in part 4): dsl_hput(V, kind, copy, newn) from the report's return to the reload block (11-15 mut_ph3) *)
  (* ==================================================================== *)
  Definition PH3_stmt : Prop :=
    forall F (d : DS) (m0 : mem) (d9 : DS) st9 m9 (c9 : vmc) (LA LBL : list block) (errv : word)
      (p : bptr) (A kind newn : Z) (copy : list Z) (ar0 : list (bptr * Z)) (mS : mem) (dS : DS) (psS : list Z) (LBLS : list block)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc ->
    AINVx F d9 st9 m9 c9 ((p, A, newn + 16) :: LA) LBL errv -> mv_arena c9 = A ->
    pscratch F m9 -> rw_cells psegs m9 (ac_sp F + 264) [C8 (wz 27)] -> presP F (winArmP F) m0 m9 -> dinv d9 -> mf 2 d d9 ->
    bytes_at psegs m9 (A + 16) (to_bytes copy) -> zlength copy = newn -> 1 <= newn <= 65536 -> Forall (fun b => 0 <= b < 256) copy ->
    (kind = K_RAW \/ kind = K_ZBUF) -> (4 <= length LA)%nat -> d_arena d9 = (p, newn + 16) :: ar0 ->
    (forall i o, (i < 16)%N -> h_p (nthN i (d_h d9) h_empty) = Some o -> lib_payload (Some o) = true ->
       exists p' A' t', In (p', A', t') (lib_arena LA) /\ A' + 16 <= nthN i (pws c9) 0 /\ nthN i (pws c9) 0 + 112 <= A' + t') ->
    librep mS dS psS LA LBLS -> d_t dS = d_t d9 ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h d9) h_empty) <> None -> nthN j (pws c9) 0 <> A + 16) ->
    implM psegs (bindD (dsl_hput Lz KILL kind (Some (obj_of_kind kind copy)) newn) (fun _ => ret DSL_OK) d9) st9
      (ATT F d m0 (wz (ac_gp F)) (wz RATP))
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz newn) (wz kind) x20 (wz (A + 16))
               x22 (wz (ac_sp F + 1096)) x24 (wz P_FNV_BASIS) x26 x27 x28 x29 x30 x31)
          FR (wz P27_RA_REPORT) fc None m9 (seg_rom psegs)).
  Hypothesis PH3 : PH3_stmt.

  (* ==================================================================== *)
  (** ** PH2b: at dsl_note's entry with the "mutate ..." line's arguments (ra = target_run+0x34c4): note, report, PH3 *)
  (* ==================================================================== *)
  Lemma mut_ph2b_r2 : forall F (d : DS) (m0 : mem) (d6 : DS) st6 m6 (c6 : vmc) (LA LBL : list block) (errv : word)
      (p : bptr) (A kind : Z) (kf : bool) (mode : N) (sn off len lenr mask newn psrc : Z) (copy' : list Z) (ar0 : list (bptr * Z))
      (scr : list byte) (w1 : word) (mS : mem) (dS : DS) (psS : list Z) (LBLS : list block)
      (x5 x6 x7 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc ->
    AINVx F d6 st6 m6 c6 ((p, A, newn + 16) :: LA) LBL errv -> mv_arena c6 = A -> d_arena d6 = (p, newn + 16) :: ar0 -> (3 <= length LA)%nat ->
    (forall i o, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some o -> lib_payload (Some o) = true ->
       exists p' A' t', In (p', A', t') (lib_arena LA) /\ A' + 16 <= nthN i (pws c6) 0 /\ nthN i (pws c6) 0 + 112 <= A' + t') ->
    rw_cells psegs m6 (A + 16) [CB (Z.to_nat newn) (to_bytes copy')] -> zlength copy' = newn -> Forall (fun b => 0 <= b < 256) copy' ->
    1 <= newn <= 65536 -> kind = Z.b2z kf + 1 -> (mode < 3)%N -> 0 < sn <= 65536 -> 0 <= off < sn -> 1 <= len <= sn ->
    1 <= mask < 256 -> 0 <= lenr < 2^64 -> 0 <= psrc < 2^64 ->
    rw_cells psegs m6 (ac_sp F) [CB 56 scr] -> rw_cells psegs m6 (ac_sp F + 56) [C8 w1; C8 (wz mask); C8 (wz (Z.of_N mode))] ->
    (exists hl, rw_cells psegs m6 (ac_sp F + 280) [CB 240 hl]) -> rw_cells psegs m6 (ac_sp F + 264) [C8 (wz 27)] ->
    (exists lc, rw_cells psegs m6 (ac_sp F + 1168) [CB 56 lc]) ->
    presP F (winArmP F) m0 m6 -> dinv d6 -> mf 0 d d6 -> d_out_bytes d6 + 478 < 2^63 ->
    librep mS dS psS LA LBLS -> d_t dS = d_t d6 ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h d6) h_empty) <> None -> nthN j (pws c6) 0 <> A + 16) ->
    (4 <= length LA)%nat ->
    implM psegs ((znote ps_so set_so_ps (mut_line kf mode sn off lenr mask) ;;;
                  zreport ps_so set_so_ps (s"  out") 0 copy' ;;;
                  (_ <- dsl_hput Lz KILL kind (Some (obj_of_kind kind copy')) newn ;; ret DSL_OK)) d6) st6
      (ATT F d m0 (wz (ac_gp F)) (wz RATP))
      (MS (mkR (wz P27_RA_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (Z.b2z kf)) (wz (len - 1))
               (wz (ac_sp F + 520)) (wz P_FMT_MUTATE) (wz (str_of_kf (Z.b2z kf))) (wz (Z.of_N mode)) (wz sn) (wz off)
               (wz (if Z.of_N mode =? 2 then lenr else 0)) (wz mask)
               (wz newn) (wz kind) (wz sn) (wz (A + 16)) (wz off) (wz (ac_sp F + 1096)) (wz A) (wz P_FNV_BASIS)
               (wz psrc) x27 x28 x29 x30 x31)
          FR (wz P_DSL_NOTE') fc None m6 (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK FRM AI6 EA6 DAR LA3 ZLOC CPY CL CBY NR KD MR SNR OFR LR MKR LRR PSR SCR SV HL K27 LC PR DINV MF OB LRS ETS HW6 LA4.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof AI6 as (V & REL & WF & BAND & CH & SC & HP & LR6 & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    unfold P_V_OFF in V.
    pose proof (aminv_machine hp F d6 st6 m6 c6 _ LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    unfold wz in *.
    assert (KFR : 0 <= Z.b2z kf < 2) by (destruct kf; cbn; lia).
    assert (MZ : 0 <= Z.of_N mode < 3) by lia.
    replace (Z.of_N mode =? 2) with (mode =? 2)%N by (destruct (N.eqb_spec mode 2); destruct (Z.eqb_spec (Z.of_N mode) 2); first [reflexivity| lia]).
    assert (LZR : 0 <= (if (mode =? 2)%N then lenr else 0) < 2^64) by (destruct (mode =? 2)%N; lia).
    pose proof (udecZ_length (Z.of_N mode)) as LN1. pose proof (udecZ_length sn) as LN2. pose proof (udecZ_length off) as LN3.
    pose proof (udecZ_length (if (mode =? 2)%N then lenr else 0)) as LN4.
    assert (LN5 : (2 <= length (DslZlib.hex2 mask) <= 22)%nat) by exact (hexw_length 2 mask).
    (* ---- note 1: the "mutate ..." line ---- *)
    unfold znote, DslPrimD.dsl_note.
    eapply implMD_bind.
    { eapply (NOTEX true F d6 st6 m6 c6 ((p, A, newn + 16) :: LA) LBL errv ZF_mutate_kind (mut_line kf mode sn off lenr mask)
                [PA_s (if kf then s"zbuf" else s"raw"); PA_u (Z.of_N mode); PA_lu sn; PA_lu off; PA_lu (if (mode =? 2)%N then lenr else 0); PA_u mask]
                P_FMT_MUTATE []);
        [ exact AOK | exact AI6 | vm_compute; reflexivity | | | vm_compute; reflexivity | | | cbn [u64s flat_map app]; apply bytes_at_nil; lia
        | unfold zlength; cbn; lia | lia | exact FRM ].
      - cbn [args_static_r2 arg_static_r2 args_static arg_static app]. unfold str_of_kf, P_STR_RAW, P_STR_ZBUF.
        clear - MZ SNR OFR LZR MKR.
        destruct kf; cbn [Z.b2z Z.eqb]; rewrite !unsigned_lit by lia;
          (split; [vm_compute; reflexivity|]); (split; [split; [lia| apply Z.mod_small; lia]|]); (split; [lia|]); (split; [lia|]); (split; [lia|]);
          (split; [split; [lia| apply Z.mod_small; lia]| exact I]).
      - unfold mut_line, udecN, DslZlib.nl. apply zline_mutate; try lia. destruct kf; unfold zlength; cbn [length DslBytes.s]; lia.
      - unfold mut_line, udecN, DslZlib.nl, zlength. remember (DslZlib.hex2 mask) as HX eqn:EHX. clear EHX.
        destruct kf; rewrite !length_app; cbn [length DslBytes.s]; lia.
      - unfold mut_line, DslZlib.nl.
        repeat first [ apply bytes_ok_app | apply bytes_ok_s | apply bytes_ok_udecZ | apply bytes_ok_udecN | apply (bytes_ok_hexw 2)
                     | (apply bytes_ok_cons; [lia|]) | apply bytes_ok_nil | (destruct kf; apply bytes_ok_s)
                     | (apply bytes_ok_repeatN; lia) | (apply bytes_ok_hexdigits_aux; apply bytes_ok_nil) ]. }
    cbv beta. intros [] d7 st7 ms7 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR7 & fc7 & m7 & -> & FRM7 & AI7 & MU7 & WM7 & HEQ7 & ED7).
    cbn [snd] in AI7, ED7. rewrite (ret_pc_even P27_RA_NOTE) by (unfold P27_RA_NOTE; cbn; lia).
    set (l1 := firstn 239 (mut_line kf mode sn off lenr mask)) in *.
    set (c7 := vnote_vmc_f_r2 true l1 c6 (zlength l1) (vnote_emitted_r2 c6 (zlength l1))) in *.
    assert (LL1 : 0 <= zlength l1 <= 239) by (unfold zlength; subst l1; rewrite length_firstn; lia).
    pose proof (vnote_d_same true l1 d6) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
    assert (EA7 : mv_arena c7 = A) by (subst c7; (try unfold vnote_vmc_f_r2); unfold vnote_vmc_f, set_out; cbn [mv_arena]; exact EA6).
    assert (PW7 : pws c7 = pws c6) by (subst c7; (try unfold vnote_vmc_f_r2); unfold vnote_vmc_f, set_out, pws; cbn [mv_h]; reflexivity).
    assert (DINV7 : dinv d7) by (rewrite ED7; apply dinv_note; [exact DINV| rewrite <- ED7; exact (proj1 (proj2 (proj2 AI7)))]).
    assert (MF7 : mf 1 d d7) by (rewrite ED7; apply (mf_note 0); [exact MF| lia| exact LL1]).
    assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite ED7, vnote_d_ob; lia).
    unfold noteW_r2 in MU7.
    assert (CPY7 : rw_cells psegs m7 (A + 16) [CB (Z.to_nat newn) (to_bytes copy')]) by (eapply rw_cells_transport; [exact CPY| exact MU7| exact WM7| cbn; lia]).
    assert (SCR7 : rw_cells psegs m7 (ac_sp F) [CB 56 scr]) by (eapply rw_cells_transport; [exact SCR| exact MU7| exact WM7| cbn; lia]).
    assert (SV7 : rw_cells psegs m7 (ac_sp F + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 (Z.of_N mode))]) by (eapply rw_cells_transport; [exact SV| exact MU7| exact WM7| cbn; lia]).
    assert (HL7 : exists hl, rw_cells psegs m7 (ac_sp F + 280) [CB 240 hl]) by (destruct HL as [hl HL0]; exists hl; eapply rw_cells_transport; [exact HL0| exact MU7| exact WM7| cbn; lia]).
    assert (K277 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 27)]) by (eapply rw_cells_transport; [exact K27| exact MU7| exact WM7| cbn; lia]).
    assert (LC7 : exists lc, rw_cells psegs m7 (ac_sp F + 1168) [CB 56 lc]) by (destruct LC as [lc LC0]; exists lc; eapply rw_cells_transport; [exact LC0| exact MU7| exact WM7| cbn; lia]).
    assert (PR7 : presP F (winArmP F) m0 m7).
    { eapply presP_trans; [exact PR|]. eapply presP_arm_of_note; [exact HP| exact AOK| exact MU7| exact WM7]. }
    pose proof AI7 as (V7 & REL7 & WF7 & BAND7 & CH7 & SC7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
    (* ---- the report: "  out" rc=0 n=newn h=fnv ---- *)
    unfold zreport, DslPrimD.dsl_report, DslPrimD.dsl_note.
    pose proof (udecZ_length newn) as LN6. pose proof (hex16_length (DslBytes.fnv64 copy')) as LN7. pose proof (fnv64_range copy') as FR64.
    assert (ELN : Z.of_N (lengthN copy') = newn) by (rewrite KitFacts.lengthN_length; unfold zlength in CL; lia).
    rewrite <- CL.
    eapply implMD_bind.
    { apply implM_prefix. eapply (tr_M6_r2 _ (ac_sp F) (A + 16) (zlength copy') m7 FR7 fc7).
      change (Z_to_bv 64 P_DSL_REPORT') with (Z_to_bv 64 P_mut_lib.P_DSL_REPORT).
      eapply (tr_report _ (ac_sp F + 520) P_STR_OUT 0 (A + 16) copy' m7 FR7 fc7);
        [ exact (proj1 (u8arr_of_rw_cells _ _ _ _ _ ltac:(rewrite <- CL in CPY7; unfold zlength in CPY7; rewrite Nat2Z.id in CPY7; exact CPY7)))
        | exact CBY| lia| unfold zlength in *; lia| lia| exact MEMI7|].
      intros y5 y17. apply evt_done.
      eapply (NOTEX true F d7 st7 m7 c7 ((p, A, newn + 16) :: LA) LBL errv FMT_report (report_line (s"  out") 0 copy')
                [PA_s (s"  out"); PA_i 0; PA_lu (Z.of_N (lengthN copy')); PA_lu (DslBytes.fnv64 copy')] P_FMT_REPORT []);
        [ exact AOK | exact AI7 | vm_compute; reflexivity | | | vm_compute; reflexivity | | | cbn [u64s flat_map app]; apply bytes_at_nil; lia
        | unfold zlength; cbn; lia | exact OB7 | exact FRM7 ].
      - cbn [args_static_r2 arg_static_r2 args_static arg_static app]. unfold P_STR_OUT. rewrite !unsigned_lit by (unfold zlength in *; lia).
        split; [vm_compute; reflexivity|]. split; [split; [lia| reflexivity]|]. split; [split; [lia| rewrite ELN, <- CL; reflexivity]|]. split; [split; [lia| reflexivity]| exact I].
      - unfold report_line. apply line_report; [unfold zlength; cbn [length DslBytes.s]; lia| lia| rewrite KitFacts.lengthN_length, nat_N_Z; enough (E : Z.of_nat (@length DslBytes.byte copy') = newn) by lia; exact CL| lia].
      - unfold report_line, udecN, zlength. rewrite ELN. rewrite !length_app. cbn [length DslBytes.s]. rewrite ?LN7.
        pose proof (sdecZ_length 0) as LN8. lia.
      - unfold report_line.
        repeat first [ apply bytes_ok_app | apply bytes_ok_s | apply bytes_ok_sdecZ | apply bytes_ok_udecN | apply bytes_ok_hex16
                     | (apply bytes_ok_cons; [lia|]) | apply bytes_ok_nil ]. }
    cbv beta. intros [] d9 st9 ms9 PO.
    destruct PO as (u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR9 & fc9 & m9 & -> & FRM9 & AI9 & MU9 & WM9 & HEQ9 & ED9).
    cbn [snd] in AI9, ED9. rewrite (ret_pc_even P27_RA_REPORT) by (unfold P27_RA_REPORT; cbn; lia).
    set (l2 := firstn 239 (report_line (s"  out") 0 copy')) in *.
    set (c9 := vnote_vmc_f_r2 true l2 c7 (zlength l2) (vnote_emitted_r2 c7 (zlength l2))) in *.
    assert (LL2 : 0 <= zlength l2 <= 239) by (unfold zlength; subst l2; rewrite length_firstn; lia).
    pose proof (vnote_d_same true l2 d7) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11).
    assert (EA9 : mv_arena c9 = A) by (subst c9; (try unfold vnote_vmc_f_r2); unfold vnote_vmc_f, set_out; cbn [mv_arena]; exact EA7).
    assert (PW9 : pws c9 = pws c6) by (rewrite <- PW7; subst c9; (try unfold vnote_vmc_f_r2); unfold vnote_vmc_f, set_out, pws; cbn [mv_h]; reflexivity).
    assert (DINV9 : dinv d9) by (rewrite ED9; apply dinv_note; [exact DINV7| rewrite <- ED9; exact (proj1 (proj2 (proj2 AI9)))]).
    assert (MF9 : mf 2 d d9) by (rewrite ED9; apply (mf_note 1); [exact MF7| lia| exact LL2]).
    unfold noteW_r2 in MU9.
    assert (CPY9 : rw_cells psegs m9 (A + 16) [CB (Z.to_nat newn) (to_bytes copy')]) by (eapply rw_cells_transport; [exact CPY7| exact MU9| exact WM9| cbn; lia]).
    assert (SCR9 : rw_cells psegs m9 (ac_sp F) [CB 56 scr]) by (eapply rw_cells_transport; [exact SCR7| exact MU9| exact WM9| cbn; lia]).
    assert (SV9 : rw_cells psegs m9 (ac_sp F + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 (Z.of_N mode))]) by (eapply rw_cells_transport; [exact SV7| exact MU9| exact WM9| cbn; lia]).
    assert (HL9 : exists hl, rw_cells psegs m9 (ac_sp F + 280) [CB 240 hl]) by (destruct HL7 as [hl HL0]; exists hl; eapply rw_cells_transport; [exact HL0| exact MU9| exact WM9| cbn; lia]).
    assert (K279 : rw_cells psegs m9 (ac_sp F + 264) [C8 (Z_to_bv 64 27)]) by (eapply rw_cells_transport; [exact K277| exact MU9| exact WM9| cbn; lia]).
    assert (LC9 : exists lc, rw_cells psegs m9 (ac_sp F + 1168) [CB 56 lc]) by (destruct LC7 as [lc LC0]; exists lc; eapply rw_cells_transport; [exact LC0| exact MU9| exact WM9| cbn; lia]).
    assert (PR9 : presP F (winArmP F) m0 m9).
    { eapply presP_trans; [exact PR7|]. eapply presP_arm_of_note; [exact HP7| exact AOK| exact MU9| exact WM9]. }
    assert (SCRATCH9 : pscratch F m9).
    { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split; [exact HL9| exact LC9]]].
      - exists (scr ++ le8 w1 ++ le8 (Z_to_bv 64 mask) ++ le8 (Z_to_bv 64 (Z.of_N mode))). apply scr3_merge; [exact SCR9| exact SV9].
      - exists (le8 (Z_to_bv 64 27)). eapply rw_cells_recast; [exact K279| cbn [cells_wf cell_wf]; rewrite length_le8; split; [reflexivity| exact I]
                                                              | cbn [cells_bytes cbytes]; rewrite !app_nil_r; reflexivity| reflexivity]. }
    (* ---- PH3 ---- *)
    rewrite CL.
    eapply (PH3 F d m0 d9 st9 m9 c9 LA LBL errv p A kind newn copy' ar0 mS dS psS LBLS);
      try first [exact AOK| exact FRM9| exact AI9| exact EA9| exact SCRATCH9| exact K279| exact PR9| exact DINV9| exact MF9| exact CL| exact NR| exact CBY| exact LA4].
    - exact (proj1 (u8arr_of_rw_cells _ _ _ _ _ ltac:(rewrite <- CL in CPY9; unfold zlength in CPY9; rewrite Nat2Z.id in CPY9; exact CPY9))).
    - subst kind. destruct kf; [right| left]; reflexivity.
    - rewrite ED9, R1, ED7, Q1. exact DAR.
    - intros i o Hi EP LP. rewrite PW9. apply (ZLOC i o Hi); [| exact LP]. rewrite ED9, R2, ED7, Q2 in EP. exact EP.
    - exact LRS.
    - rewrite ED9, R3, ED7, Q3. exact ETS.
    - intros j Hj Hn. rewrite PW9. apply (HW6 j Hj). rewrite ED9, R2, ED7, Q2 in Hn. exact Hn.
  Qed.

  (* ==================================================================== *)
  (** ** PH2: back from the copy's memcpy (target_run+0x29e8) in the GROW state: the mutation by mode, then PH2b (11-15 mut_ph2) *)
  (* ==================================================================== *)
  Lemma mut_ph2_r2 : forall F (d : DS) (m0 : mem) (dB d5 : DS) st5 m5 (c5 : vmc) (LA LBL : list block) (errv : word)
      (p : bptr) (A kind : Z) (kf : bool) (mode : N) (sn off len mask newn psrc : Z) (copy : list Z)
      (scr : list byte) (w1 : word)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc ->
    GOPEN librep hp F dB d5 st5 m5 c5 LA LBL errv p A newn -> (3 <= length LA)%nat ->
    (forall i o, (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some o -> lib_payload (Some o) = true ->
       exists p' A' t', In (p', A', t') (lib_arena LA) /\ A' + 16 <= nthN i (pws c5) 0 /\ nthN i (pws c5) 0 + 112 <= A' + t') ->
    rw_cells psegs m5 (A + 16) [CB (length (to_bytes copy)) (to_bytes copy)] -> zlength copy = newn -> Forall (fun b => 0 <= b < 256) copy ->
    1 <= newn <= 65536 -> kind = Z.b2z kf + 1 -> (mode < 3)%N -> 0 < sn <= 65536 -> 0 <= off < sn -> 1 <= len <= sn -> 1 <= mask < 256 ->
    (mode <> 1%N -> newn = sn) -> newn <= sn -> 0 <= psrc < 2^64 ->
    rw_cells psegs m5 (ac_sp F) [CB 56 scr] -> rw_cells psegs m5 (ac_sp F + 56) [C8 w1; C8 (wz mask); C8 (wz (Z.of_N mode))] ->
    (exists hl, rw_cells psegs m5 (ac_sp F + 280) [CB 240 hl]) -> rw_cells psegs m5 (ac_sp F + 264) [C8 (wz 27)] ->
    (exists lc, rw_cells psegs m5 (ac_sp F + 1168) [CB 56 lc]) ->
    presP F (winArmP F) m0 m5 -> dinv d5 -> mf 0 d d5 -> d_out_bytes d5 + 478 < 2^63 ->
    implM psegs (bindD (if (mode =? 0)%N then ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
                        else if (mode =? 2)%N then
                          (let len' := (if newn - off <? len then newn - off else len) in
                           fb <- dsl_fill (Z.to_N len') ;;
                           ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len')) copy, len'))
                        else ret (copy, len))
                  (fun r => let '(copy', lenr) := r in
                     znote ps_so set_so_ps (mut_line kf mode sn off lenr mask) ;;;
                     zreport ps_so set_so_ps (s"  out") 0 copy' ;;;
                     (_ <- dsl_hput Lz KILL kind (Some (obj_of_kind kind copy')) newn ;; ret DSL_OK)) d5) st5
      (ATT F d m0 (wz (ac_gp F)) (wz RATP))
      (MS (mkR (wz P27_RA_MEMCPY) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz (Z.b2z kf)) (wz (len - 1)) (wz (A + 16)) x11 x12 x13 x14 x15 x16 x17
               (wz newn) (wz kind) (wz sn) (wz (A + 16)) (wz off) (wz (ac_sp F + 1096)) (wz A) (wz P_FNV_BASIS)
               (wz psrc) (wz len) x28 x29 x30 x31)
          FR (wz P27_RA_MEMCPY) fc None m5 (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK FRM GO LA3 ZLOC CPY CL CBY NR KD MR SNR OFR LR MKR NSN NLE PSR SCR SV HL K27 LC PR DINV MF OB.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof GO as (V & REL & WF & BAND & (next & HC & CHo) & SCo & HP & LRo & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX
                      & EA5 & AP & NRg & DA & DH & DT & DBL & DP & DC).
    unfold P_V_OFF in V.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c5).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d5 c5 REL WF); unfold zlength in *; try lia; try exact (proj1 (VAT_lengths _ _ _ V)). all: rewrite EA5; lia. }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & Erest).
    pose proof (vw_rng _ WF) as RNG.
    unfold wz in *.
    assert (KFR : 0 <= Z.b2z kf < 2) by (destruct kf; cbn; lia).
    assert (LCP : Z.of_nat (length (to_bytes copy)) = newn) by (rewrite to_bytes_length; unfold zlength in CL; lia).
    assert (B0 : 0 <= nthN (Z.to_N off) copy 0 < 256) by (apply nthN_byte; exact CBY).
    (* the common continuation after tr_M5_r2: close the grow state, then PH2b *)
    assert (CONT : forall (d6 : DS) (c6 : vmc) m6 (copy' : list Z) (lenr : Z) (y5 y6 y7 y27 y28 y29 y30 y31 : word),
      VAT psegs m6 (ac_sp F + 520) c6 -> vm_rel hp (ac_pay F) (ac_cfg F) d6 c6 -> vm_wf d6 -> mv_arena c6 = A -> mv_h c6 = mv_h c5 ->
      d_arena d6 = d_arena d5 -> d_h d6 = d_h d5 -> d_t d6 = d_t d5 -> d_blocks d6 = d_blocks d5 ->
      d_prog d6 = d_prog d5 -> d_cfg d6 = d_cfg d5 -> d_sched32 d6 = d_sched32 d5 -> d_alloc_n d6 = d_alloc_n d5 -> d_out_bytes d6 = d_out_bytes d5 ->
      dinv d6 -> mf 0 d d6 ->
      rw_cells psegs m6 (A + 16) [CB (length (to_bytes copy)) (to_bytes copy')] -> zlength copy' = newn -> Forall (fun b => 0 <= b < 256) copy' -> 0 <= lenr < 2^64 ->
      rw_cells psegs m6 (ac_sp F + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 (Z.of_N mode))] ->
      munch [(A + 16, A + 16 + newn); (ac_sp F + 520 + 168, ac_sp F + 520 + 176)] m5 m6 -> wmono psegs m5 m6 -> mem_inv psegs m6 ->
      implM psegs ((znote ps_so set_so_ps (mut_line kf mode sn off lenr mask) ;;;
                    zreport ps_so set_so_ps (s"  out") 0 copy' ;;;
                    (_ <- dsl_hput Lz KILL kind (Some (obj_of_kind kind copy')) newn ;; ret DSL_OK)) d6) st5
        (ATT F d m0 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
        (MS (mkR (Z_to_bv 64 P27_RA_NOTE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (Z.b2z kf)) (Z_to_bv 64 (len - 1))
                 (Z_to_bv 64 (ac_sp F + 520)) (Z_to_bv 64 P_FMT_MUTATE) (Z_to_bv 64 (str_of_kf (Z.b2z kf))) (Z_to_bv 64 (Z.of_N mode)) (Z_to_bv 64 sn) (Z_to_bv 64 off)
                 (Z_to_bv 64 (if Z.of_N mode =? 2 then lenr else 0)) (Z_to_bv 64 mask)
                 (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (ac_sp F + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                 (Z_to_bv 64 psrc) y27 y28 y29 y30 y31)
            FR (Z_to_bv 64 P_DSL_NOTE') fc None m6 (seg_rom psegs))).
    { intros d6 c6 m6 copy' lenr y5 y6 y7 y27 y28 y29 y30 y31 V6 REL6 WF6 EA6 EHV EA EH ET EB EP EC ES EN EOB DINV6 MF6 CPY6 CL6 CB6 LRR SV6 MU6 WM6 MI6.
      assert (WG : wgrowP [(A + 16, A + 16 + newn); (ac_sp F + 520 + 168, ac_sp F + 520 + 176)] (ac_lo F) (ac_sp F) (ac_sp F + P_V_OFF) A newn).
      { unfold wgrowP, P_V_OFF, VSIZE. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
      assert (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU6| exact WM6| cbn; lia]).
      pose proof (P_A27_G2.ainv_close_grow librep hp LR_FRAME LR_ARENA F dB d5 d6 st5 m5 m6 _ c5 c6 LA LBL errv p A newn AOK GO MU6 WM6 WG MI6 ST6 V6 REL6 WF6 EA6 EHV EA EH ET EB EP EC ES EN) as AI6.
      eapply (mut_ph2b_r2 F d m0 d6 st5 m6 c6 LA LBL errv p A kind kf mode sn off len lenr mask newn psrc copy' (d_arena dB) scr w1
                m5 dB (pws c5) LBL);
        try first [exact AOK| reflexivity| exact FRM| exact AI6| exact EA6| exact LA3| exact CL6| exact CB6| exact NR| exact KD| exact MR| exact SNR| exact OFR| exact LR
                  | exact MKR| exact LRR| exact PSR| exact SV6| exact DINV6| exact MF6| lia].
      - rewrite EA. exact DA.
      - intros i o Hi HPo LP. unfold pws. rewrite EHV. fold (pws c5). apply (ZLOC i o Hi); [rewrite <- EH; exact HPo| exact LP].
      - replace (Z.to_nat newn) with (Z.to_nat (Z.of_nat (length (to_bytes copy)))) by (rewrite LCP; reflexivity). rewrite Nat2Z.id. exact CPY6.
      - eapply rw_cells_transport; [exact SCR| exact MU6| exact WM6| cbn; lia].
      - destruct HL as [hl HL0]. exists hl. eapply rw_cells_transport; [exact HL0| exact MU6| exact WM6| cbn; lia].
      - eapply rw_cells_transport; [exact K27| exact MU6| exact WM6| cbn; lia].
      - destruct LC as [lc LC0]. exists lc. eapply rw_cells_transport; [exact LC0| exact MU6| exact WM6| cbn; lia].
      - eapply presP_trans; [exact PR|]. eapply (P_A27_G2.presP_of_grow F st5 LA LBL m5 m6 _ p A newn); [exact AOK| exact HP| exact MU6| exact WM6| exact WG].
      - exact LRo.
      - rewrite ET, DT. reflexivity.
      - intros j Hj Hn. unfold pws. rewrite EHV. fold (pws c5). rewrite EH in Hn.
        destruct (h_p (nthN j (d_h d5) h_empty)) as [o|] eqn:EPo; [|congruence].
        assert (EPoB : h_p (nthN j (d_h dB) h_empty) = Some o) by (rewrite <- DH; exact EPo).
        destruct o as [bs|bs|z ds|z st0].
        + destruct (LR_BYTES m5 dB (pws c5) LA LBL j (ZO_raw bs) bs LRo Hj EPoB (or_introl eq_refl)) as (_ & _ & p2 & A2 & t2 & IN2 & EW & T2).
          apply in_lib_arena in IN2. pose proof (P_A27_G2.fresh_disjoint F st5 LA LBL m5 p A (newn + 16) (p2, A2, t2) HP (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
          cbn [blk_addr blk_size fst snd] in DJ. rewrite EW. unfold zlength in T2. lia.
        + destruct (LR_BYTES m5 dB (pws c5) LA LBL j (ZO_zbuf bs) bs LRo Hj EPoB (or_intror eq_refl)) as (_ & _ & p2 & A2 & t2 & IN2 & EW & T2).
          apply in_lib_arena in IN2. pose proof (P_A27_G2.fresh_disjoint F st5 LA LBL m5 p A (newn + 16) (p2, A2, t2) HP (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
          cbn [blk_addr blk_size fst snd] in DJ. rewrite EW. unfold zlength in T2. lia.
        + destruct (ZLOC j (ZO_def z ds) Hj EPo eq_refl) as (p2 & A2 & t2 & IN2 & L1 & L2).
          apply in_lib_arena in IN2. pose proof (P_A27_G2.fresh_disjoint F st5 LA LBL m5 p A (newn + 16) (p2, A2, t2) HP (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
          cbn [blk_addr blk_size fst snd] in DJ. lia.
        + destruct (ZLOC j (ZO_inf z st0) Hj EPo eq_refl) as (p2 & A2 & t2 & IN2 & L1 & L2).
          apply in_lib_arena in IN2. pose proof (P_A27_G2.fresh_disjoint F st5 LA LBL m5 p A (newn + 16) (p2, A2, t2) HP (or_introl (in_or_app _ _ _ (or_introl IN2)))) as DJ.
          cbn [blk_addr blk_size fst snd] in DJ. lia.
      - destruct SCo as (_ & _ & _ & _ & LA0 & q1 & q2 & q3 & q4 & Aa1 & Aa2 & Aa3 & Aa4 & j1 & j2 & j3 & ELA0 & _).
        rewrite ELA0, length_app. cbn [length]. lia. }
    (* ---- by mode ---- *)
    assert (M012 : mode = 0%N \/ mode = 1%N \/ mode = 2%N) by lia.
    destruct M012 as [EM|[EM|EM]]; subst mode.
    - (* mode 0: copy[off] ^= mask *)
      cbn [N.eqb]. apply implMD_ret_bind. cbv beta iota.
      apply implM_prefix. change (Z.of_N 0%N) with 0 in SV.
      eapply (tr_M5_r2 _ (ac_sp F) (Z.b2z kf) kind psrc sn 0 mask off newn len A c5 (to_bytes copy) w1 m5 FR fc);
        try first [exact V| exact WFC| exact MEMI| exact SV| exact CPY| exact LCP| lia].
      intros m6 y5 y6 y7 y28 y29 y30 y31. cbn [m5_out Z.eqb]. intros V6 CPY6 SV6 MU6 WM6 MI6. apply evt_done.
      replace (set_rng c5 (mv_rng c5)) with c5 in V6 by (destruct c5; reflexivity).
      eapply (CONT d5 c5 m6 (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask)) 0);
        try first [exact V6| exact REL| exact WF| exact EA5| reflexivity| exact DINV| exact MF| exact SV6| exact MU6| exact WM6| exact MI6| lia].
      + pose proof B0 as B0'. rewrite nthN_nth in B0'. replace (N.to_nat (Z.to_N off)) with (Z.to_nat off) in B0' by lia.
        unfold flip_at in CPY6. rewrite set_nthN_set_nth, to_bytes_set_nth, nthN_nth. rewrite nth_to_bytes in CPY6 by (unfold zlength in CL; lia).
        rewrite unsigned_lit8' in CPY6 by exact B0'. replace (N.to_nat (Z.to_N off)) with (Z.to_nat off) by lia. exact CPY6.
      + unfold zlength. rewrite KitFacts.length_set_nthN. exact CL.
      + apply bytes_ok_set_nthN; [exact CBY| apply lxor_byte; lia].
    - (* mode 1: nothing *)
      cbn [N.eqb]. apply implMD_ret_bind. cbv beta iota.
      apply implM_prefix. change (Z.of_N 1%N) with 1 in SV.
      eapply (tr_M5_r2 _ (ac_sp F) (Z.b2z kf) kind psrc sn 1 mask off newn len A c5 (to_bytes copy) w1 m5 FR fc);
        try first [exact V| exact WFC| exact MEMI| exact SV| exact CPY| exact LCP| lia].
      intros m6 y5 y6 y7 y28 y29 y30 y31. cbn [m5_out Z.eqb]. intros V6 CPY6 SV6 MU6 WM6 MI6. apply evt_done.
      replace (set_rng c5 (mv_rng c5)) with c5 in V6 by (destruct c5; reflexivity).
      eapply (CONT d5 c5 m6 copy len);
        try first [exact V6| exact REL| exact WF| exact EA5| reflexivity| exact DINV| exact MF| exact CPY6| exact CL| exact CBY| exact SV6| exact MU6| exact WM6| exact MI6| lia].
    - (* mode 2: fill copy[off .. off+len') *)
      cbn [N.eqb]. cbv zeta. specialize (NSN ltac:(lia)).
      set (len' := if newn - off <? len then newn - off else len).
      assert (LB : 1 <= len' /\ off + len' <= newn /\ len' <= len) by (subst len'; destruct (Z.ltb_spec (newn - off) len); lia).
      apply implMD_bind_assoc. unfold DslPrimD.dsl_fill. apply implMD_pure_bind.
      destruct (fill_bytes (N.to_nat (Z.to_N len')) (d_rng d5) []) as [fb x'] eqn:EFB. cbn [fst snd].
      apply implMD_ret_bind. cbv beta iota.
      assert (EK : N.to_nat (Z.to_N len') = Z.to_nat len') by lia. rewrite EK in EFB.
      pose proof (ByteFacts.fill_bytes_ok (Z.to_nat len') (d_rng d5) [] ltac:(constructor)) as FBO. rewrite EFB in FBO. cbn [fst] in FBO.
      pose proof (fill_bytes_length (Z.to_nat len') (d_rng d5)) as FBL. rewrite EFB in FBL. cbn [fst] in FBL.
      pose proof (KitFacts.fill_bytes_rng (Z.to_nat len') (d_rng d5) [] RNG) as FXR. rewrite EFB in FXR. cbn [snd] in FXR.
      apply implM_prefix. change (Z.of_N 2%N) with 2 in SV.
      eapply (tr_M5_r2 _ (ac_sp F) (Z.b2z kf) kind psrc sn 2 mask off newn len A c5 (to_bytes copy) w1 m5 FR fc);
        try first [exact V| exact WFC| exact MEMI| exact SV| exact CPY| exact LCP| lia].
      intros m6 y5 y6 y7 y28 y29 y30 y31.
      assert (ECL : clamp_len len sn off = len') by (subst len'; unfold clamp_len; rewrite <- NSN; destruct (Z.ltb_spec (len - 1) (newn - off)); destruct (Z.ltb_spec (newn - off) len); lia).
      unfold m5_out. rewrite Z.eqb_refl, ECL. replace (len' =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct (fillw (Z.to_nat len') off (mv_rng c5) (to_bytes copy)) as [cp' x''] eqn:EFW.
      pose proof (fillw_fill_bytes (Z.to_nat len') off (mv_rng c5) (to_bytes copy) ltac:(lia) ltac:(rewrite to_bytes_length; unfold zlength in CL; lia)) as [FW1 FW2].
      rewrite EFW in FW1, FW2. cbn [fst snd] in FW1, FW2. rewrite E25, EFB in FW1, FW2. cbn [fst snd] in FW1, FW2. subst cp' x''.
      intros V6 CPY6 SV6 MU6 WM6 MI6. apply evt_done.
      eapply (CONT (sd_rng d5 x') (set_rng c5 x') m6 (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len')) copy) len');
        try first [exact V6| exact EA5| reflexivity| exact SV6| exact MU6| exact WM6| exact MI6| lia].
      + unfold set_rng. vm_rel_from REL.
      + destruct WF; constructor; dvcbn; try assumption; exact FXR.
      + apply dinv_sd_rng; [exact DINV| exact FXR].
      + apply mf_sd_rng. exact MF.
      + rewrite to_bytes_app, to_bytes_app, to_bytes_firstn, to_bytes_skipn. replace (Z.to_nat (off + len')) with (Z.to_nat off + Z.to_nat len')%nat by lia. exact CPY6.
      + unfold zlength in CL |- *. rewrite !length_app, length_firstn, length_skipn, FBL. clear - CL LB OFR. lia.
      + apply Forall_app. split; [apply bytes_ok_firstn; exact CBY|]. apply Forall_app. split; [exact FBO| apply bytes_ok_skipn; exact CBY].
  Qed.
End ArmG3.
