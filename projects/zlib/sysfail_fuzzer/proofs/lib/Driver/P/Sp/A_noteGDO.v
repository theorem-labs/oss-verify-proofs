(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg F_syscalls StdioFiles Stdio_kit F_fwrite_so F_fwrite_so_proof RDriver_iface RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg F_vsnprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require ArgsOkD F_vsnprintf3 F_snfile.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require snprintf_c_proof_r2 SnprintfDynS note_siteGS note_siteGDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP ArmStmtS.

 
Lemma arg_okd_dest : forall (D DS : Z) m (lo sp : Z) w a,
  ArgsOkD.arg_okd 0 0 m lo sp w a -> lo <= D -> D + DS <= sp -> ArgsOkD.arg_okd D DS m lo sp w a.
Proof.
  intros D DS m lo sp w a H H1 H2. destruct a as [s|i|u|d|i|u]; cbn [ArgsOkD.arg_okd] in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D5 & D6). exists slack.
  repeat (split; [first [assumption | lia]|]). lia.
Qed.
Lemma args_okd_dest : forall (D DS : Z) m (lo sp : Z) (ws : list word) (args : list parg),
  ArgsOkD.args_okd 0 0 m lo sp ws args -> lo <= D -> D + DS <= sp -> ArgsOkD.args_okd D DS m lo sp ws args.
Proof.
  intros D DS m lo sp ws args. revert ws. induction args as [|a args IH]; intros ws H H1 H2; [destruct ws; exact I|].
  cbn [ArgsOkD.args_okd] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [eapply arg_okd_dest; eassumption | apply IH; assumption].
Qed.

 
Lemma arg_dyn_slack_cut : forall (m : word -> option byte) (a : Z) (s : list Z),
  SnprintfDynS.str_dyn m a s -> exists slack : list byte, bytes_at psegsS m a (zb s ++ Z_to_bv 8 0 :: slack) /\ zlength slack = str_pad a s.
Proof.
  intros m a s (A0 & AB & HF & SL). destruct SL as (slack & BY & PAD).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_common.zb_length in PAD.
  pose proof (Z.mod_pos_bound (- (a + zlength s + 1)) 8 ltac:(lia)) as PB.
  exists (firstn (Z.to_nat (str_pad a s)) slack). unfold str_pad in *. unfold zlength in *.
  split.
  - rewrite <- (firstn_skipn (Z.to_nat ((- (a + Z.of_nat (length s) + 1)) mod 8)) slack) in BY.
    rewrite app_comm_cons, app_assoc in BY. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BY)).
  - rewrite length_firstn. lia.
Qed.

 
Lemma args_dynN_okd : forall (m : word -> option byte) (F : ArmStmtS.actxS) (sp : Z) (ws : list word) (args : list parg),
  ArmStmtS.ac_lo F < sp -> note_siteGDS.args_dynN_S m F sp ws args -> ArgsOkD.args_okd 0 0 m (ArmStmtS.ac_lo F) sp ws args.
Proof.
  intros m F sp ws args LT. revert ws. induction args as [|a args IH]; intros ws H; [destruct ws; exact I|].
  destruct ws as [|w ws]; [destruct H|]. cbn [note_siteGDS.args_dynN_S ArgsOkD.args_okd] in H |- *. destruct H as [Ha Hr].
  split; [| apply IH; exact Hr].
  destruct a as [s|i|u|d|i|u]; cbn [note_siteGDS.arg_dynN_S Pf_iface.arg_static ArgsOkD.arg_okd] in Ha |- *;
    [| exact Ha | exact Ha | destruct Ha | exact Ha | exact Ha].
  destruct Ha as [SD AP]. pose proof SD as (A0 & AB & HF & _).
  destruct (arg_dyn_slack_cut m (bv_unsigned w) s SD) as (slack & BY & SL).
  pose proof (Z.mod_pos_bound (- (bv_unsigned w + zlength s + 1)) 8 ltac:(lia)) as PB.
  pose proof (zlength_nonneg' s) as L0. unfold Pf_iface.str_pad, snprintf_c_proof_r2.str_pad in *.
  assert (FR : bv_unsigned w + zlength s + 1 + zlength slack <= ArmStmtS.ac_lo F \/ sp <= bv_unsigned w).
  { destruct (Z_le_gt_dec (bv_unsigned w + zlength s + 1 + zlength slack) (ArmStmtS.ac_lo F)) as [Hle|Hgt]; [left; exact Hle|].
    destruct (Z_le_gt_dec sp (bv_unsigned w)) as [Hle2|Hgt2]; [right; exact Hle2|]. exfalso.
    assert (FP : SnprintfDynS.str_dyn_fp (bv_unsigned w) s (Z.max (bv_unsigned w) (ArmStmtS.ac_lo F))).
    { unfold SnprintfDynS.str_dyn_fp, Pf_iface.str_pad, snprintf_c_proof_r2.str_pad. lia. }
    specialize (AP _ FP). unfold note_siteGS.noteW_GS in AP. inversion AP as [|x l HX HR]; subst. cbn [fst snd] in HX. apply HX. lia. }
  exists slack.
  split; [exact BY|]. split; [exact HF|]. split; [lia|]. split; [exact A0|]. split; [exact FR|]. split; [lia|]. lia.
Qed.

Definition vsnprintf_cd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 VSN_N -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegsS m D [CB (Z.to_nat VSN_N) junk] ->
    fmt_static A fmt = true ->
    va_area m VA slots -> ArgsOkD.args_okd D VSN_N m lo q slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsS m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsS m -> frm0 fc ->
    (q <= D) -> (D + VSN_N <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    (D + VSN_N <= VA \/ VA + 8 * zlength slots <= D) ->
    evt psegsS (vsnprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D VSN_N r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 F_snfile.VSNPRINTF) fc None m (seg_rom psegsS)).

Theorem vsnprintf_cd_proof : vsnprintf_cd_stmt.
Proof.
  unfold vsnprintf_cd_stmt. intros until canary. cbv zeta.
  intros Ha0 Ha1 Ha2 Ha3 DST FS VAA AS PP FPC ST LO GLO SSP MI FRM HD HDhi HVA VAHI SEPD.
  destruct (fmt_static_facts m A fmt FS MI) as (BY & HF & P1 & HA0 & HA).
  pose proof (rw_cells_bound _ _ _ _ DST) as DB.
  eapply F_vsnprintf3.vsnprintfd_proof; try eassumption; unfold VSN_N in *; try lia.
Qed.

Section VnoteD.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.
  Hypothesis VSND : vsnprintf_cd_stmt.
  Local Notation vnv_tail := (P_vnote.vnv_tail get_so set_so GS SS TW).
  Local Notation P_vnote_post := (P_vnote.P_vnote_post get_so).
  Local Notation P_vnote_postf := (P_vnote.P_vnote_postf get_so).

  Lemma P_dsl_vnote_specD : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrPS.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 ->
    VAT psegsS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> ArgsOkD.args_okd 0 0 m lo sp ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegsS m sp (u64s stw) ->
    stk psegsS m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_post sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 S_DSL_VNOTE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 V WF B1 B2 FS AS PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    unfold P_VNOTE_DEPTH, DSL_LINE_CLIP in *.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegsS m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegsS with psegsS in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    unfold S_DSL_VNOTE.
    eapply (implM_evt psegsS). 2:{ intros ms' H; exact H. } cbv beta.
    

    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegsS mx (sp + -336) [CB 248 ?jj; C8 x9; C8 x8; C8 ?rav], FR : rw_cells psegsS mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (rw_cells_split_CB psegsS mx (sp + -336) [] 248 jj [C8 x9; C8 x8; C8 rav] [8; 240]%nat FR0 eq_refl) as FR0s;
      cbn [mk_CB_cells app] in FR0s;
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR0s) as [FRJ FRDS]; cbn [cells_size csize Nat.add] in FRDS;
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FRDS) as [DSTC FRS]; cbn [cells_size csize Nat.add] in FRS;
      pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) FR) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      clear FR0 FR0s FRDS
    end end.
    replace (sp + -336 + Z.of_nat 8) with (sp + -328) in DSTC by lia.
    replace (sp + -336 + Z.of_nat 8 + Z.of_nat 240) with (sp + -336 + 248) in FRS by lia.
    replace (sp + -64 + Z.of_nat 16) with (sp + -48) in FRva by lia.
     
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw)) end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
     
    eapply evt_cut.
    { eapply (VSND _ (Z_to_bv 64 (sp + -336))) with (lo := lo) (canary := canary) (slots := [x12; x13; x14; x15; x16; x17] ++ stw);
        rewrite ?unsigned_lit by lia;
        [ reflexivity | reflexivity | reflexivity | reflexivity
        | exact DSTC | exact FS | exact VAA | (eapply ArgsOkD.args_okd_lower; [eapply ArgsOkD.args_okd_frame; [eapply args_okd_dest; [exact AS| lia| unfold VSN_N; lia]| eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia]| lia]) | exact PP | exact FPC
        | exact ST | unfold VSN_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | assumption | exact FRM
        | unfold VSN_N; lia | unfold VSN_N; lia | lia
        | unfold zlength in *; rewrite ?length_app; cbn [length Nat.add]; lia
        | left; unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FtF & ST1 & SSP1 & LINE1).
    rewrite ?unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_vnote_v + 0x24))) by (cbn; lia).
    unfold VSN_N in MU1, LINE1.
    lazymatch type of MU1 with munch _ ?mq _ =>
      pose proof (stdout_file_munch _ m mq _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (stdout_file_munch _ mq m1 _ MU1 WM1 ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF0) as SOFt;
      transport_after_call psegsS mq m1 MU1 WM1 end.
    clear FR VAA SOF SOF0. try clear STWB.
    pose proof (rw_cells_transport psegsS _ m m1 _ _ V MUs WMs ltac:(cbn; lia)) as V1. clear V.
    set (o := concat ps) in *. subst r. set (rr := zlength o) in *.
     
    zstep. br_f Bneg. clear Bneg. zstep. zstep. zstep.
     
    assert (KEQ : Z.min (zlength o) (240 - 1) = Z.min rr 239) by (subst rr; f_equal; lia).
    rewrite KEQ in LINE1.
    assert (FEQ : firstn (Z.to_nat (Z.min rr 239)) o = firstn (Z.to_nat 239) o).
    { destruct (Z.le_gt_cases rr 239) as [LE|GT].
      - rewrite Z.min_l by lia. subst rr. unfold zlength. rewrite Nat2Z.id. rewrite firstn_all. symmetry. apply firstn_all2. unfold zlength in LE. lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FEQ in LINE1.
    assert (LINE2 : rw_cells psegsS m1 (sp + -328) ([CB (Z.to_nat (Z.min rr 239)) (zb (firstn (Z.to_nat 239) o))] ++
                      CB (cells_size [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) (cells_bytes [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) :: [])).
    { apply rw_cells_merge. cbn [app]. exact LINE1. }
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in LINE2. rewrite app_nil_r in LINE2.
    match type of LINE2 with context [CB ?k (Z_to_bv 8 0 :: junk1)] =>
      replace k with (Z.to_nat (240 - Z.min rr 239)) in LINE2 by lia end.
    assert (TAIL : forall (m2 : word -> option byte) (y11 : word),
      m2 = m1 ->
      evt psegsS (implM psegsS (if vnote_emitted v (zlength (firstn (Z.to_nat 239) o)) then stdout_fwritex get_so set_so (firstn (Z.to_nat 239) o) else mret tt) st
                   (P_vnote_post sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v (zlength (firstn (Z.to_nat 239) o))
                      (vnote_emitted v (zlength (firstn (Z.to_nat 239) o))) lo canary m))
        (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_vnote_v + 0x24))) (Z_to_bv 64 (sp + -336)) gp tp t0' t1' t2' (Z_to_bv 64 vA) (Z_to_bv 64 0) (Z_to_bv 64 rr) y11 (Z_to_bv 64 (Z.min rr 239)) a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Ft (Z_to_bv 64 (addr! (AddrPS.f_dsl_vnote_v + 0x38))) fc1 None m2 (seg_rom psegsS))).
    2:{ destruct (Z.ltb_spec rr 239) as [LT|GE].
        - br_t Bm. clear Bm. rewrite Z.min_l in TAIL by lia. apply TAIL. reflexivity.
        - br_f Bm. clear Bm. zstep. rewrite Z.min_r in TAIL by lia. apply TAIL. reflexivity. }
    intros m2 y11 ->.
    replace (sp + -328) with (sp + -336 + 8) in LINE2 by lia.
    assert (LL : zlength (firstn (Z.to_nat 239) o) = Z.min rr 239).
    { subst rr. unfold zlength. rewrite length_firstn. lia. }
    apply evt_done. rewrite !LL.
    eapply implM_post_evt_sp.
    { eapply (vnv_tail false 0 (sp + -336) vA (Z.min rr 239) rr lo v st canary _ x8 x9) with (lineb := firstn (Z.to_nat 239) o);
        [ left; split; reflexivity | exact LO0 | lia | lia | exact VB | exact V1 | exact WF | lia | lia | reflexivity | exact LR
        | exact LL | apply Forall_firstn'; exact BYc
        | exact FRJ | exact LINE2 | exact FRS | exact ST1
        | exact SOFt | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | exact MI1 | exact FRM1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & m3 & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    replace (sp + -336 + 272) with (sp + -64) in * by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_vnote + 0x3c))) by (cbn; lia).
     
    pose proof (rw_cells_transport psegsS _ m1 m3 _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3.
    pose proof (rw_cells_transport psegsS _ m1 m3 _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3.
    zstep. zstep. zstep.
     
    assert (FRsh : rw_cells psegsS m3 (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. replace (sp + -64 + Z.of_nat 16) with (sp + -48) by lia. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegsS m3 (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    apply evt_done. unfold P_vnote.P_vnote_post, P_vnote.P_vnote_postf. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.

  Lemma P_dsl_note_specD : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrPS.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 ->
    VAT psegsS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> ArgsOkD.args_okd 0 0 m lo sp ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegsS m sp (u64s stw) ->
    stk psegsS m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsS m -> frm0 fc ->
    implM psegsS (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_postf true l sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 P_DSL_NOTE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 V WF B1 B2 FS AS PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    unfold P_VNOTE_DEPTH, DSL_LINE_CLIP in *.
    pose proof (printf_pieces_length _ _ _ _ PP) as ER.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp); (vA + 144, vA + 168); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegsS m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegsS with psegsS in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    unfold P_DSL_NOTE.
    eapply (implM_evt psegsS). 2:{ intros ms' H; exact H. } cbv beta.
    

    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegsS mx (sp + -336) [CB 248 ?jj; C8 x9; C8 x8; C8 ?rav], FR : rw_cells psegsS mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (rw_cells_split_CB psegsS mx (sp + -336) [] 248 jj [C8 x9; C8 x8; C8 rav] [8; 240]%nat FR0 eq_refl) as FR0s;
      cbn [mk_CB_cells app] in FR0s;
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR0s) as [FRJ FRDS]; cbn [cells_size csize Nat.add] in FRDS;
      pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FRDS) as [DSTC FRS]; cbn [cells_size csize Nat.add] in FRS;
      pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) FR) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      clear FR0 FR0s FRDS
    end end.
    replace (sp + -336 + Z.of_nat 8) with (sp + -328) in DSTC by lia.
    replace (sp + -336 + Z.of_nat 8 + Z.of_nat 240) with (sp + -336 + 248) in FRS by lia.
    replace (sp + -64 + Z.of_nat 16) with (sp + -48) in FRva by lia.
     
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw)) end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
     
    eapply evt_cut.
    { eapply (VSND _ (Z_to_bv 64 (sp + -336))) with (lo := lo) (canary := canary) (slots := [x12; x13; x14; x15; x16; x17] ++ stw);
        rewrite ?unsigned_lit by lia;
        [ reflexivity | reflexivity | reflexivity | reflexivity
        | exact DSTC | exact FS | exact VAA | (eapply ArgsOkD.args_okd_lower; [eapply ArgsOkD.args_okd_frame; [eapply args_okd_dest; [exact AS| lia| unfold VSN_N; lia]| eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia]| lia]) | exact PP | exact FPC
        | exact ST | unfold VSN_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | assumption | exact FRM
        | unfold VSN_N; lia | unfold VSN_N; lia | lia
        | unfold zlength in *; rewrite ?length_app; cbn [length Nat.add]; lia
        | left; unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc1 & junk1 & m1 & -> & MU1 & WM1 & MI1 & FRM1 & FtF & ST1 & SSP1 & LINE1).
    rewrite ?unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_vnote_v + 0x24))) by (cbn; lia).
    unfold VSN_N in MU1, LINE1.
    lazymatch type of MU1 with munch _ ?mq _ =>
      pose proof (stdout_file_munch _ m mq _ MUs WMs ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (stdout_file_munch _ mq m1 _ MU1 WM1 ltac:(intros a Ha; unfold stdout_addr in Ha; cbn; lia) SOF0) as SOFt;
      transport_after_call psegsS mq m1 MU1 WM1 end.
    clear FR VAA SOF SOF0. try clear STWB.
    pose proof (rw_cells_transport psegsS _ m m1 _ _ V MUs WMs ltac:(cbn; lia)) as V1. clear V.
    set (o := concat ps) in *. subst r. set (rr := zlength o) in *.
     
    zstep. br_f Bneg. clear Bneg. zstep. zstep. zstep.
     
    assert (KEQ : Z.min (zlength o) (240 - 1) = Z.min rr 239) by (subst rr; f_equal; lia).
    rewrite KEQ in LINE1.
    assert (FEQ : firstn (Z.to_nat (Z.min rr 239)) o = firstn (Z.to_nat 239) o).
    { destruct (Z.le_gt_cases rr 239) as [LE|GT].
      - rewrite Z.min_l by lia. subst rr. unfold zlength. rewrite Nat2Z.id. rewrite firstn_all. symmetry. apply firstn_all2. unfold zlength in LE. lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FEQ in LINE1.
    assert (LINE2 : rw_cells psegsS m1 (sp + -328) ([CB (Z.to_nat (Z.min rr 239)) (zb (firstn (Z.to_nat 239) o))] ++
                      CB (cells_size [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) (cells_bytes [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) :: [])).
    { apply rw_cells_merge. cbn [app]. exact LINE1. }
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in LINE2. rewrite app_nil_r in LINE2.
    match type of LINE2 with context [CB ?k (Z_to_bv 8 0 :: junk1)] =>
      replace k with (Z.to_nat (240 - Z.min rr 239)) in LINE2 by lia end.
    assert (TAIL : forall (m2 : word -> option byte) (y11 : word),
      m2 = m1 ->
      evt psegsS (implM psegsS (if vnote_emitted v (zlength (firstn (Z.to_nat 239) o)) then stdout_fwritex get_so set_so (firstn (Z.to_nat 239) o) else mret tt) st
                   (P_vnote_postf true (firstn (Z.to_nat 239) o) sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v (zlength (firstn (Z.to_nat 239) o))
                      (vnote_emitted v (zlength (firstn (Z.to_nat 239) o))) lo canary m))
        (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_vnote_v + 0x24))) (Z_to_bv 64 (sp + -336)) gp tp t0' t1' t2' (Z_to_bv 64 vA) (Z_to_bv 64 1) (Z_to_bv 64 rr) y11 (Z_to_bv 64 (Z.min rr 239)) a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Ft (Z_to_bv 64 (addr! (AddrPS.f_dsl_vnote_v + 0x38))) fc1 None m2 (seg_rom psegsS))).
    2:{ destruct (Z.ltb_spec rr 239) as [LT|GE].
        - br_t Bm. clear Bm. rewrite Z.min_l in TAIL by lia. apply TAIL. reflexivity.
        - br_f Bm. clear Bm. zstep. rewrite Z.min_r in TAIL by lia. apply TAIL. reflexivity. }
    intros m2 y11 ->.
    replace (sp + -328) with (sp + -336 + 8) in LINE2 by lia.
    assert (LL : zlength (firstn (Z.to_nat 239) o) = Z.min rr 239).
    { subst rr. unfold zlength. rewrite length_firstn. lia. }
    apply evt_done. rewrite !LL.
    eapply implM_post_evt_sp.
    { eapply (vnv_tail true 1 (sp + -336) vA (Z.min rr 239) rr lo v st canary _ x8 x9) with (lineb := firstn (Z.to_nat 239) o);
        [ right; split; reflexivity | exact LO0 | lia | lia | exact VB | exact V1 | exact WF | lia | lia | reflexivity | exact LR
        | exact LL | apply Forall_firstn'; exact BYc
        | exact FRJ | exact LINE2 | exact FRS | exact ST1
        | exact SOFt | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | exact MI1 | exact FRM1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & m3 & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    replace (sp + -336 + 272) with (sp + -64) in * by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_note + 0x3c))) by (cbn; lia).
     
    pose proof (rw_cells_transport psegsS _ m1 m3 _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3.
    pose proof (rw_cells_transport psegsS _ m1 m3 _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3.
    zstep. zstep. zstep.
     
    assert (FRsh : rw_cells psegsS m3 (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. replace (sp + -64 + Z.of_nat 16) with (sp + -48) by lia. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegsS m3 (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    apply evt_done. unfold P_vnote.P_vnote_postf. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.
End VnoteD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model PA_note.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import A_noteGO.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ANoteGDO.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvSc librep hp).

   
  Lemma note_siteGD : note_siteGDS.note_siteGDS_body librep hp.
  Proof.
    unfold note_siteGDS.note_siteGDS_body.
    intros until fc. intros AOK MI FRM FSZ SP16 SPD SPLO STWB FS AS REN FPC LLR BY STWL OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold S_VNOTE_DEPTH in SPLO.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME in *.
    pose proof S_V_OFF_val as EVO.    
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_out_written _ WF) as ROW. pose proof (vw_out_bytes _ WF) as ROB.
    unfold wz in *.
    pose proof (RHEAP_ssp _ _ _ HP) as SSP.
    assert (SPC : stdout_ptr_cells m) by (destruct UP as [U1 U2]; split; [exact U1| exact U2]).
     
    destruct REN as (ps & PP & CAT). subst line.
    assert (LEN239 : firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) = concat ps).
    { apply firstn_all2. unfold zlength in LLR. change (Z.to_nat DSL_LINE_CLIP) with 239%nat. Lia.lia. }
    destruct (stk_split _ _ _ sp _ ST ltac:(Lia.lia)) as [STlo SThi].
     
    unfold znote, DslPrimD.dsl_note.
    eapply (implM_dsl_vnote_v Lz eq_refl eq_refl true (concat ps) d st (vnote_emitted c (zlength (firstn 239 (concat ps))))).
    { unfold vnote_emitted, vnote_em, P_vnote.DSL_OUT_MAX. rewrite E9, E23. destruct (d_terse d); cbn [zb Z.eqb negb andb]; reflexivity. }
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in *.
    eapply implM_post_evt_sp.
    { eapply implM_keeps with (f := ps_heap).
      2:{ destruct (vnote_emitted c (zlength (firstn 239 (concat ps)))); [apply stdout_fwritex_k; intros; reflexivity| apply keeps_ret]. }
      eapply (P_dsl_note_specD ps_so set_so_ps (fun s0 so => eq_refl) (fun s0 so so' => eq_refl) TW vsnprintf_cd_proof
                sp (ac_sp F + S_V_OFF) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | Lia.lia | Lia.lia
        | exact SP16
        | exact V | exact WFC | rewrite E22; Lia.lia | rewrite E23; Lia.lia
        | exact FS | apply args_dynN_okd; [Lia.lia| exact AS] | exact PP | exact FPC | Lia.lia | exact BY | exact STWB
        | exact STlo | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM0 ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    rewrite LEN239 in *.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [reflexivity|]. cbn [snd].
    assert (FRM2 : rw_cells psegsS m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (concat ps) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
     
    assert (ESV : d_steps (vnote_d true (concat ps) d) = d_steps d).
    { unfold vnote_d. repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; reflexivity. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (concat ps) d) st st2 m m'
                [(ac_lo F, sp); (ac_sp F + S_V_OFF + 144, ac_sp F + S_V_OFF + 168); (AddrPS.d___stdout_FILE, AddrPS.d___stdout_FILE + 232); ((addr! (AddrPS.d_stdout__buf + 0x8)), (addr! (AddrPS.d_stdout__buf + 0x8)) + 1024)] []
                c _ LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact HP| exact CB| exact LR| exact AEF| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8
                  | exact GZ| exact ESV].
      + apply warm_cons_stk; [Lia.lia| unfold S_V_OFF; Lia.lia|]. apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      + 

        pose proof (stk_release psegsS m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ ST ltac:(Lia.lia)) as [_ STH].
        assert (STH' : stk psegsS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F)).
        { eapply stk_transport; [exact STH| exact MU| exact WM|]. intros x Hx. left. cbn. repeat split; Lia.lia. }
        eapply stk_merge; [exact STF| exact STH'| Lia.lia].
      +  
        eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; Lia.lia|]. constructor; [right; left; cbn; Lia.lia|]. constructor; [right; right; cbn; Lia.lia| constructor].
      + apply vnote_rel. exact REL.
      + apply vnote_wf; [exact WF| Lia.lia| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    -  
      eapply (presS_armV F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
      apply wpresV_cons_stk; [Lia.lia| unfold S_DS_FRAME; Lia.lia|]. apply wpresV_cons_V; [unfold S_V_OFF; Lia.lia| unfold S_V_OFF; Lia.lia|].
      apply wpresV_cons_file. apply wpresV_cons_buf. apply wpresV_nil.
  Qed.
End ANoteGDO.

 
Theorem note_siteGDS_proof {rc : runConstT} : note_siteGDS.note_siteGDS_stmt.
Proof. intros librep hp LRF LRV TW. exact (note_siteGD librep hp LRF LRV TW). Qed.
