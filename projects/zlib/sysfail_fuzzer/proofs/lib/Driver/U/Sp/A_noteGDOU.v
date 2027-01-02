(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr ITree Nodes Decode SysStep MonadX InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Stdio_kit F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg F_vsnprintf F_vfprintf Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_snfile.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_vnote.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition vsnprintf_cd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    let q := bv_unsigned sp in
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 VSN_N -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells psegsUS m D [CB (Z.to_nat VSN_N) junk] ->
    fmt_static A fmt = true ->
    va_area m VA slots -> args_okd D VSN_N m lo q slots args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    stk psegsUS m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (q <= D) -> (D + VSN_N <= 2^47) ->
    (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    (D + VSN_N <= VA \/ VA + 8 * zlength slots <= D) ->
    evt psegsUS (vsnprintf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D VSN_N r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 F_snfile.VSNPRINTF) fc None m (seg_rom psegsUS)).

 
Lemma arg_okd_redest : forall D DS D' DS' m lo sp w a,
  arg_okd D DS m lo sp w a -> lo <= D' -> D' + DS' <= sp -> arg_okd D' DS' m lo sp w a.
Proof.
  intros D DS D' DS' m lo sp w a H H1 H2. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D5 & D6). exists slack.
  repeat (split; [first [assumption | lia]|]). lia.
Qed.
Lemma args_okd_redest : forall D DS D' DS' m lo sp ws args,
  args_okd D DS m lo sp ws args -> lo <= D' -> D' + DS' <= sp -> args_okd D' DS' m lo sp ws args.
Proof.
  intros D DS D' DS' m lo sp ws args. revert ws. induction args as [|a args IH]; intros ws H H1 H2; [destruct ws; exact I|].
  cbn [args_okd] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [eapply arg_okd_redest; eassumption | apply IH; assumption].
Qed.

Section VnoteD.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.
  Hypothesis VSND : vsnprintf_cd_stmt.

  Lemma dsl_vnote_v_specD : forall (sp vA lo A VA fold : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (line : list Z)
      (slots : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) line in let em := vnote_emitted v (zlength l) in
    GLOBALS_TOP <= lo -> lo + VNV_DEPTH <= sp -> sp <= vA -> vA + VSIZE <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    sp <= VA -> VA + 8 * zlength slots <= 2^64 ->
    VAT psegsUS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> va_area m VA slots -> args_okd lo 1 m lo sp slots args -> renders fmt args line -> fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line -> 0 <= fold < 2^64 ->
    stk psegsUS m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsUS m -> frm0 fc ->
    implM psegsUS (if em then stdout_fwritex get_so set_so l else mret tt) st
          (vnv_post get_so sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra vA fold v l em lo canary m)
          (MS (mkR ra (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 fold) (Z_to_bv 64 A) (Z_to_bv 64 VA) x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_VNOTE_V) fc None m (seg_rom psegsUS)).
  Proof using GS SS TW VSND.
    intros until x31. cbv zeta. intros LO0 LO SPV VB SP16 VA8 VAlo VAhi V WF B1 B2 FS VAA AOK REN FPC LR BY FR ST SOF SSP SPC MI FRM.
    unfold VNV_DEPTH, DSL_LINE_CLIP, GLOBALS_TOP, VSIZE, U_DSL_VNOTE_V in *.
    destruct (renders_elim _ _ _ REN) as (ps & r & PP & CC & ER). subst line.
    unfold va_area in VAA. pose proof (bytes_at_bound _ _ _ _ VAA) as VAB. rewrite u64s_length in VAB.
    assert (LSW : 0 <= zlength slots) by (unfold zlength; lia).
    pose proof (munch_refl [(lo, sp); (vA + 144, vA + 168); (AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232); ((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegsUS m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegsUS with psegsUS in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    eapply (implM_evt psegsUS). 2:{ intros ms' H; exact H. } cbv beta.
     
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegsUS mx (sp + -272) (CB 240 ?jj :: ?saves) |- _ =>
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FR0) as [DSTC FRS]; cbn [cells_size csize Nat.add] in FRS; clear FR0
    end end.
    replace (sp + -272 + Z.of_nat 240) with (sp + -272 + 240) in FRS by lia.
     
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (AOKc : args_okd (sp + -272) VSN_N mx lo (sp + -272) slots args)
    end.
    { apply (args_okd_lower _ _ _ lo sp); [| lia].
      eapply args_okd_redest; [| lia | unfold VSN_N; lia].
      eapply args_okd_frame; [exact AOK|].
      eapply munch_weaken; [| exact MUs]. unfold sub_fp; cbn [outside]; intros; lia. }
    clear AOK.
     
    eapply evt_cut.
    { eapply (VSND _ (Z_to_bv 64 (sp + -272))) with (lo := lo) (canary := canary) (slots := slots);
        rewrite ?unsigned_lit by lia;
        [ reflexivity | reflexivity | reflexivity | reflexivity
        | exact DSTC | exact FS | exact VAA | exact AOKc | exact PP | exact FPC
        | exact ST | unfold VSN_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT| exact GUARD] | assumption | exact FRM
        | unfold VSN_N; lia | unfold VSN_N; lia | lia | lia
        | left; unfold VSN_N; lia ]. }
    cbv beta. intros ms1 PO1.
    destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc1 & junk1 & mA & -> & MU1 & WM1 & MI1 & FRM1 & FtF & ST1 & SSP1 & LINE1).
    rewrite ?unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_vnote_v + 0x28))) by (cbn; lia).
    unfold VSN_N in MU1, LINE1.
    lazymatch type of MU1 with munch _ ?mq _ =>
      pose proof (so_file_munch _ m mq _ MUs WMs ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (so_file_munch _ mq mA _ MU1 WM1 ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF0) as SOFt;
      transport_after_call psegsUS mq mA MU1 WM1 end.
    clear VAA SOF SOF0 AOKc.
    pose proof (rw_cells_transport psegsUS _ m mA _ _ V MUs WMs ltac:(cbn; lia)) as V1. clear V.
    set (o := concat ps) in *. subst r. set (rr := zlength o) in *.
     
    zstep. br_f Bneg. clear Bneg. zstep. zstep. zstep.
     
    assert (KEQ : Z.min (zlength o) (240 - 1) = Z.min rr 239) by (subst rr; f_equal; lia).
    rewrite KEQ in LINE1.
    assert (FEQ : firstn (Z.to_nat (Z.min rr 239)) o = firstn (Z.to_nat 239) o).
    { destruct (Z.le_gt_cases rr 239) as [LE|GT].
      - rewrite Z.min_l by lia. subst rr. unfold zlength. rewrite Nat2Z.id. rewrite firstn_all. symmetry. apply firstn_all2. unfold zlength in LE. lia.
      - rewrite Z.min_r by lia. reflexivity. }
    rewrite FEQ in LINE1.
    assert (LINE2 : rw_cells psegsUS mA (sp + -272) ([CB (Z.to_nat (Z.min rr 239)) (zb (firstn (Z.to_nat 239) o))] ++
                      CB (cells_size [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) (cells_bytes [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (240 - 1 - Z.min rr 239)) junk1]) :: [])).
    { apply rw_cells_merge. cbn [app]. exact LINE1. }
    cbn [cells_size csize cells_bytes cbytes app Nat.add] in LINE2. rewrite app_nil_r in LINE2.
    match type of LINE2 with context [CB ?k (Z_to_bv 8 0 :: junk1)] =>
      replace k with (Z.to_nat (240 - Z.min rr 239)) in LINE2 by lia end.
    assert (LL : zlength (firstn (Z.to_nat 239) o) = Z.min rr 239).
    { subst rr. unfold zlength. rewrite length_firstn. lia. }
    assert (TAIL :
      evt psegsUS (fun ms2 => implM psegsUS (if vnote_emitted v (zlength (firstn (Z.to_nat 239) o)) then stdout_fwritex get_so set_so (firstn (Z.to_nat 239) o) else mret tt) st
                   (vnv_post get_so sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra vA fold v (firstn (Z.to_nat 239) o)
                      (vnote_emitted v (zlength (firstn (Z.to_nat 239) o))) lo canary m) ms2)
        (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_dsl_vnote_v + 0x28))) (Z_to_bv 64 (sp + -272)) gp tp t0' t1' t2' (Z_to_bv 64 vA) (Z_to_bv 64 (Z.min rr 239)) (Z_to_bv 64 239) a1' a2' a3' a4' a5' a6' a7'
                 (Z_to_bv 64 fold) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Ft (Z_to_bv 64 (addr! (AddrUS.f_dsl_vnote_v + 0x3c))) fc1 None mA (seg_rom psegsUS))).
    2:{ destruct (Z.ltb_spec rr 239) as [LT|GE].
        - br_t Bm. clear Bm. rewrite Z.min_l in TAIL by lia. apply TAIL.
        - br_f Bm. clear Bm. zstep. rewrite Z.min_r in TAIL by lia. apply TAIL. }
    apply evt_done. rewrite !LL.
    eapply implM_post_evt_sp.
    { eapply (vnv_tail get_so set_so GS SS TW (sp + -272) vA (Z.min rr 239) rr fold lo v st canary ra x8 x9 x18) with (lineb := firstn (Z.to_nat 239) o);
        [ unfold GLOBALS_TOP; exact LO0 | lia | lia | unfold VSIZE; lia | exact VA8 | exact V1 | exact WF | lia | lia | unfold DSL_LINE_CLIP; reflexivity | exact LR
        | exact LL | apply Forall_firstn'; exact BY | exact FR
        | exact LINE2 | exact FRS | exact ST1
        | exact SOFt | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | exact MI1 | exact FRM1 ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & mB & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    replace (sp + -272 + 272) with sp in * by lia.
    apply evt_done. unfold vnv_post. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.

  

  Lemma dsl_note_specD : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (line : list Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) line in let em := vnote_emitted v (zlength l) in
    GLOBALS_TOP <= lo -> lo + VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + VSIZE <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegsUS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_okd lo 1 m lo sp ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line -> fp_calls (length fmt) fmt args = [] ->
    1 <= zlength line < 2^31 -> Forall (fun c => 0 <= c < 256) line ->
    bytes_at psegsUS m sp (u64s stw) ->
    stk psegsUS m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsUS m -> frm0 fc ->
    implM psegsUS (if em then stdout_fwritex get_so set_so l else mret tt) st
          (vnv_post get_so sp gp tp x8 x9 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA 1 v l em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_NOTE) fc None m (seg_rom psegsUS)).
  Proof using GS SS TW VSND.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AOK REN FPC LR BY STWB ST SOF SSP SPC MI FRM.
    unfold VNOTE_DEPTH, GLOBALS_TOP, VSIZE in *.
    assert (LSW : 0 <= zlength stw) by (unfold zlength; lia).
    pose proof (bytes_at_bound _ _ _ _ STWB) as STB. rewrite u64s_length in STB.
    pose proof (munch_refl [(lo, sp)] m) as MUs. pose proof (wmono_refl psegsUS m) as WMs.
    pose proof SSP as SSP0. destruct SSP as [GOT GUARD]. change psegsUS with psegsUS in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
    pose proof SPC as SPC0. destruct SPC as [GOTC CONC]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOTC, CONC.
    eapply (implM_evt psegsUS). 2:{ intros ms' H; exact H. } cbv beta.
    

    zstep. carve_frame 64%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch goal with FR0 : rw_cells psegsUS mx (sp + -64) (C8 ?w0 :: C8 x1 :: ?vas) |- _ =>
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) FR0) as [FRlo FRva]; cbn [cells_size csize Nat.add] in FRva;
      pose proof (so_file_munch _ m mx _ MUs WMs ltac:(intros a Ha; unfold so_addr in Ha; cbn; lia) SOF) as SOF0;
      pose proof (rw_cells_transport psegsUS _ m mx _ _ V MUs WMs ltac:(cbn; lia)) as V0;
      assert (VAA : va_area mx (sp + -48) ([x12; x13; x14; x15; x16; x17] ++ stw))
    end end.
    { unfold va_area. rewrite u64s_app. apply (proj2 (bytes_at_app _ _ _ _ _)). split.
      - pose proof (rw_cells_bytes_at _ _ _ _ FRva) as B. cbn [cells_bytes cbytes u64s app] in B |- *. rewrite ?app_nil_r in B |- *.
        replace (sp + -64 + Z.of_nat 16) with (sp + -48) in B by lia. exact B.
      - cbn [u64s length app Nat.add]. rewrite ?length_app, ?length_le8. cbn. replace (sp + -48 + 48) with sp by lia. exact STWB. }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (AOK1 : args_okd lo 1 mx lo (sp + -64) ([x12; x13; x14; x15; x16; x17] ++ stw) args)
    end.
    { apply (args_okd_lower _ _ _ lo sp); [| lia].
      eapply args_okd_frame; [exact AOK|].
      eapply munch_weaken; [| exact MUs]. unfold sub_fp; cbn [outside]; intros; lia. }
    clear V SOF AOK.
    apply evt_done.
    eapply implM_post_evt_sp.
    { eapply (dsl_vnote_v_specD (sp + -64) vA lo A (sp + -48) 1 v st canary fmt args line ([x12; x13; x14; x15; x16; x17] ++ stw));
        [ unfold GLOBALS_TOP; exact LO0 | unfold VNV_DEPTH; lia | lia | unfold VSIZE; lia
        | replace (sp + -64) with (sp + (-4) * 16) by lia; rewrite Z_mod_plus_full; exact SP16 | exact VA8 | lia
        | unfold zlength in *; rewrite length_app; cbn [length Nat.add]; lia
        | exact V0 | exact WF | exact B1 | exact B2 | exact FS | exact VAA | exact AOK1 | exact REN | exact FPC | exact LR | exact BY | lia
        | assumption | exact SOF0 | split; [exact GOT| exact GUARD] | split; [exact GOTC| exact CONC] | assumption | exact FRM ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F2 & fc2 & mB & -> & FRM2 & MU2 & WM2 & MI2 & ST2 & V2 & SOF2 & SSP2 & SPC2).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_note + 0x3c))) by (cbn; lia).
     
    lazymatch type of FRlo with rw_cells _ ?mq _ _ =>
      pose proof (rw_cells_transport psegsUS _ mq mB _ _ FRlo MU2 WM2 ltac:(cbn; lia)) as FRlo3;
      pose proof (rw_cells_transport psegsUS _ mq mB _ _ FRva MU2 WM2 ltac:(cbn; lia)) as FRva3 end.
    zstep. zstep.
     
    assert (FRsh : rw_cells psegsUS mB (sp + -64) ([C8 (Z_to_bv 64 (sp + -48)); C8 x1] ++ [C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])).
    { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact FRlo3|]. cbn [cells_size csize Nat.add]. exact FRva3. }
    cbn [app] in FRsh.
    assert (FRsh2 : rw_cells psegsUS mB (sp + -64) ([] ++ CB (cells_size [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17])
                                                        (cells_bytes [C8 (Z_to_bv 64 (sp + -48)); C8 x1; C8 x12; C8 x13; C8 x14; C8 x15; C8 x16; C8 x17]) :: [])).
    { apply rw_cells_merge. cbn [app]. rewrite ?app_nil_r. exact FRsh. }
    cbn [app cells_size csize Nat.add] in FRsh2.
    release_frame FRsh2 ST2 sp. replace (sp + -64 + 64) with sp by lia.
    zstep.
    apply evt_done. unfold vnv_post. do 18 eexists.
    split; [reflexivity|]. split; [exact FRM2|].
    split. { eapply munch_trans; [| eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; intros; lia].
             eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WMs| exact WM2]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact V2|]. split; [exact SOF2|]. split; [exact SSP2| exact SPC2].
  Qed.

End VnoteD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vsnprintf3.

Theorem vsnprintf_cd_proof : vsnprintf_cd_stmt.
Proof.
  unfold vsnprintf_cd_stmt. intros until canary. cbv zeta.
  intros Ha0 Ha1 Ha2 Ha3 DST FS VAA AOK PP FPC ST LO GLO SSP MI FRM HD HDhi HVA VAHI SEPD.
  destruct (fmt_static_facts m A fmt FS MI) as (BY & HF & P1 & HA0 & HA).
  pose proof (rw_cells_bound _ _ _ _ DST) as DB.
  eapply F_vsnprintf3.vsnprintfd_proof; try eassumption; unfold VSN_N in *; try lia.
Qed.

 
 
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require SnprintfDynSU SnprintfDynSU_args.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section PVnoteD.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall s so, get_so (set_so so s) = so.
  Hypothesis SS : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis TW : towrite_stmt.
  Hypothesis VSND : vsnprintf_cd_stmt.

   
  Lemma P_dsl_note_specD : forall (sp vA lo A : Z) (v : vmc) (st : St) (canary : word) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (stw : list word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
    let l := firstn (Z.to_nat DSL_LINE_CLIP) (concat ps) in let n := zlength l in let em := vnote_emitted v n in
    AddrUS.img_hi <= lo -> lo + P_VNOTE_DEPTH <= sp -> sp + 8 * zlength stw <= vA -> vA + 648 <= 2^47 -> sp mod 16 = 0 -> vA mod 8 = 0 ->
    VAT psegsUS m vA v -> vmc_wf v -> mv_out_bytes v + 239 < 2^64 -> mv_out_written v + 239 < 2^64 ->
    fmt_static A fmt = true -> args_okd lo 1 m lo sp ([x12; x13; x14; x15; x16; x17] ++ stw) args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] -> 1 <= zlength (concat ps) < 2^31 ->
    Forall (fun c => 0 <= c < 256) (concat ps) ->
    bytes_at psegsUS m sp (u64s stw) ->
    stk psegsUS m lo sp -> stdout_file m (get_so st) -> ssp_cells m canary -> stdout_ptr_cells m -> mem_inv psegsUS m -> frm0 fc ->
    implM psegsUS (if em then stdout_fwritex get_so set_so l else mret tt) st
          (P_vnote_postf get_so true l sp gp tp x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 vA v n em lo canary m)
          (MS (mkR x1 (Z_to_bv 64 sp) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 A) x12 x13 x14 x15 x16 x17
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (Z_to_bv 64 P_DSL_NOTE) fc None m (seg_rom psegsUS)).
  Proof using GS SS TW VSND.
    intros until x31. cbv zeta. intros LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AOK PP FPC LR BYc STWB ST SOF SSP SPC MI FRM.
    exact (dsl_note_specD get_so set_so GS SS TW VSND sp vA lo A v st canary fmt args (concat ps) stw m F fc
             x1 gp tp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
             LO0 LO STW VB SP16 VA8 V WF B1 B2 FS AOK (renders_intro _ _ _ ps r PP eq_refl) FPC LR BYc STWB ST SOF SSP SPC MI FRM).
  Qed.
End PVnoteD.

 
Lemma args_dynN_okd : forall m F sp slots args, ac_lo F < sp ->
  note_siteGDSU.args_dynN_SU m F sp slots args -> args_okd (ac_lo F) 1 m (ac_lo F) sp slots args.
Proof.
  intros m F sp slots args LT H. apply SnprintfDynSU_args.args_dyn_okd; [Lia.lia | exact LT |].
  revert slots H. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  cbn [note_siteGDSU.args_dynN_SU SnprintfDynSU.args_dyn] in H |- *. destruct slots as [|w slots]; [exact H|].
  destruct H as [Ha Hr]. split; [|apply IH; exact Hr].
  destruct a as [s|i|u|d|i|u]; cbn [note_siteGDSU.arg_dynN_SU SnprintfDynSU.arg_dyn] in Ha |- *; try exact Ha.
  destruct Ha as [STR SEP]. split; [exact STR|].
  intros x Hx. pose proof (SEP x Hx) as FX. unfold note_siteGSU.noteW_GSU in FX. apply List.Forall_inv in FX.
  cbn [fst snd] in FX. split; Lia.lia.
Qed.

Definition wpresVD (splo sp : Z) (S : list (Z * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (splo <= fst iv /\ snd iv <= sp - SU_DS_FRAME) \/ (sp + SU_V_OFF <= fst iv /\ snd iv <= sp + SU_V_OFF + 648)
                          \/ (fst iv = AddrUS.d___stdout_FILE /\ snd iv = AddrUS.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrUS.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.
Lemma wpresVD_nil : forall splo sp S, wpresVD splo sp S [].  Proof. intros. constructor. Qed.
Lemma wpresVD_cons_stk : forall l h splo sp S W, splo <= l -> h <= sp - SU_DS_FRAME -> wpresVD splo sp S W -> wpresVD splo sp S ((l, h) :: W).
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma wpresVD_cons_V : forall l h splo sp S W, sp + SU_V_OFF <= l -> h <= sp + SU_V_OFF + 648 -> wpresVD splo sp S W -> wpresVD splo sp S ((l, h) :: W).
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpresVD_cons_file : forall splo sp S W, wpresVD splo sp S W -> wpresVD splo sp S ((AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232) :: W).
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpresVD_cons_buf : forall splo sp S W, wpresVD splo sp S W -> wpresVD splo sp S (((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) :: W).
Proof. intros. constructor; [right; right; right; left; cbn; Lia.lia| assumption]. Qed.

Lemma presSU_armVD {rc : runConstT} : forall F st LA LBL m m' W S,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
  wpresVD (ac_lo F) (ac_sp F) S W -> scr_ivs LA S ->
  presSU F (winVSU F) m m'.
Proof.
  intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
  pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by Lia.lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F - SU_DS_FRAME <= x /\ ~ (ac_sp F + SU_V_OFF <= x < ac_sp F + SU_V_OFF + 648))) ->
                ~ (AddrUS.d___stdout_FILE <= x < AddrUS.d___stdout_FILE + 232) -> ~ ((addr! (AddrUS.d_stdout__buf + 0x8)) <= x < (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
  { intros x H1 H2 H3 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|F1]]]]; try (unfold SU_V_OFF, SU_DS_FRAME in *; Lia.lia). pose proof (H4 _ F1). cbn in *. Lia.lia. }
  unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, wpresVD, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI,
    SU_V_OFF, SU_DS_FRAME in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv.
    destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
  - unfold ralloc_static in NU. apply OUT; [Lia.lia| Lia.lia| Lia.lia|].
    intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
Qed.

Section ANoteGDOU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

  Lemma vnote_relD : forall PAY CFG (d : DS) c (fold : bool) l,
    vm_rel hp PAY CFG d c ->
    vm_rel hp PAY CFG (vnote_d fold l d) (vnote_vmc_f fold l c (zlength l) (vnote_emitted c (zlength l))).
  Proof.
    intros PAY CFG d c fold l REL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    unfold vnote_d, vnote_vmc_f, vnote_emitted, P_vnote.DSL_OUT_MAX. rewrite E9, E23.
    pose proof REL as RR. unfold vm_rel in RR |- *.
    destruct (d_terse d) eqn:TE; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRep.zb Z.eqb andb negb].
    - destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
    - destruct (Z.leb_spec (d_out_written d + zlength l) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength l) with false by (symmetry; apply Z.ltb_ge; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
      + replace (262144 <? d_out_written d + zlength l) with true by (symmetry; apply Z.ltb_lt; Lia.lia).
        destruct fold; cbn [Z.eqb]; dvcbn_in RR; dvcbn; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
  Qed.

  Lemma vnote_wfD : forall (d : DS) fold l, vm_wf d -> 0 <= zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> vm_wf (vnote_d fold l d).
  Proof.
    intros d fold l WF LL OBR. pose proof (fnv_fold_range l _ (vw_digest _ WF)) as FG.
    unfold vnote_d. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbn; rewrite ?TE; try assumption; try Lia.lia; destruct fold; cbn -[fnv_fold Z.add zlength]; try assumption; Lia.lia.
  Qed.

  Lemma note_siteGDU : note_siteGDSU_body librep hp.
  Proof.
    unfold note_siteGDSU_body.
    intros until fc. intros AOK MI FRM FSZ SP16 SPD SPLO STWB FS AS REN FPC LLR BY STWL OBR FRM0.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB. unfold SU_VNOTE_DEPTH in SPLO.
    pose proof (args_dynN_okd m F sp _ _ ltac:(Lia.lia) AS) as AOKD. clear AS.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    pose proof SU_V_OFF_val as EVO.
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
                sp (ac_sp F + SU_V_OFF) (ac_lo F) A c st CAN fmt args ps (zlength (concat ps)) stw m FR fc);
        [ Lia.lia | unfold P_VNOTE_DEPTH; Lia.lia | Lia.lia | Lia.lia
        | exact SP16
        | try unfold SU_V_OFF; Lia.lia
        | exact V | exact WFC | rewrite E22; Lia.lia | rewrite E23; Lia.lia
        | exact FS | exact AOKD | exact PP | exact FPC | Lia.lia | exact BY | exact STWB
        | exact STlo | exact SO | exact SSP | exact SPC | exact MEMI | exact FRM0 ]. }
    cbv beta. intros [] st2 ms2 [PO HEQ].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM' & MU & WM & MI' & ST' & V' & SO' & SSP' & SPC').
    change (Z.to_nat DSL_LINE_CLIP) with 239%nat in V'.
    rewrite LEN239 in *.
    apply evt_done. exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [reflexivity|]. cbn [snd].
    assert (FRM2 : rw_cells psegsUS m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; Lia.lia]. }
    pose proof (vnote_d_same true (concat ps) d) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).

    assert (ESV : d_steps (vnote_d true (concat ps) d) = d_steps d).
    { unfold vnote_d. repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbn; reflexivity. }
    split; [| split; [exact FRM2| split; [| split; [exact MU| exact WM]]]].
    - eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d (vnote_d true (concat ps) d) st st2 m m'
                [(ac_lo F, sp); (ac_sp F + SU_V_OFF + 144, ac_sp F + SU_V_OFF + 168); (AddrUS.d___stdout_FILE, AddrUS.d___stdout_FILE + 232); ((addr! (AddrUS.d_stdout__buf + 0x8)), (addr! (AddrUS.d_stdout__buf + 0x8)) + 1024)] []
                c _ LA LBL);
        try first [exact V| exact REL| exact WF| exact CH| exact HP| exact CB| exact LR| exact AEF| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact SO'| exact HEQ| exact V'
                  | exact Q1| exact Q2| exact Q3| exact Q4| exact Q5| exact Q6| exact Q7| exact Q8
                  | exact GZ| exact ESV].
      + apply warm_cons_stk; [Lia.lia| unfold SU_V_OFF; Lia.lia|]. apply warm_cons_stk; [Lia.lia| Lia.lia|]. apply warm_cons_file. apply warm_cons_buf. apply warm_nil.
      + intros iv [].
      +

        pose proof (stk_release psegsUS m' (ac_lo F) sp frame ST' FRM2 ltac:(Lia.lia)) as STF.
        destruct (stk_split _ _ _ (sp + Z.of_nat (cells_size frame)) _ ST ltac:(Lia.lia)) as [_ STH].
        assert (STH' : stk psegsUS m' (sp + Z.of_nat (cells_size frame)) (ac_sp F)).
        { eapply stk_transport; [exact STH| exact MU| exact WM|]. intros x Hx. left. cbn. repeat split; Lia.lia. }
        eapply stk_merge; [exact STF| exact STH'| Lia.lia].
      +
        eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact Q3| exact HP| | exact MU| exact WM|].
        * intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
        * constructor; [left; cbn; Lia.lia|]. constructor; [left; cbn; Lia.lia|]. constructor; [right; left; cbn; Lia.lia|]. constructor; [right; right; cbn; Lia.lia| constructor].
      + apply vnote_relD. exact REL.
      + apply vnote_wfD; [exact WF| Lia.lia| exact OBR].
      + unfold vnote_vmc_f. vmcbn. reflexivity.
      + unfold vnote_vmc_f. vmcbn. reflexivity.
    -
      eapply (presSU_armVD F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
      apply wpresVD_cons_stk; [Lia.lia| unfold SU_DS_FRAME; Lia.lia|]. apply wpresVD_cons_V; [unfold SU_V_OFF; Lia.lia| unfold SU_V_OFF; Lia.lia|].
      apply wpresVD_cons_file. apply wpresVD_cons_buf. apply wpresVD_nil.
  Qed.
End ANoteGDOU.

Theorem note_siteGDSU_proof {rc : runConstT} : note_siteGDSU_stmt.
Proof. intros librep hp LRF LRV TW. exact (note_siteGDU librep hp LRF LRV TW). Qed.
