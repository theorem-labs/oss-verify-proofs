(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZSerS GzqS GzqLeaf GzBoundS LibBlkMap.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP GzqStmtPS GzRheapLawsP GzStateP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_kindsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ser_gz_raw_S.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Local Lemma gz_oom_atS : forall m, mem_inv psegsS m ->
  bytes_at psegsS m AddrPS.a_gzerror_1 (GzStateP.zbytes (GzqS.gz_oom_bytes ++ [0; 58; 32])).
Proof.
  intros m MI. apply Mem.ro_bytes_at; [exact MI| lia| cbn; lia|].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Local Lemma gz_empty_atS : forall m, mem_inv psegsS m ->
  bytes_at psegsS m AddrPS.a_gzerror_2 (GzStateP.zbytes [0; 100; 101; 102; 95; 104]).
Proof.
  intros m MI. apply Mem.ro_bytes_at; [exact MI| lia| cbn; lia|].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

 
Local Lemma gzrep_gzerror_cellsS : forall gz_defrep gz_infrep m L p g,
  GzStateP.gzrep psegsS gz_defrep gz_infrep m L p g -> 0 < p ->
  exists ma, GzStateP.msg_ok psegsS m L g ma
    /\ (0 <= ma < 2 ^ 64 -> GzqLeaf.gzerror_cells psegsS m p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma).
Proof.
  intros gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds psegsS gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _ & (Hpb & Hpc & Hmsg & _) & _).
  exists ma. split; [exact Hmsg|]. intros MR.
  unfold GzStateS.gz_ranges, GzStateS.gz_s32, GzStateS.gz_s64 in Hr. unfold GzqLeaf.gzerror_cells, GzStateS.gz_s32.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [exact MR|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 25 1 Hc) as X; cbn in X; exact X.
Qed.

 
Local Lemma zbytes_nonulS : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (GzStateP.zbytes s).
Proof.
  intros s F H. unfold GzStateP.zbytes in H. apply in_map_iff in H as (c & E & I).
  rewrite Forall_forall in F. specialize (F c I).
  apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 8) with 256 in E. rewrite (Z.mod_small c 256) in E by lia. cbn in E. lia.
Qed.

Local Lemma zbytes_unsignedS : forall s, Forall (fun c => 0 <= c < 256) s -> map bv_unsigned (GzStateP.zbytes s) = s.
Proof.
  induction s as [|c s IH]; intros F; [reflexivity|]. inversion F as [|? ? F1 F2]; subst.
  unfold GzStateP.zbytes in *. cbn [map]. rewrite (IH F2). f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

Local Lemma gz_oom_okS : Forall (fun c => 0 < c < 256) GzqS.gz_oom_bytes.
Proof. unfold GzqS.gz_oom_bytes. repeat (constructor; [lia|]). constructor. Qed.

Section SiteFactsS.
  Context {rc : runConstT}.

   
  Local Lemma gz_str_siteS : forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (p : Z) (g : GzStateS.gzst) (ma lo : Z),
    mem_inv psegsS m -> RHEAP st LB m -> (forall b k, L b = Some k -> In k LB) ->
    GzStateP.msg_ok psegsS m L g ma ->
    (forall b s, GzStateS.gz_msg g = GzStateS.GzMsg b s -> Forall (fun c => 0 < c < 256) s) ->
    GzqS.gz_valid g = true -> 0 < p -> ATOP <= lo ->
    0 <= ma < 2 ^ 64 /\
    exists (str slack : list byte),
      (let r := GzqLeaf.gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma in
       r <> 0 -> bytes_at psegsS m r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
                 /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
                 /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo)
      /\ ser_gz_raw_S.gz_msgS p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma str = GzqS.gz_msgstr g.
  Proof.
    intros st LB L m p g ma lo MI HP HL MSG BY VAL P0 CE.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof ATOP_al16 as A16.
    assert (GM : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true) by exact VAL.
    assert (ZM : ZIface.Z_MEM_ERROR = -4) by reflexivity.
    assert (P0' : (p =? 0) = false) by (apply Z.eqb_neq; lia).
    unfold GzStateP.msg_ok in MSG. cbv zeta.
    unfold GzqLeaf.gzerror_ret, ser_gz_raw_S.gz_msgS, GzqLeaf.gzerror_ret, GzqS.gz_msgstr.
    rewrite P0', GM, VAL, ZM. cbn [negb].
    destruct (GzStateS.gz_msg g) as [|b s] eqn:EM.
    -  
      subst ma. split; [lia|].
      destruct (GzStateS.gz_err g =? -4) eqn:EE.
      +  
        exists (GzStateP.zbytes GzqS.gz_oom_bytes), (GzStateP.zbytes [58; 32]). split.
        * intros _. split; [| split; [| split]].
          -- pose proof (gz_oom_atS m MI) as X. unfold GzStateP.zbytes in X |- *. rewrite map_app in X. exact X.
          -- apply zbytes_nonulS. exact gz_oom_okS.
          -- vm_compute. intros H; discriminate H.
          -- unfold GzStateP.zbytes. rewrite !length_map. cbn [length GzqS.gz_oom_bytes Z.of_nat]. lia.
        * change (AddrPS.a_gzerror_1 =? 0) with false. cbv iota.
          rewrite zbytes_unsignedS; [reflexivity|]. eapply Forall_impl; [| exact gz_oom_okS]. cbn. intros c Hc. lia.
      +  
        exists [], (GzStateP.zbytes [100; 101; 102; 95; 104]). split.
        * intros _. split; [| split; [| split]].
          -- exact (gz_empty_atS m MI).
          -- intros [].
          -- vm_compute. intros H; discriminate H.
          -- cbn [length GzStateP.zbytes map Z.of_nat Z.eqb]. lia.
        * change (AddrPS.a_gzerror_2 =? 0) with false. reflexivity.
    -  
      destruct MSG as (NE & (k & Lk & Ak & Sk) & RW).
      pose proof (HL b k Lk) as INK.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INK) as (R1 & R2 & R3 & R4 & R5).
      assert (EE : (GzStateS.gz_err g =? -4) = false) by (apply Z.eqb_neq; rewrite <- ZM; exact NE).
      rewrite EE. assert (M0 : (ma =? 0) = false) by (apply Z.eqb_neq; lia). rewrite M0.
      split; [lia|].
      pose proof (BY b s eq_refl) as BYs.
      destruct RW as [[WFc Bc] _]. cbn in Bc.
      rewrite app_nil_r in Bc. unfold GzStateP.zbytes in Bc. rewrite map_app in Bc. cbn [map] in Bc.
      assert (LZ : length (GzStateP.zbytes s) = length s) by (unfold GzStateP.zbytes; apply length_map).
      pose proof (GzRheapLawsP.gz_rheap_slack_P st LB m k ma (GzStateP.zbytes s) HP INK Bc ltac:(lia) ltac:(rewrite LZ; lia)) as SK.
      unfold GzLocaleP.STRSLACK_OK in SK. destruct SK as (slack0 & BSL & SL).
      set (nsl := (- (ma + Z.of_nat (length (GzStateP.zbytes s)) + 1)) mod 8) in *.
      assert (NB : 0 <= nsl < 8) by (subst nsl; apply Z.mod_pos_bound; lia).
      assert (FL : length (firstn (Z.to_nat nsl) slack0) = Z.to_nat nsl) by (apply firstn_length_le; lia).
      exists (GzStateP.zbytes s), (firstn (Z.to_nat nsl) slack0). split.
      + intros _. split; [| split; [| split]].
        * replace (GzStateP.zbytes s ++ Z_to_bv 8 0 :: slack0)
            with ((GzStateP.zbytes s ++ Z_to_bv 8 0 :: firstn (Z.to_nat nsl) slack0) ++ skipn (Z.to_nat nsl) slack0) in BSL
            by (rewrite <- app_assoc; cbn [app]; rewrite firstn_skipn; reflexivity).
          apply Mem.bytes_at_app in BSL as [X _]. exact X.
        * apply zbytes_nonulS. exact BYs.
        * rewrite FL, Z2Nat.id by lia. lia.
        * rewrite FL, Z2Nat.id by lia. subst nsl. rewrite LZ in *. clear - Ak Sk R4 A16 CE. Z.div_mod_to_equations. lia.
      + rewrite M0. rewrite zbytes_unsignedS; [reflexivity|]. eapply Forall_impl; [| exact BYs]. cbn. intros c Hc. lia.
  Qed.
End SiteFactsS.

 
Local Lemma gz_s64_idS : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x R. unfold SysState.s64, SysState.m64. change (2 ^ 63) with 9223372036854775808 in *. change (2 ^ 64) with 18446744073709551616.
  destruct (Z.ltb_spec (x mod 18446744073709551616) 9223372036854775808); Z.div_mod_to_equations; lia.
Qed.

Section CloseGzS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.

   
  Local Lemma minvc_close_gzS : forall F (d : DS) st m m' W (c : vmc),
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    munch W m m' -> wmono psegsS m m' -> wbelow W (ac_lo F) (ac_sp F + S_V_OFF) ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) ->
    MemInvSc librep hp F d st m' c.
  Proof using LR_FRAME_S.
    intros F d st m m' W c AOK MC MU WM WBV MI' ST'.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 648)) by (eapply wbelow_weaken; [exact WBV| lia| lia]).
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    exists LA, LBL.
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
             eapply wbelow_disjoint; [exact WBV| right; lia]. }
    split; [exact REL|]. split; [exact WF|].
    unfold S_V_OFF in *.
    split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM|
                                                                  eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { apply (LR_FRAME_S m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PDSL_STATICS in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]|].
    split; [eapply sbufs_cellsS_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    destruct AUX as [AUX GZ]. split.
    2: { 

         lazymatch goal with
         | |- _ /\ _ =>
           destruct GZ as [GZ (saK & CK & AOKK)]; split; [exact GZ|]; exists saK; split; [| exact AOKK];
           eapply rw_cells_transport; [exact CK| exact MU| exact WM| eapply wbelow_disjoint; [exact WB|]];
           replace (Z.of_nat (Cells.cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
           unfold S_SC_ASTR; cbn; lia
         | _ => exact GZ
         end. }
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End CloseGzS.

Section SerGzS.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis GZEOF : GzqStmtPS.gzeof_stmtPS.
  Hypothesis GZTELL : GzqStmtPS.gztell_stmtPS.
  Hypothesis GZERR : GzqStmtPS.gzerror_stmtPS.

   
  Local Lemma gzrep_msg_bytesS : forall m L p g, GzStateP.gzrep psegsS gz_defrep gz_infrep m L p g ->
    forall b s, GzStateS.gz_msg g = GzStateS.GzMsg b s -> Forall (fun c => 0 < c < 256) s.
  Proof using.
    intros m L p g HR b s E.
    pose proof (GzqRepCellsP.gzrep_bounds psegsS gz_defrep gz_infrep m L p g HR) as (_ & _ & Hr).
    unfold GzStateS.gz_ranges in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _).
    unfold GzStateS.gz_bytes_ok in BY. destruct BY as (_ & BM & _). rewrite E in BM. exact BM.
  Qed.

  Local Lemma gzrep_posboundS : forall m L p g, GzStateP.gzrep psegsS gz_defrep gz_infrep m L p g ->
    (0 <= GzStateS.gz_skip g /\ 0 <= GzStateS.gz_pos g + GzStateS.gz_have g)
    /\ GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g <= GzBoundS.GZ_OFF_MAX.
  Proof using.
    intros m L p g HR.
    pose proof (GzqRepCellsP.gzrep_bounds psegsS gz_defrep gz_infrep m L p g HR) as (_ & _ & Hr).
    unfold GzStateS.gz_ranges in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PB).
    unfold GzStateS.gz_posbound in PB. exact PB.
  Qed.

  Theorem ser_gz_siteS_gen : ser_gz_stmtS ZSerS.ser_gzS librep hp.
  Proof using LR_FRAME_S LR_KINDS GZEOF GZTELL GZERR.
    unfold ser_gz_stmtS, ser_stmtS.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in AAB, ALO.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
     
    assert (OG : exists g, o = ZO_gz g) by (destruct o; cbn in SF; try discriminate SF; eexists; reflexivity).
    destruct OG as [g ->].
    assert (SE : stream = ZSerS.ser_gzS (d_t d) n g) by (cbn in SF; injection SF as <-; reflexivity).
    subst stream.
     
    assert (HPS : h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite NTH; reflexivity).
    destruct (LR_KINDS m d (pws c) LA LBL LR) as (_ & KG & _).
    destruct (KG i g Hi HPS) as [GR _].
    set (p := nthN i (pws c) 0) in *.
    set (L := LibBlkMap.bmap (d_blocks d) LBL) in *.
    assert (HL : forall b k, L b = Some k -> In k (ac_lb F ++ LA ++ LBL))
      by (intros b k E; apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact E).
    pose proof GR as (pa & ma0 & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _ & _ & _ & _ & _ & HRG & _ & _ & HMODE & _).
    destruct HS as (k & Lk & Ak & Sk).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HL _ _ Lk)) as (R1 & R2 & R3 & R4 & R5).
    assert (P0 : 0 < p) by lia.
    assert (VAL : GzqS.gz_valid g = true) by (unfold GzqS.gz_valid; destruct HMODE as [-> | ->]; reflexivity).
    pose proof (GzqRepCellsP.gzrep_gztell_cells psegsS _ _ m L p g GR P0) as TC.
    destruct (gzrep_gzerror_cellsS _ _ m L p g GR P0) as (ma & MSG & ECf).
    destruct (gz_str_siteS s (ac_lb F ++ LA ++ LBL) L m p g ma (ac_lo F) MEMI HP HL MSG (gzrep_msg_bytesS m L p g GR) VAL P0 ltac:(lia))
      as (MR & str & slack & STRP & MSGEQ).
    pose proof (ECf MR) as EC.
    pose proof (gzrep_posboundS m L p g GR) as ((SK0 & PH0) & PB).
    unfold GzStateS.gz_ranges, GzStateS.gz_u32 in HRG. destruct HRG as (HV & _).
     
    assert (P0' : (p =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (E1 : GzqLeaf.gzeof_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) = GzqS.gzeof_m g)
      by (unfold GzqLeaf.gzeof_val, GzqS.gzeof_m; rewrite P0'; reflexivity).
    assert (E2 : GzqLeaf.gztell_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g) (GzStateS.gz_skip g) = GzqS.gztell_m g).
    { unfold GzqLeaf.gztell_val, GzqS.gztell_m. rewrite P0'.
      change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) with (GzqS.gz_valid g). rewrite VAL. cbn [negb].
      rewrite gz_s64_idS; [reflexivity|]. unfold GzBoundS.GZ_OFF_MAX in PB.
      destruct (GzStateS.gz_past g =? 0); lia. }
    assert (E3 : ser_gz_raw_S.gz_errS (GzStateS.gz_mode g) (GzStateS.gz_err g) = GzqS.gz_errnum g) by reflexivity.
    epose proof (ser_gz_raw_S.dsl_ser_gz_specS GZEOF GZTELL GZERR (ac_sp F) (ac_lo F) (ac_sp F + S_S_OFF) n p
                   (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g) (GzStateS.gz_skip g) (GzStateS.gz_err g) ma []
                   str slack m FR fc) as SPEC.
    unfold wz in *. unfold PS_cells0S in S0. unfold K_GZ.
    eapply evt_mono.
    { eapply SPEC;
        [ exact MEMI | exact ST | clear - ALO; lia | exact A16 | exact RAE
        | clear - A16; unfold S_S_OFF; Z.div_mod_to_equations; lia | clear - CE ALO AL; unfold S_S_OFF; lia
        | clear - AAB AB47; unfold S_S_OFF; lia | clear; unfold S_S_OFF; lia
        | exact S0 | exact TC | exact EC | lia | exact STRP ]. }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SC').
    rewrite E1, E2, E3, MSGEQ in SC'. cbn [app] in SC'.
    set (W := [(ac_sp F - 112, ac_sp F); (ac_sp F + S_S_OFF, ac_sp F + S_S_OFF + 20)]) in *.
    assert (WBV : wbelow W (ac_lo F) (ac_sp F + S_V_OFF)) by (subst W; unfold S_S_OFF, S_V_OFF; repeat constructor; cbn; lia).
    assert (MC' : MemInvSc librep hp F d s m' c).
    { eapply (minvc_close_gzS librep hp LR_FRAME_S F d s m m' W c); [exact AOK| exact MC| exact MU| exact WM| exact WBV| exact MI'| exact ST']. }
    unfold ser_postS. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exists c; exact MC'|].
    split; [unfold PS_cellsNS, wz; cbv zeta; exact SC'|].
    

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; unfold winVS, winTRS in *.
    - refine (conj _ (conj _ I)); unfold S_S_OFF in *; lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4' & R5').
      refine (conj _ (conj _ I)); unfold S_S_OFF; lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ I)); unfold S_S_OFF; lia.
  Qed.
End SerGzS.
