(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP SysCellsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocTree SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampMallocSiteSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrKeptRoP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorCaseSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation EA := (errno_addr (Z_to_bv 64 RMallocRep.RATP)) (only parsing).
Local Notation PB := DUSImg.PAEF_BLOCK (only parsing).

Ltac znat_in H := repeat match type of H with context [Z.of_nat ?k] =>
  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in H end.

Lemma ge_jal58 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR (wz GZE_68) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_64) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold GZE_64, GZE_68 in *. zstep. exact K. Qed.

Lemma ge_jal64 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR (wz GZE_74) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_70) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold GZE_70, GZE_74 in *. zstep. exact K. Qed.

Lemma ge_jal70 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsUS Q (MS (mkR (wz GZE_80) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrUS.f_tramp_malloc) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_7c) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold GZE_7c, GZE_80 in *. zstep. exact K. Qed.

Lemma ge_ret_5c : ret_pc (wz GZE_68) = wz GZE_68.
Proof. unfold GZE_68. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma ge_ret_68 : ret_pc (wz GZE_74) = wz GZE_74.
Proof. unfold GZE_74. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma ge_ret_74 : ret_pc (wz GZE_80) = wz GZE_80.
Proof. unfold GZE_80. apply ret_pc_even; [lia| reflexivity]. Qed.

Lemma ge_Forall_firstn {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (firstn n l).
Proof. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; [assumption| apply IH; assumption]. Qed.

Lemma ge_sched_ext_ok : forall cfg, Forall (fun b => 0 <= b < 256) cfg ->
  Forall (fun b => 0 <= b < 256) (DslState.sched_ext cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn [DslState.sched_ext]; try constructor.
  inversion H as [|? ? _ H1]; subst. inversion H1 as [|? ? _ H2]; subst.
  rewrite KitFacts.ltakeN_firstn. apply ge_Forall_firstn. exact H2.
Qed.

Lemma ge_zbytes_nonul : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (zbytes s).
Proof.
  intros s H Hin. unfold zbytes in Hin. apply in_map_iff in Hin. destruct Hin as (c & Ec & Hc).
  rewrite Forall_forall in H. specialize (H c Hc).
  apply (f_equal bv_unsigned) in Ec.
  rewrite (Stdio_pure.unsigned_lit8 c) in Ec by lia. rewrite (Stdio_pure.unsigned_lit8 0) in Ec by lia. lia.
Qed.

Lemma ge_outside_split : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[a b] W1 IH]; intros W2 x H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [O1 O2]. split; [split; [exact H1| exact O1]| exact O2].
Qed.

Lemma ge_munch_cat : forall W1 W2 (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x Hx. apply ge_outside_split in Hx. destruct Hx as [O1 O2].
  rewrite (H2 x O2). exact (H1 x O1).
Qed.

Lemma ge_rw_agree_munch : forall W (m m' : mem) A cs, rw_cells psegsUS m A cs -> munch W m m' -> Frame.wmono psegsUS m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> outside W a) -> rw_cells psegsUS m' A cs.
Proof.
  intros W m m' A cs H MU WM HO. apply (rw_cells_agree psegsUS m m' A cs H WM). intros a Ha.
  pose proof (rw_cells_bound psegsUS _ _ _ H) as [R0 R1].
  apply MU. rewrite wa_unsigned by lia. exact (HO a Ha).
Qed.

Lemma ge_bytes_agree_munch : forall W (m m' : mem) A bs, bytes_at psegsUS m A bs -> munch W m m' ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> outside W a) -> bytes_at psegsUS m' A bs.
Proof.
  intros W m m' A bs (B0 & B1 & B) MU HO. split; [exact B0|]. split; [exact B1|].
  intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd.
  rewrite (MU (Mem.wa (A + Z.of_nat i))); [reflexivity|].
  rewrite Mem.wa_unsigned by lia. apply HO. lia.
Qed.

Lemma ge_o02 : forall SPw p a, ~ (SPw + -48 <= a < SPw) -> ~ (p + 120 <= a < p + 124) ->
  outside [(SPw + -48, SPw); (p + 120, p + 124)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Lemma ge_o5 : forall SPw a, ~ (SPw - 48 - 16 <= a < SPw - 48) -> ~ (PB + 8 <= a < PB + 12) -> ~ (EA <= a < EA + 4) ->
  outside [(SPw - 48 - 16, SPw - 48); (PB + 8, PB + 12); (EA, EA + 4)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Lemma ge_o6 : forall p a, ~ (p + 128 <= a < p + 136) -> ~ (p + 120 <= a < p + 124) ->
  outside [(p + 128, p + 136); (p + 120, p + 124)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Lemma ge_o05 : forall SPw p a, ~ (SPw + -48 <= a < SPw) -> ~ (p + 120 <= a < p + 124) ->
  ~ (SPw - 48 - 16 <= a < SPw - 48) -> ~ (PB + 8 <= a < PB + 12) -> ~ (EA <= a < EA + 4) ->
  outside [(SPw + -48, SPw); (p + 120, p + 124); (SPw - 48 - 16, SPw - 48); (PB + 8, PB + 12); (EA, EA + 4)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Lemma ge_o06 : forall SPw p a, ~ (SPw + -48 <= a < SPw) -> ~ (p + 120 <= a < p + 124) ->
  ~ (SPw - 48 - 16 <= a < SPw - 48) -> ~ (PB + 8 <= a < PB + 12) -> ~ (EA <= a < EA + 4) ->
  ~ (p + 128 <= a < p + 136) ->
  outside [(SPw + -48, SPw); (p + 120, p + 124); (SPw - 48 - 16, SPw - 48); (PB + 8, PB + 12); (EA, EA + 4);
           (p + 128, p + 136); (p + 120, p + 124)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Lemma ge_o46 : forall SPw p a, ~ (SPw - 48 - 16 <= a < SPw - 48) -> ~ (PB + 8 <= a < PB + 12) -> ~ (EA <= a < EA + 4) ->
  ~ (p + 128 <= a < p + 136) -> ~ (p + 120 <= a < p + 124) ->
  outside [(SPw - 48 - 16, SPw - 48); (PB + 8, PB + 12); (EA, EA + 4); (p + 128, p + 136); (p + 120, p + 124)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Lemma ge_o16 : forall SPw p a, ~ (p + 120 <= a < p + 124) -> ~ (SPw - 48 - 16 <= a < SPw - 48) ->
  ~ (PB + 8 <= a < PB + 12) -> ~ (EA <= a < EA + 4) -> ~ (p + 128 <= a < p + 136) ->
  outside [(p + 120, p + 124); (SPw - 48 - 16, SPw - 48); (PB + 8, PB + 12); (EA, EA + 4); (p + 128, p + 136);
           (p + 120, p + 124)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Definition ge_g1 (d : DS) : ZHooksS.zgS :=
  ZHooksS.gs_with (ZHooksS.gs0 d) (DslBytes.m32 (DState.d_alloc_n d + 1)) (DslZlibS.zt_sys (DState.d_t d)) 12
    [ZHooksD.ZD (DState.d_alloc_n d)].

Lemma ge_d1_blocks : forall d : DS, DState.d_blocks (ZliftSKitP.zexit (ge_g1 d) d) = DState.d_blocks d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma ge_d1_sys : forall d : DS,
  DslZlibS.zt_sys (DState.d_t (ZliftSKitP.zexit (ge_g1 d) d)) = DslZlibS.zt_sys (DState.d_t d).
Proof. intros d. destruct d. destruct d_t. reflexivity. Qed.
Lemma ge_d1_errno : forall d : DS, DslZlibS.zt_errno (DState.d_t (ZliftSKitP.zexit (ge_g1 d) d)) = 12.
Proof. intros d. destruct d. destruct d_t. reflexivity. Qed.
Lemma ge_d1_alloc : forall d : DS, DState.d_alloc_n (ZliftSKitP.zexit (ge_g1 d) d) = DslBytes.m32 (DState.d_alloc_n d + 1).
Proof. intros d. destruct d. reflexivity. Qed.
Lemma ge_d1_sched : forall d : DS, DState.d_sched32 (ZliftSKitP.zexit (ge_g1 d) d) = DState.d_sched32 d
  /\ DState.d_cfg (ZliftSKitP.zexit (ge_g1 d) d) = DState.d_cfg d.
Proof. intros d. destruct d. split; reflexivity. Qed.

Lemma gzerr_run_Coom : forall garb g err s (d : DS),
  gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err (Some s) (ZHooksS.gs0 d)
  = Prog.MRet (gz_error_m g err (Some s) None, ge_g1 d).
Proof.
  intros garb g err s d Em Hne AB. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_freed. rewrite Em.
  unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd].
  destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|_]; [contradiction|].
  cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log].
  rewrite AB. reflexivity.
Qed.

Lemma gzerr_Coom_implM : forall (g : gzst) err s (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms,
  gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
  implM psegsUS (bindD (ZHooksD.replayD raw_malloc raw_free [ZHooksD.ZD (DState.d_alloc_n d)])
                  (fun _ => bindD (modifyD (ZliftSKitP.zexit (ge_g1 d))) (fun _ => retD (gz_error_m g err (Some s) None)))
                  d) st Q ms ->
  implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st Q ms.
Proof.
  intros g err s d st Q ms Em Hne AB H. unfold GzOpenS.gz_error_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g err (Some s)) d (gz_error_m g err (Some s) None) (ge_g1 d) st Q ms
                  (gzerr_run_Coom ZHooksD.G0 g err s d Em Hne AB))).
  exact H.
Qed.

Lemma ge_replay_nil_exit : forall {A} (a : A) (g1 : ZHooksS.zgS) (d : DS) st
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  evt psegsUS (Q (a, ZliftSKitP.zexit g1 d) st) ms ->
  implM psegsUS (bindD (ZHooksD.replayD raw_malloc raw_free []) (fun _ => bindD (modifyD (ZliftSKitP.zexit g1))
                                                                     (fun _ => retD a)) d) st Q ms.
Proof.
  intros A a g1 d st Q ms H. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_l. exact H.
Qed.

Lemma gzerr_m_Coom : forall g err s, gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
  gz_error_m g err (Some s) None = gz_set_err Z_MEM_ERROR g.
Proof.
  intros g err s Em Hne. unfold gz_error_m. destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|_]; [contradiction|].
  unfold gz_set_errmsg, gz_set_msg, gz_set_err. cbn [gz_msg gz_err]. rewrite Em. reflexivity.
Qed.

Lemma ge_setmsg_none : forall g v, gz_msg g = GzNoMsg -> gz_set_msg GzNoMsg (gz_set_err v g) = gz_set_err v g.
Proof. intros g v Em. unfold gz_set_msg, gz_set_err. cbn [gz_msg]. rewrite Em. reflexivity. Qed.

Lemma ge_cells_pa : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m (p + 32) [c8 pa].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : cs = firstn 6 cs ++ [c8 pa] ++ skipn 7 cs) by reflexivity.
  assert (S1 : cells_size (firstn 6 cs) = 32%nat) by reflexivity.
  rewrite E in Hc. apply rw_cells_app in Hc. destruct Hc as [_ Hc]. rewrite S1 in Hc. znat_in Hc.
  apply rw_cells_app in Hc. destruct Hc as [Hc _]. exact Hc.
Qed.

Section CaseC.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation L0 d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).

  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.

  Lemma gzerr_caseC_oom :
    forall (D : Z), 64 <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (s : list Z) (lo B : Z) (str_out : Z -> Z -> Prop) (slack : list byte),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      GzCallP.cstr_at psegsUS str_out m (bv_unsigned a2) s -> 0 < bv_unsigned a2 -> Z.of_nat (length s) <= 40 ->
      GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack ->
      GzStrKeptRoP.gz_str_kept_ro psegsUS AddrUS.d_fabsent SchedRepSU.sched_fpSU RMalloc_iface.rclient_addr (LB ++ LBL) sp tp
        (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) ->

      (forall x, bv_unsigned a2 <= x < bv_unsigned a2 + (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) ->
         ~ (p + 120 <= x < p + 124)) ->
      GzPathS.gz_path_ok g ->
      gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p g ->
      gz_in_heap (L0 d LBL) g LBL ->
      @GzOpenS.cpre rc psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtSU.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st
        (GzOpenS.gz_error_postC psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok LibBlkMap.bmap
           GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (L0 d LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err s lo B str_out slack Em Hne AB Ha0 Hal Ha1 Herr HCS HQ0 HS40 HMS HKR HMX HPO Hrep Hheap
           Hpre.

    apply (gzerr_Coom_implM g err s d st _ _ Em Hne AB).
    rewrite (gzerr_m_Coom g err s Em Hne).

    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hcl & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof Hrest as (Hpb & Hpc & Hmsgok & Hbuf & Hstok).
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. subst ma.
    clear Hbuf Hstok.
    assert (HPB : Forall (fun c => 0 < c < 256) (gz_path g)) by (clear - HRG; unfold gz_ranges, gz_bytes_ok in HRG; tauto).
    assert (PK : ge_pack ((gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                          /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
                          /\ length pad1 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat))
      by exact (conj Hbf (conj Hmd (conj L1 (conj L3 L4)))).
    clear Hbf Hmd L1 L3 L4.
    pose proof Hheap as (HNDB & HIN & HINJ).
    destruct HS as (k0 & HL1 & HA1 & HN1).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
    rewrite HL1 in HL2. injection HL2 as <-.
    destruct Hpb as (kp & HLp & HAp & HNp).
    destruct (HIN (gz_path_blk g) ltac:(cbn [gz_blks app]; right; left; reflexivity)) as (kp1 & HLp1 & HIp).
    rewrite HLp in HLp1. injection HLp1 as <-.
    pose proof (Hap (gz_path_blk g) kp ltac:(unfold gz_owned; cbn [gz_blks app tl]; left; reflexivity) HLp) as HPA.
    destruct (gz_cells_parts m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hcl)
      as (_ & CE & _ & CM & _).
    pose proof (ge_cells_pa m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hcl) as CP.
    ge_hide Hrep. ge_hide Hheap. ge_hide Hrest. ge_hide Hcl. ge_hide HIN. ge_hide HINJ. ge_hide HNDB. ge_hide Hap.
    ge_hide L2. ge_hide HRG. ge_hide HKR. ge_hide HCS. ge_hide HMS. ge_hide HMX.

    unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG
                       & HIDS)).
    subst tp.
    unfold GzOpenS.GZERROR_TICKS in HANT.
    clear HPRE HLOC HRA HSP16 HTP.
    assert (HK0 : In k0 (LB ++ LBL)) by (apply in_or_app; right; exact HI2).
    assert (HKp : In kp (LB ++ LBL)) by (apply in_or_app; right; exact HIp).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k0 HR HK0) as (B0 & B1 & B2).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m kp HR HKp) as (Bp0 & Bp1 & Bp2).
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k0 HR HK0) as BP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (P0 : 0 < p) by (clear - BP HA1; lia).
    assert (PB : p + 248 <= ATOP) by (clear - B2 HA1 HN1; lia).
    assert (PB64 : p + 248 <= 2^64) by (clear - PB AH; lia).
    assert (HBLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR Hk)))).
    assert (HPX : forall x, p <= x < p + 248 ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x).
    { intros x Hx. apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m x HR). exists k0.
      split; [exact HK0| clear - Hx HA1 HN1; lia]. }
    pose proof (bv_unsigned_in_range 64 a2) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64) with (2^64) in Rq.
    set (q := bv_unsigned a2) in *.
    set (SPw := bv_unsigned sp) in *.
    assert (LO64 : lo <= SPw - 64) by (clear - HLOD HD; lia).
    assert (SPHI : SPw <= 2^47) by (clear - HSPB HB47; lia).
    assert (USP : bv_unsigned (wz (SPw + -48)) = SPw - 48)
      by (rewrite unsigned_lit by (clear - SPHI LO64 HATL AL; lia); clear; lia).
    assert (Esp : wz SPw = sp) by (unfold SPw; apply Z_to_bv_bv_unsigned).
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz err = a1) by (rewrite <- Ha1; apply ge_wz_signed).
    assert (Ea2 : wz q = a2) by (unfold q; apply Z_to_bv_bv_unsigned).
    assert (ER : -2^31 <= err < 2^31) by (unfold gz_s32 in Herr; lia).
    assert (Hne' : err <> -4) by exact Hne.
    assert (HPL : Z.of_nat (length (gz_path g)) <= 65535)
      by (clear - HPO; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HPO; lia).
    rewrite <- Ea0, <- Ea1, <- Ea2.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    match goal with |- evt _ ?P _ => set (PP := P) end.
    rewrite <- Esp at 1.

    apply (ge_pro_nomsg PP p err q SPw lo m F fc ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 PB64 (proj2 Hal) HMI HSTK ltac:(clear - LO64; lia)
             ltac:(left; clear - PB HATL LO64; lia) CM).
    intros m1 j MU1 WM1 MI1 ST1 FR1.

    assert (CE1 : rw_cells psegsUS m1 (p + 120) [c4 (gz_err g)]).
    { eapply rw_cells_transport; [exact CE| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize c4 Nat.add]. znat.
      split; [clear - PB HATL LO64; lia| exact I]. }
    assert (CP1 : rw_cells psegsUS m1 (p + 32) [c8 pa]).
    { eapply rw_cells_transport; [exact CP| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize c8 Nat.add]. znat.
      split; [clear - PB HATL LO64; lia| exact I]. }
    apply (ge_set_go PP p err q pa (wz (gz_err g)) m1); [exact P0| exact PB64| exact ER| exact Hne'|
       clear - HQ0 Rq; lia| clear - Bp0 Bp1 Bp2 HAp AH; lia| exact MI1| exact CE1| exact CP1|].
    intros m2 MU2 WM2 MI2 CE2.
    pose proof (ge_munch_cat _ _ _ _ _ MU1 MU2) as MU02. cbn [app] in MU02.
    pose proof (wmono_trans psegsUS _ _ _ WM1 WM2) as WM02.
    assert (RH2 : RMalloc_iface.RHEAP st (LB ++ LBL) m2).
    { apply (GzCallConcU.gzc_rheap_hstoreU st (LB ++ LBL) m m2 HR WM02). intros x Hx Hn. apply MU02.
      apply ge_o02; [clear - Hx HATL LO64; lia|]. intros Hw. apply Hn. exists k0.
      split; [exact HK0| clear - Hw HA1 HN1; lia]. }
    assert (AUX2 : RMallocTree.rauxv_ok m2 B).
    { apply (GzCallConcU.gzc_rauxv_hstoreU st (LB ++ LBL) m m2 B HAUX HR WM02).
      intros x [(Hx & Hn)|Hx]; apply MU02; apply ge_o02.
      - clear - Hx HATL LO64; lia.
      - intros Hw. apply Hn. exists k0. split; [exact HK0| clear - Hw HA1 HN1; lia].
      - clear - Hx HSPB; lia.
      - clear - Hx HSPB PB HATL LO64; lia. }

    assert (Hpc2 : rw_cells psegsUS m2 pa [CB (length (gz_path g) + 1) (zbytes (gz_path g ++ [0]))]).
    { apply (ge_rw_agree_munch _ m m2 pa _ Hpc MU02 WM02). intros a Ha. cbn [cells_size csize] in Ha.
      apply ge_o02; [clear - Ha Bp0 Bp1 Bp2 HAp HNp HATL LO64; lia|].
      clear - Ha HAp HNp HPA. intros Hw. lia. }
    pose proof (rw_cells_bytes_at psegsUS m2 pa _ Hpc2) as BP2. cbn [cells_bytes cbytes] in BP2. rewrite app_nil_r in BP2.
    assert (BP2' : bytes_at psegsUS m2 pa (zbytes (gz_path g) ++ [Z_to_bv 8 0])).
    { unfold zbytes in BP2 |- *. rewrite map_app in BP2. exact BP2. }
    assert (STRP : GzLocaleP.STRSLACK_OK psegsUS m2 pa (zbytes (gz_path g))).
    { first [ exact (@GzRheapLawsU.gz_rheap_slack_U rc st (LB ++ LBL) m2 kp pa (zbytes (gz_path g)) RH2 HKp BP2'
                       ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia))
            | exact (GzRheapLawsU.gz_rheap_slack_U st (LB ++ LBL) m2 kp pa (zbytes (gz_path g)) RH2 HKp BP2'
                       ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia)) ]. }
    destruct STRP as (slp & BSP & SLP).
    apply ge_jal58.
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 (zbytes (gz_path g)) slp
                _ _ _ MI2).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact BSP.
      - exact (ge_zbytes_nonul _ HPB).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact SLP. }
    intros ms1 (u0 & u1 & u2 & ub1 & ub2 & ub3 & ub4 & ub5 & ub6 & ub7 & u3 & u4 & u5 & u6 & m3 & E3 & MU3 & WM3 & MI3 & _).
    subst ms1. rewrite ge_ret_5c.

    apply ge_s1. apply ge_jal64.
    assert (BSM : bytes_at psegsUS m q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { destruct HCS as (BS0 & _ & _). destruct HMS as (BS1 & _).
      replace (zbytes s ++ Z_to_bv 8 0 :: slack) with ((zbytes s ++ [Z_to_bv 8 0]) ++ slack)
        by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app. split.
      - replace (zbytes s ++ [Z_to_bv 8 0]) with (zbytes (s ++ [0])) by (unfold zbytes; rewrite map_app; reflexivity).
        exact BS0.
      - rewrite length_app. unfold zbytes. rewrite length_map. cbn [length].
        replace (q + Z.of_nat (length s + 1)) with (q + Z.of_nat (length s) + 1) by (clear; lia). exact BS1. }
    assert (PR02 : USpPres.rpres (LB ++ LBL) SPw
                     (fun x => (p + 120 <= x < p + 124)
                               \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x) m m2).
    { apply (GzCallConcU.gzc_rpres_xU (LB ++ LBL) lo SPw _ m m2 HATL HBLW WM02).
      intros x Hlo HX. apply MU02. apply ge_o02.
      - intros Hw. apply Hlo. clear - Hw LO64; lia.
      - intros Hw. apply HX. cbv beta. left. exact Hw. }
    assert (BSM2 : bytes_at psegsUS m2 q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { refine (GzStrKeptRoP.gz_str_kept_ro_bytes psegsUS AddrUS.d_fabsent USpPres.rpres SchedRepSU.sched_fpSU
                RMalloc_iface.rclient_addr GzCallConcU.gzc_rpres_clientU (LB ++ LBL) sp (wz RMallocRep.RATP) q
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) (fun x => p + 120 <= x < p + 124) m m2 _ HKR _ HMX PR02
                HMI MI2 BSM).
      unfold zbytes. rewrite length_app, length_map. cbn [length]. clear; lia. }
    assert (BSM3 : bytes_at psegsUS m3 q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { apply (ge_bytes_agree_munch _ m2 m3 q _ BSM2 MU3). intros a _. exact I. }
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m3 (zbytes s) slack _ _ _ MI3).
      - rewrite unsigned_lit by (clear - Rq; lia). exact BSM3.
      - destruct HCS as (_ & HSB & _). exact (ge_zbytes_nonul _ HSB).
      - rewrite unsigned_lit by (clear - Rq; lia). unfold zbytes. rewrite length_map. exact (proj2 HMS). }
    intros ms2 (v0 & v1 & v2 & vb1 & vb2 & vb3 & vb4 & vb5 & vb6 & vb7 & v3 & v4 & v5 & v6 & m4 & E4 & MU4 & WM4 & MI4 & _).
    subst ms2. rewrite ge_ret_68.

    apply (ge_s2 PP (Z.of_nat (length (zbytes (gz_path g)))) (Z.of_nat (length (zbytes s))));
      [clear; lia| clear; lia| unfold zbytes; rewrite !length_map; clear - HPL HS40; lia|].
    apply ge_jal70.
    apply evt_done. unfold PP. cbv beta.
    pose proof (ge_munch_cat _ _ _ _ _ MU3 MU4) as MU24. cbn [app] in MU24.
    pose proof (wmono_trans psegsUS _ _ _ WM3 WM4) as WM24.
    pose proof (ge_munch_cat _ _ _ _ _ MU02 MU24) as MU04. cbn [app] in MU04.
    pose proof (wmono_trans psegsUS _ _ _ WM02 WM24) as WM04.
    assert (ST2 : stk psegsUS m2 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|]. cbn [disjoint_from].
      split; [clear - PB HATL LO64; lia| exact I]. }
    assert (ST4 : stk psegsUS m4 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24|]. cbn [disjoint_from]. exact I. }
    assert (RH4 : RMalloc_iface.RHEAP st (LB ++ LBL) m4)
      by exact (RMalloc_ifaceP.RHEAP_frame_proof st (LB ++ LBL) m2 m4 [] RH2 MU24 WM24 (Forall_nil _)).
    assert (AUX4 : RMallocTree.rauxv_ok m4 B)
      by exact (RMallocTree.rauxv_ok_frame m2 m4 B [] AUX2 MU24 WM24 (Forall_nil _)).
    assert (ER4 : rw_cells psegsUS m4 EA [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]).
    { apply (ge_rw_agree_munch _ m m4 _ _ HERR MU04 WM04). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o02; [clear - Ha HSEP1 HD; lia|].
      intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. left. clear - Ha; lia. }
    assert (SCH4 : SchedRepSU.sched_repSU m4 d).
    { apply (GzCallConcU.gzc_sched_frameU m m4 d HSCH WM04). intros x Hx. apply MU04.
      pose proof (GzCallConcU.gzc_sched_belowU _ Hx) as SB.
      apply ge_o02; [clear - SB HATL LO64; lia|].
      intros Hw. apply (HPX (bv_unsigned x) ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hx. }
    pose proof SCH4 as (SC1 & SC2 & SC3 & (rest & LR & SC4)).
    assert (TS : TrampMallocSiteSU.tm_schedU m4 (DState.d_sched32 d) (DState.d_alloc_n d)
                   (DslState.sched_ext (DState.d_cfg d))).
    { unfold TrampMallocSiteSU.tm_schedU. split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|].
      split; [exists rest; exact SC4|]. split; [exact HS32|]. split; [clear - HAN0 HANT; lia|].
      exact (ge_sched_ext_ok _ HCFG). }
    pose proof TrampMallocSiteSU.tramp_malloc_deny_siteU as TMD. unfold TrampMallocSiteSU.tramp_malloc_deny_site_stmtU in TMD.
    refine (TMD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m4
              (DState.d_sched32 d) (DState.d_alloc_n d) (DslState.sched_ext (DState.d_cfg d)) lo
              (wz (DslZlibS.zt_errno (DState.d_t d))) _ _ _ [] _ d st _ TS AB _ _ _ eq_refl ER4 MI4 _).
    { rewrite USP. replace (SPw - 48) with (SPw + -48) by (clear; lia). exact ST4. }
    { rewrite USP. clear - LO64; lia. }
    { clear - AL HATL; lia. }
    intros m5 y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU5 WM5 MI5 ST5 TK5 ER5.
    unfold TrampMallocSiteSU.tm_windowU in MU5. rewrite USP in MU5, ST5.

    apply ge_replay_nil_exit. rewrite ge_ret_74.
    match goal with |- evt _ ?P _ => set (QQ := P) end.
    assert (RH5 : RMalloc_iface.RHEAP st (LB ++ LBL) m5).
    { apply (RMalloc_ifaceP.RHEAP_frame_proof st (LB ++ LBL) m4 m5 _ RH4 MU5 WM5).
      constructor; [left; cbn [fst snd]; clear - HATL LO64; lia|].
      constructor.
      - right; left. cbn [fst snd]. unfold DUSImg.PAEF_BLOCK.
        unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear; lia.
      - constructor; [| constructor].
        right; left. cbn [fst snd].
        unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP.
        unfold RMallocRep.RATP. rewrite unsigned_lit by lia. clear; lia. }
    assert (AUX5 : RMallocTree.rauxv_ok m5 B).
    { apply (RMallocTree.rauxv_ok_frame m4 m5 B _ AUX4 MU5 WM5).
      constructor; [cbn [fst snd]; split; [clear - HSPB; lia| right; unfold DUSImg.RAUXV_CELL; clear - AL HATL LO64; lia]|].
      constructor; [cbn [fst snd]; unfold DUSImg.PAEF_BLOCK, DUSImg.RAUXV_CELL; split; clear - AL HATL LO64 HSPB; lia|].
      constructor; [| constructor].
      cbn [fst snd]. unfold RMallocRep.RATP, DUSImg.RAUXV_CELL. rewrite unsigned_lit by lia.
      split; clear - AL HATL LO64 HSPB; lia. }
    pose proof (ge_munch_cat _ _ _ _ _ MU24 MU5) as MU25. cbn [app] in MU25.
    pose proof (wmono_trans psegsUS _ _ _ WM24 WM5) as WM25.
    pose proof (ge_munch_cat _ _ _ _ _ MU04 MU5) as MU05. cbn [app] in MU05.
    pose proof (wmono_trans psegsUS _ _ _ WM04 WM5) as WM05.
    assert (CE5 : rw_cells psegsUS m5 (p + 120) [C4 (wz err)]).
    { apply (ge_rw_agree_munch _ m2 m5 _ _ CE2 MU25 WM25). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      pose proof (HPX a ltac:(clear - Ha; lia)) as NX.
      apply ge_o5.
      - clear - Ha PB HATL LO64; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys. right. left. exact Hw. }
    assert (CM5 : rw_cells psegsUS m5 (p + 128) [C8 (wz 0)]).
    { apply (ge_rw_agree_munch _ m m5 _ _ CM MU05 WM05). intros a Ha. cbn [cells_size csize c8 Nat.add] in Ha.
      pose proof (HPX a ltac:(clear - Ha; lia)) as NX.
      apply ge_o05.
      - clear - Ha PB HATL LO64; lia.
      - clear - Ha; lia.
      - clear - Ha PB HATL LO64; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys. right. left. exact Hw. }
    apply (ge_m_oom QQ p (wz err) (wz 0) m5); [exact P0| exact PB64| exact MI5| exact CM5| exact CE5|].
    intros m6 MU6 WM6 MI6 CM6 CE6.

    pose proof (ge_munch_cat _ _ _ _ _ MU5 MU6) as MU46. cbn [app] in MU46.
    pose proof (wmono_trans psegsUS _ _ _ WM5 WM6) as WM46.
    pose proof (ge_munch_cat _ _ _ _ _ MU2 (ge_munch_cat _ _ _ _ _ MU24 MU46)) as MU16. cbn [app] in MU16.
    pose proof (wmono_trans psegsUS _ _ _ WM2 (wmono_trans psegsUS _ _ _ WM24 WM46)) as WM16.
    pose proof (ge_munch_cat _ _ _ _ _ MU05 MU6) as MU06. cbn [app] in MU06.
    pose proof (wmono_trans psegsUS _ _ _ WM05 WM6) as WM06.
    assert (FR6 : rw_cells psegsUS m6 (SPw + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (ge_rw_agree_munch _ m1 m6 _ _ FR1 MU16 WM16). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      znat_in Ha.
      apply ge_o16.
      - clear - Ha PB HATL LO64; lia.
      - clear - Ha; lia.
      - unfold DUSImg.PAEF_BLOCK. clear - Ha AL HATL LO64; lia.
      - clear - Ha HSEP1 HD; lia.
      - clear - Ha PB HATL LO64; lia. }
    assert (ST6 : stk psegsUS m6 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [| exact MU6| exact WM6|].
      - replace (SPw + -48) with (SPw - 48) by (clear; lia). exact ST5.
      - cbn [disjoint_from]. split; [clear - PB HATL LO64; lia|]. split; [clear - PB HATL LO64; lia| exact I]. }
    apply (ge_epi QQ SPw lo j ra s0 s1 s2 s3 m6); [exact MI6| exact ST6| clear - LO64; lia| exact FR6|].
    intros ST7.

    assert (RH6 : RMalloc_iface.RHEAP st (LB ++ LBL) m6).
    { apply (GzCallConcU.gzc_rheap_hstoreU st (LB ++ LBL) m5 m6 RH5 WM6). intros x Hx Hn. apply MU6.
      apply ge_o6; intros Hw; apply Hn; exists k0; (split; [exact HK0| clear - Hw HA1 HN1; lia]). }
    assert (AUX6 : RMallocTree.rauxv_ok m6 B).
    { apply (GzCallConcU.gzc_rauxv_hstoreU st (LB ++ LBL) m5 m6 B AUX5 RH5 WM6).
      intros x [(Hx & Hn)|Hx]; apply MU6; apply ge_o6.
      - intros Hw. apply Hn. exists k0. split; [exact HK0| clear - Hw HA1 HN1; lia].
      - intros Hw. apply Hn. exists k0. split; [exact HK0| clear - Hw HA1 HN1; lia].
      - clear - Hx HSPB PB HATL LO64; lia.
      - clear - Hx HSPB PB HATL LO64; lia. }
    assert (ER6 : rw_cells psegsUS m6 EA [C4 (wz 12)]).
    { apply (ge_rw_agree_munch _ m5 m6 _ _ ER5 MU6 WM6). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o6; intros Hw; apply (HPX a ltac:(clear - Hw; lia)); unfold GzCallP.gz_xsys; right; left; clear - Ha; lia. }
    assert (TK6 : rw_cells psegsUS m6 (DUSImg.PAEF_BLOCK + 4)
                    [C4 (wz (DState.d_sched32 d)); C4 (wz (DslBytes.m32 (DState.d_alloc_n d + 1)))]).
    { apply (ge_rw_agree_munch _ m5 m6 _ _ TK5 MU6 WM6). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o6; intros Hw; apply (HPX a ltac:(clear - Hw; lia));
        unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU; right; right; left; clear - Ha; lia. }
    assert (HSO : forall a, SchedRepSU.sched_fpSU a -> ~ (DUSImg.PAEF_BLOCK + 8 <= a < DUSImg.PAEF_BLOCK + 12) ->
                    outside [(SPw - 48 - 16, SPw - 48); (DUSImg.PAEF_BLOCK + 8, DUSImg.PAEF_BLOCK + 12); (EA, EA + 4);
                             (p + 128, p + 136);
                             (p + 120, p + 124)] a).
    { intros a Hs Ht. pose proof (GzCallConcU.gzc_sched_apart_tsysU a Hs) as NT. unfold GzCallP.gz_tsys in NT.
      pose proof (GzCallConcU.gzc_sched_belowU _ Hs) as SB.
      apply ge_o46.
      - clear - SB HATL LO64; lia.
      - exact Ht.
      - intros Hw. apply NT. right. exact Hw.
      - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hs.
      - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hs. }
    assert (SC1' : rw_cells psegsUS m6 DUSImg.PAEF_BLOCK [C1 (Z_to_bv 8 1)]).
    { apply (ge_rw_agree_munch _ m4 m6 _ _ SC1 MU46 WM46). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply HSO; [unfold SchedRepSU.sched_fpSU; left; clear - Ha; lia| clear - Ha; lia]. }
    pose proof (ge_rw_agree_munch _ m4 m6 _ _ SC3 MU46 WM46
                  ltac:(intros a Ha; cbn [cells_size csize Nat.add] in Ha;
                        apply HSO; [unfold SchedRepSU.sched_fpSU; left; clear - Ha; lia| clear - Ha; lia])) as SC3'.
    pose proof (ge_rw_agree_munch _ m4 m6 _ _ SC4 MU46 WM46
                  ltac:(intros a Ha; cbn [cells_size csize] in Ha; znat_in Ha;
                        apply HSO; [unfold SchedRepSU.sched_fpSU; right; clear - Ha; lia|
                                    clear - Ha; unfold DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in *; lia])) as SC4'.
    assert (HM4 : gz_s32 Z_MEM_ERROR) by (unfold gz_s32; try unfold ZIface.Z_MEM_ERROR; lia).
    apply evt_done. unfold QQ, GzOpenS.gz_error_postC. cbv beta.
    split.
    2: { cbn [snd]. unfold GzOpenS.gz_error_lookup_keep. rewrite ge_d1_blocks. intros x e Hx _. exact Hx. }
    unfold GzOpenS.gz_error_post. cbv beta iota.
    exists y0, y1, y2, (wz (-4)), y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m6, LBL.
    split; [rewrite Esp; reflexivity|].
    rewrite !ge_d1_blocks.
    split.
    {
      unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| split]].
      - split; [exact MI6|]. split; [exact ST7|]. split; [exact AUX6|]. split; [exact RH6|].
        split; [exact HL0|].
        split.
        { apply (GzCallConcU.gzc_rpres_xU (LB ++ LBL) lo SPw _ m m6 HATL HBLW WM06).
          intros x Hlo HX. apply MU06. apply ge_o06; intros Hw.
          - apply Hlo. clear - Hw LO64; lia.
          - apply HX. cbv beta. left. unfold GzOpenS.gz_error_x. left. exact Hw.
          - apply Hlo. clear - Hw LO64; lia.
          - apply HX. cbv beta. right. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw; lia.
          - apply HX. cbv beta. right. unfold GzCallP.gz_xsys. right. left. exact Hw.
          - apply HX. cbv beta. left. unfold GzOpenS.gz_error_x. right. left. exact Hw. }
        split.
        { rewrite ge_d1_sys.
          eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MU06 WM06)| | exact HSYS].
          intros a Ha. apply ge_o06; intros Hw.
          - clear - Ha Hw HSEP2 HD; lia.
          - apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. left. exact Ha.
          - clear - Ha Hw HSEP2 HD; lia.
          - apply (GzCallConcU.gzc_sched_apart_tsysU a);
              [unfold SchedRepSU.sched_fpSU; left; clear - Hw; lia| unfold GzCallP.gz_tsys; left; exact Ha].
          - clear - Ha Hw HSEP3; lia.
          - apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. left. exact Ha. }
        split; [rewrite ge_d1_errno; exact ER6|].
        split.
        { unfold SchedRepSU.sched_repSU, VmRep.aef_cells. destruct (ge_d1_sched d) as [ES EC]. rewrite ES, EC, ge_d1_alloc.
          split; [exact SC1'|]. split; [exact TK6|]. split; [exact SC3'|]. exists rest. split; [exact LR| exact SC4']. }
        intros k Hk. left. exact Hk.
      - exact HND.
      - rewrite ge_d1_alloc. destruct HIDS as (HF & HN). unfold GzCallP.gz_ids_ok. split; [|exact HN].
        rewrite DslBytes.m32_mod. try unfold DslBytes.two32. rewrite Z.mod_small by (clear - HAN0 HANT; lia).
        eapply Forall_impl; [|exact HF]. intros x Hx. cbv beta in *. clear - Hx. lia. }
    split; [intros x e Hx; left; exact Hx|].
    split; [intros x e k _ _ Hk; exact (LibBlkMap.bmap_In _ _ _ _ Hk)|].
    split.
    {
      assert (Hsb : GzStateRebuildP.gz_same_blocks g (gz_set_err Z_MEM_ERROR g)).
      { unfold GzStateRebuildP.gz_same_blocks. cbn [gz_self gz_path_blk gz_path gz_in gz_out gz_strm gz_msg gz_set_err].
        repeat split; left; reflexivity. }
      assert (HRG' : gz_ranges (gz_set_err Z_MEM_ERROR g)).
      { clear - HRG HM4. revert HRG HM4. unfold ge_pack, gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
      assert (Hrest' : gzrest psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p (gz_set_err Z_MEM_ERROR g)
                         pa 0 ia oa).
      { apply gzrest_set_err; [exact Hrest|]. intros b0 s0' E. rewrite Em in E. discriminate. }
      apply (GzStateRebuildP.gzrep_rebuild psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m6 (L0 d LBL) p g
               (gz_set_err Z_MEM_ERROR g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame Hrep Hsb Hrest' HRG'
               (proj1 PK) (proj1 (proj2 PK)) (proj1 (proj2 (proj2 PK))) L2 (proj1 (proj2 (proj2 (proj2 PK))))
               (proj2 (proj2 (proj2 (proj2 PK)))) WM06).
      - intros a Ha Hw.
        assert (HIB : GzCallP.gz_in_blks (LB ++ LBL) a).
        { destruct Ha as [Ha|(b & k & Hb & Hk & Hr)]; [exists k0; split; [exact HK0| clear - Ha HA1 HN1; lia]|].
          assert (Hbg : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hb).
          destruct (HIN b Hbg) as (k' & Hk' & Hk'L). rewrite Hk in Hk'. injection Hk' as <-.
          exists k. split; [apply in_or_app; right; exact Hk'L| exact Hr]. }
        pose proof (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR HIB) as NXa.
        destruct HIB as (kc & Hkc & Hrc).
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m kc HR Hkc) as (C0 & C1 & C2).
        assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - C0 C1 C2 Hrc AH; lia).
        apply MU06. rewrite EW. apply ge_o06; intros Hw'.
        + clear - Hw' C1 C2 Hrc HATL LO64; lia.
        + apply Hw. unfold gz_state_w. clear - Hw'; lia.
        + clear - Hw' C1 C2 Hrc HATL LO64; lia.
        + apply NXa. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw'; lia.
        + apply NXa. unfold GzCallP.gz_xsys. right. left. exact Hw'.
        + apply Hw. unfold gz_state_w. clear - Hw'; lia.
      - rewrite <- (ge_setmsg_none g Z_MEM_ERROR Em).
        apply (gz_cells_errmsg_patch m m6 p g Z_MEM_ERROR pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2
                 Hcl WM06).
        + intros a Ha. assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha P0 PB AH; lia).
          pose proof (HPX a ltac:(clear - Ha; lia)) as NXa.
          apply MU06. rewrite EW. apply ge_o06; intros Hw'.
          * clear - Ha Hw' PB HATL LO64; lia.
          * clear - Ha Hw'; lia.
          * clear - Ha Hw' PB HATL LO64; lia.
          * apply NXa. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw'; lia.
          * apply NXa. unfold GzCallP.gz_xsys. right. left. exact Hw'.
          * clear - Ha Hw'; lia.
        + exact CE6.
        + exact CM6. }
    exact Hheap.
  Qed.
End CaseC.
