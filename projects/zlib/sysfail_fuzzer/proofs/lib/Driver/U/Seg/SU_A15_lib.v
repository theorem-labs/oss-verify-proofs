(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A15_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma implMD_run_bindSU : forall {A B} (f : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (g : DS -> A * DS)
    (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  (forall st0, f d st0 = mret (g d) st0) ->
  implM psegsUS (k (fst (g d)) (snd (g d))) st Q ms -> implM psegsUS (bindD f k d) st Q ms.
Proof.
  intros A B f g k d st Q ms RUN H.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
  - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
Qed.
Lemma implMD_bind_cpsSU : forall {A B} (mm : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (f : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (mm d) st (fun r st' ms' => implM psegsUS (f (fst r) (snd r)) st' Q ms') ms -> implM psegsUS (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.

 
Lemma u8D_stepsSU : forall d : DS, d_steps (snd (A26D.u8D d)) = d_steps d.
Proof. intros d. unfold A26D.u8D. destruct (d_fe d <=? d_pc d); reflexivity. Qed.
 
Lemma gz_bound_refileSU : forall (d : DS) (slot : N) (e1 e2 : handle DslZlibS.zobj) (steps : Z)
    (P : Z -> GzStateS.gzst -> Prop),
  (N.to_nat slot < length (d_h d))%nat -> (forall g, h_p e2 <> Some (ZO_gz g)) ->
  (forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot (d_h d) e1) h_empty) = Some (ZO_gz g) -> P steps g) ->
  forall i g, (i < 16)%N -> h_p (nthN i (set_nthN slot (d_h d) e2) h_empty) = Some (ZO_gz g) -> P steps g.
Proof.
  intros d slot e1 e2 steps P L NG H i g Hi Hg.
  rewrite set_nthN_set_nth, nthN_nth in Hg.
  destruct (Nat.eq_dec (N.to_nat i) (N.to_nat slot)) as [E|NE].
  - rewrite E, nth_set_nth_same in Hg by exact L. exfalso. exact (NG g Hg).
  - rewrite nth_set_nth_other in Hg by exact NE.
    apply (H i g Hi). rewrite set_nthN_set_nth, nthN_nth, nth_set_nth_other by exact NE. exact Hg.
Qed.
 
Lemma pws_nthSU : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
Proof.
  intros c j. unfold pws. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
Qed.

 
 
 
Lemma hstore_dinvSU : forall (d : DS) i kind (o' : DslZlibS.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0SU : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
Lemma udigits_aux_lengthSU : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthSU : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthSU 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthSU : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthSU (- v)). pose proof (udecZ_lengthSU v). destruct (v <? 0); cbn [length]; lia. Qed.

Definition reset_lineSU (which wb rcx : Z) : list Z :=
  s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma reset_lineSU_len : forall w b r, 1 <= zlength (reset_lineSU w b r) <= 239.
Proof.
  intros w b r. unfold reset_lineSU, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthSU w) as L1. pose proof (sdecZ_lengthSU b) as L2. pose proof (sdecZ_lengthSU r) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ w). generalize dependent (sdecZ b). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_lineSU_bytes : forall w b r, Forall (fun ch => 0 <= ch < 256) (reset_lineSU w b r).
Proof.
  intros w b r. unfold reset_lineSU, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma reset_lineSU_renders : forall which wb rc, 0 <= which < 2^32 -> -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_reset_which [PA_u which; PA_i wb; PA_i rc] (s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

Lemma mod64_mod32SU : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma arg_i_ofSU : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof. intros i R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply mod64_mod32SU. Qed.
Lemma arg_u_ofSU : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof.
  intros u R. split; [exact R|]. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). rewrite mod64_mod32SU.
  apply Z.mod_small. lia.
Qed.

 
Lemma nwbSU_of : forall b0 b1, 0 <= b0 -> 0 <= b1 ->
  nwbSU b0 b1 = ZArmsGen.iwb_of (8 + Z.of_N (Z.to_N b0 mod 8)) (Z.to_N b1 mod 5)%N.
Proof.
  intros b0 b1 H0 H1. unfold nwbSU, ZArmsGen.iwb_of.
  rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 8) with 8.
  replace (Z.to_N b1 mod 5)%N with (Z.to_N (b1 mod 5)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as R.
  assert (C : b1 mod 5 = 0 \/ b1 mod 5 = 1 \/ b1 mod 5 = 2 \/ b1 mod 5 = 3 \/ b1 mod 5 = 4) by lia.
  destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbn; reflexivity.
Qed.
Lemma nwbSU_range : forall b0 b1, 0 <= b0 -> -15 <= nwbSU b0 b1 <= 47.
Proof.
  intros b0 b1 H0. unfold nwbSU. pose proof (Z.mod_pos_bound b0 8 ltac:(lia)).
  destruct (b1 mod 5 =? 0); [lia|]. destruct (b1 mod 5 =? 1); [lia|]. destruct (b1 mod 5 =? 2); [lia|].
  destruct (b1 mod 5 =? 3); lia.
Qed.

 
 
 
Lemma stk_store_cellSU : forall m m' lo hi A cs W,
  stk psegsUS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch W m m' -> wmono psegsUS m m' -> disjoint_from W lo (A - lo) ->
  disjoint_from W (A + Z.of_nat (cells_size cs)) (hi - (A + Z.of_nat (cells_size cs))) ->
  rw_cells psegsUS m' A cs -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A cs W ST L H MU WM D1 D2 RW.
  destruct (stk_split psegsUS m lo A hi ST ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsUS m A (A + Z.of_nat (cells_size cs)) hi S2 ltac:(lia)) as [_ S3].
  eapply stk_merge; [eapply stk_transport_disjoint; [exact S1| exact MU| exact WM| exact D1]| | lia].
  eapply stk_merge; [apply stk_of_rw_cells; exact RW| eapply stk_transport_disjoint; [exact S3| exact MU| exact WM| exact D2]| lia].
Qed.

 
Lemma locals_closeSU : forall m A l0 w l2,
  rw_cells psegsUS m A [CB 128 l0] -> rw_cells psegsUS m (A + 128) [C8 w] -> rw_cells psegsUS m (A + 128 + 8) [CB 112 l2] ->
  exists loc', rw_cells psegsUS m A [CB 248 loc'].
Proof.
  intros m A l0 w l2 H0 H1 H2.
  assert (H12 : rw_cells psegsUS m (A + 128) ([C8 w] ++ [CB 112 l2])).
  { apply (proj2 (rw_cells_app psegsUS m (A + 128) [C8 w] [CB 112 l2])). split; [exact H1|]. exact H2. }
  assert (H012 : rw_cells psegsUS m A ([CB 128 l0] ++ ([C8 w] ++ [CB 112 l2]))).
  { apply (proj2 (rw_cells_app psegsUS m A [CB 128 l0] _)). split; [exact H0|]. exact H12. }
  destruct (rw_cells_forget psegsUS m A _ H012) as (junk & J). exists junk. exact J.
Qed.

 
Definition W15SU (F : actxSU) (a : Z) : Prop :=
  winVSU F a \/ (ac_sp F - SU_DS_FRAME + 128 <= a < ac_sp F - SU_DS_FRAME + 136).
Lemma W15SU_arm : forall F a, W15SU F a -> winArmSU F a.
Proof. intros F a [H|H]; [left; exact H| right; unfold winDSU, SU_DS_SAVES_OFF; lia]. Qed.
Lemma winVSU_W15SU : forall F a, winVSU F a -> W15SU F a.
Proof. intros F a H. left. exact H. Qed.

 
Lemma presSU_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
  split; [exact H1|]. intros X. apply H2. apply HW. exact X.
Qed.

Section StoreSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.

  Lemma s15_minv_storeSU : forall F (d d' : DS) st m m' (c c' : vmc) l h,
    suactx_ok F -> MemInvSUc librep hp F d st m c -> munch [(l, h)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    stk psegsUS m' (ac_lo F) (ac_sp F) -> ac_sp F - SU_DS_FRAME <= l -> h <= ac_sp F + SU_V_OFF + 648 ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    MemInvSUc librep hp F d' st m' c' /\ presSU F (fun a => l <= a < h) m m'.
  Proof.
    intros F d d' st m m' c c' l h AOK MC MU WM MI' ST' L1 H1 V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_SU, SU_DS_FRAME in *.
    split.
    - eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d' st m m' [(l, h)] c c'); try eassumption;
        try exact (Z.eq_le_incl _ _ (eq_sym EST)).
      unfold PA_fr_lib.wbelow. repeat constructor; cbn; lia.
    - pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & HP & _).
      eapply (PA_hnO.presSU_storeO F st (LA ++ LBL) m m' _ l h); [exact HP| exact AOK| unfold SU_DS_FRAME; lia| exact MU| exact WM|].
      intros a Ha. exact Ha.
  Qed.
End StoreSU.

 
 
 
Section PreSU.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma u8_pre_ofSU : forall F (d : DS) st m c LA LBL,
    suactx_ok F ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *. pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (PA_fr_lib.arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite PA_fr_lib.to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End PreSU.
