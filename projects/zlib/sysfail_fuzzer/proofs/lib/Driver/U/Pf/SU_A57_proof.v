(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzBytesS GzqS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzRepsC GzRheapLawsU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A57_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A57_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hget0_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU report_siteGPSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2 strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A57.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S57_ENTRY_arm : SU_ARM_ENTRY 57 = S57_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma sd_pc_same57 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

Lemma mf_sd_pc57 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma implMD_bind_assoc57 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

Lemma implMD_ret_bind57 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

 
Lemma rw_cells_C8_eq57 : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Lemma unsigned_small57 : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64). apply Z.mod_small. exact H. Qed.

 
Lemma locals_C4_57 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
  exists x y w, length x = 128%nat /\ length y = 116%nat /\ rw_cells segs m A [CB 128 x; C4 w; CB 116 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 248 bs] _ 128 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 128 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 128 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 128 bs), (skipn 132 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma locals_merge57 : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma cells_size_map_C8L57 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma gzrep_err57 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists ma, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) (bv_unsigned (Z_to_bv 64 ma))
             /\ GzStateP.msg_ok segs m L g ma /\ rw_cells segs m (p + 128) [C8 (Z_to_bv 64 ma)].
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _ & Hrest & _).
  destruct Hrest as (_ & _ & HM & _).
  unfold GzStateS.gz_ranges in Hr. exists ma.
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X.
  split; [| split; [exact HM | exact X]].
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as Y; cbn in Y; exact Y|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as Y; cbn in Y; exact Y|].
  rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

 
Lemma nonul57 : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) s).
Proof.
  intros s F H. apply in_map_iff in H as (c & E & I). pose proof (proj1 (Forall_forall _ _) F c I) as R.
  assert (U : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z).
  { intros z Hz. rewrite Z_to_bv_unsigned. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hz. }
  cbv beta in R. apply (f_equal bv_unsigned) in E. rewrite (U c), (U 0) in E by lia. lia.
Qed.

 
Lemma str_static_slack57 : forall m a s, Pf_iface.str_static a s = true -> mem_inv psegsUS m ->
  GzLocaleP.STRSLACK_OK psegsUS m a (map (Z_to_bv 8) s) /\ 0 < a /\ a + zlength s + 1 <= 2^64.
Proof.
  intros m a s H MI. unfold Pf_iface.str_static in H.
  destruct (image_bytes psegsUS (a + zlength s + 1) (Z.to_nat (Pf_iface.str_pad a s))) as [sl|] eqn:EI; [|discriminate H].
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H3. apply Z.leb_le in H4.
  pose proof (image_bytes_length _ _ _ _ EI) as LS.
  assert (SP : 0 <= Pf_iface.str_pad a s < 8) by (unfold Pf_iface.str_pad; apply Z.mod_pos_bound; lia).
  assert (SS : a + zlength s + 1 + Pf_iface.str_pad a s < 2^64).
  { match type of H4 with _ <= ?X => assert (X < 2^64) by (vm_compute; reflexivity) end. lia. }
  assert (ZL : zlength s = Z.of_nat (length s)) by reflexivity.
  split; [| split; lia].
  exists sl. split.
  - apply ro_bytes_at; [exact MI | lia | |].
    + rewrite length_app, length_map. cbn [length]. rewrite LS. lia.
    + apply ro_bytes_b_sound. exact H1.
  - rewrite LS. rewrite Z2Nat.id by lia. unfold Pf_iface.str_pad in *. rewrite length_map, <- ZL. lia.
Qed.

Section SU57.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis Z57S : zstepS 57%N = ArmsGzqS.op_gz_error ps_so set_so_ps.
  Hypothesis BK57S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 57%N.
  Hypothesis BKK57S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 57%N.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.

  Lemma presSU_monoG57 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_of_munchG57 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof using.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

   
  Lemma minvc_local57 : forall F (d : DS) st (m m' : mem) c (w : word),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) [C4 w] ->
    munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    MemInvSUc librep hp F d st m' c.
  Proof using LR_FRAME LR_VM.
    intros F d st m m' c w AOK MC CW MU WM MI.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST
                  ltac:(clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
      destruct (stk_split psegsUS m (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                  ltac:(clear; unfold SU_DS_FRAME; lia)) as [_ SC7].
      pose proof (stk_of_rw_cells psegsUS m' _ _ CW) as SM7.
      replace (ac_sp F - SU_DS_FRAME + 128 + Z.of_nat (cells_size [C4 w])) with (ac_sp F - SU_DS_FRAME + 132) in SM7
        by (cbn; clear; lia).
      eapply (stk_merge psegsUS m' (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
        [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU | exact WM | cbn [disjoint_from]; clear; lia]
        | eapply (stk_merge psegsUS m' _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
            [ exact SM7
            | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU | exact WM | cbn [disjoint_from]; clear; lia]
            | clear; unfold SU_DS_FRAME; lia ]
        | clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V | exact MU | exact WM |].
      rewrite vcells_size. cbn [disjoint_from]. clear; unfold SU_V_OFF, SU_DS_FRAME; lia. }
    eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m'
              [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c c);
      first [ exact AOK | exact MC | exact MU | exact WM | exact MI | exact ST' | exact V' | exact REL
            | exact WF | reflexivity | apply Z.le_refl | apply N.le_refl | apply Nat.le_refl
            | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; clear - ALO ARS;
               unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
            | (match goal with |- ?G => idtac "MCL_LEFT" G end; fail 1) ].
  Qed.

   
  Lemma msgstr57 : forall st LB (m : mem) (L : N -> option block) g ma p,
    GzStateP.msg_ok psegsUS m L g ma -> GzStateS.gz_ranges g -> RHEAP st LB m ->
    (forall b k, L b = Some k -> In k LB) -> mem_inv psegsUS m -> p <> 0 ->
    GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true ->
    let r := GzqLeaf.gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p (GzStateS.gz_mode g) (GzStateS.gz_err g)
               (bv_unsigned (Z_to_bv 64 ma)) in
    exists bs, GzqS.gz_msgstr g = Some bs /\ 0 < r /\ r + zlength bs + 1 <= 2^64
               /\ Forall (fun c => 0 < c < 256) bs /\ GzLocaleP.STRSLACK_OK psegsUS m r (map (Z_to_bv 8) bs).
  Proof using.
    intros st LB m L g ma p HM HR HP HL MI PNZ MO r.
    assert (VAL : GzqS.gz_valid g = true) by exact MO.
    subst r. unfold GzqLeaf.gzerror_ret, GzqS.gz_msgstr. rewrite VAL, MO. rewrite (proj2 (Z.eqb_neq p 0) PNZ).
    cbn [negb]. change Z_MEM_ERROR with (-4).
    destruct (Z.eqb_spec (GzStateS.gz_err g) (-4)) as [E4|E4].
    - exists GzqS.gz_oom_bytes. split; [reflexivity|].
      assert (S1 : Pf_iface.str_static AddrUS.a_gzerror_1 GzqS.gz_oom_bytes = true) by (vm_compute; reflexivity).
      destruct (str_static_slack57 m _ _ S1 MI) as (SL & A0 & A1).
      split; [exact A0|]. split; [exact A1|]. split; [vm_compute; repeat constructor; discriminate|]. exact SL.
    - unfold GzStateP.msg_ok in HM. pose proof (GzBytesS.gz_bytes_ok_msg g (GzBytesS.gz_ranges_bytes g HR)) as MB.
      unfold GzBytesS.msg_bytes_ok in MB.
      destruct (GzStateS.gz_msg g) as [|b s] eqn:EM.
      + subst ma. change (bv_unsigned (Z_to_bv 64 0)) with 0. cbn [Z.eqb].
        exists []. split; [reflexivity|].
        assert (S2 : Pf_iface.str_static AddrUS.a_gzerror_2 [] = true) by (vm_compute; reflexivity).
        destruct (str_static_slack57 m _ _ S2 MI) as (SL & A0 & A1).
        split; [exact A0|]. split; [exact A1|]. split; [constructor| exact SL].
      + destruct HM as (_ & (k & Hk & HA & Hn) & HC).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HL b k Hk)) as (R1 & R2 & R3 & R4 & R5).
        pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        assert (MR : 0 < ma < 2^64) by (rewrite <- HA; lia).
        rewrite (unsigned_small57 ma) by lia. rewrite (proj2 (Z.eqb_neq ma 0)) by lia.
        exists s. split; [reflexivity|].
        assert (ZL : zlength s = Z.of_nat (length s)) by reflexivity.
        split; [lia|]. split; [rewrite ZL; rewrite <- HA; lia|]. split; [exact MB|].
        pose proof (rw_cells_bytes_at _ _ _ _ HC) as BS. cbn [cells_bytes cbytes] in BS. rewrite app_nil_r in BS.
        unfold GzStateP.zbytes in BS. rewrite map_app in BS. cbn [map] in BS.
        eapply (GzRheapLawsU.gz_rheap_slack_U st LB m k); [exact HP | exact (HL b k Hk) | exact BS | lia |].
        rewrite length_map. lia.
  Qed.

  Theorem su57_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 57%N.
  Proof using LR_BLKS LR_FRAME LR_HP_NZ LR_KINDS LR_VM NOTE REPORT Z57S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((57 =? 27)%N) with false. change ((28 <=? 57)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z57S. unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle.
    apply implMD_bind_assoc57.
    rewrite S57_ENTRY_arm.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
     
    apply PA_fr_lib.implM_prefix'. apply ss57_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (hget0_siteSU_proof.hget0_siteSU_proof GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC
                GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m c K_GZ SPD);
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU57_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (x2 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (MF2 : mf 0 d (sd_pc d x2)).
    { apply mf_sd_pc57. pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0).
      unfold x2. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (AF2 : arm_frame d (sd_pc d x2)) by (apply (mf_arm_frame 0 d _ MF2); unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia).
    rewrite (ret_pc_even S57_RET_HGET) by (unfold S57_RET_HGET; cbn; lia).
     
    assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8L57 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from]; unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (LOC2 : rw_cells psegsUS m2 SPD [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from]; unfold SPD, SU_V_OFF, SU_DS_FRAME; lia]. }
    destruct (locals_C4_57 psegsUS m2 _ loc LOC2) as (lx & ly & lw & Llx & Lly & SPL2).
    assert (CW2 : rw_cells psegsUS m2 (SPD + 128) [C4 lw]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m2 _ _ 1 1 SPL2) as X. cbn in X. exact X. }
    assert (LX2 : rw_cells psegsUS m2 SPD [CB 128 lx]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m2 _ _ 0 1 SPL2) as X. cbn in X. rewrite ?Z.add_0_r in X. exact X. }
    assert (LY2 : rw_cells psegsUS m2 (SPD + 132) [CB 116 ly]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m2 _ _ 2 1 SPL2) as X. cbn in X. exact X. }
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < SPD).
    { intros b a Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). clear - R4 Hr SPA. lia. }
    assert (GT : GLOBALS_TOP <= SPD) by (clear - SPA AL; unfold GLOBALS_TOP in *; lia).
     
    assert (FRAME_ST : forall (mA mB : mem),
               munch [(SPD + 128, SPD + 132)] mA mB -> wmono psegsUS mA mB ->
               rw_cells psegsUS mA SPD [CB 128 lx] -> rw_cells psegsUS mA (SPD + 132) [CB 116 ly] ->
               rw_cells psegsUS mA (SPD + SU_DS_SAVES_OFF) (map C8 sv) ->
               rw_cells psegsUS mB SPD [CB 128 lx] /\ rw_cells psegsUS mB (SPD + 132) [CB 116 ly]
               /\ rw_cells psegsUS mB (SPD + SU_DS_SAVES_OFF) (map C8 sv)
               /\ presSU F (winArmSU F) mA mB).
    { intros mA mB MU WM X1 X2 X3. pose proof (cells_size_map_C8L57 sv) as CSV. rewrite LSV in CSV.
      split; [eapply (rw_cells_transport psegsUS); [exact X1| exact MU| exact WM| cbn [cells_size csize disjoint_from]; clear; lia]|].
      split; [eapply (rw_cells_transport psegsUS); [exact X2| exact MU| exact WM| cbn [cells_size csize disjoint_from]; clear; lia]|].
      split; [eapply (rw_cells_transport psegsUS); [exact X3| exact MU| exact WM| rewrite CSV; cbn [disjoint_from]; clear; unfold SU_DS_SAVES_OFF; lia]|].
      eapply presSU_of_munchG57; [exact KB| exact GT| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; fold SPD; clear - Hq; lia| fold SPD; clear - Hq; lia]. }
     
    apply PA_fr_lib.implM_prefix'. unfold wz in *.
    eapply (ss57_s1 _ SPD pv lw m2); [exact A0R| exact MEMI2| exact CW2| |].
    -  
      intros m3 CW3 MU3 WM3 MI3 PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + apply implMD_ret_bind57. cbv iota. apply implMD_ret. apply evt_done.
        destruct (FRAME_ST m2 m3 MU3 WM3 LX2 LY2 SV2) as (LX3 & LY3 & SV3 & PR23).
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists (set_pc c x2); exact (minvc_local57 F _ st m2 m3 _ _ AOK MC2 CW3 MU3 WM3 MI3)|].
        split; [exact SV3|].
        split; [apply locals_merge57; [exact Llx| exact Lly|];
                apply (proj2 (Startup_kit.rw_cells_app psegsUS m3 _ [CB 128 lx] [C4 (Z_to_bv 64 0); CB 116 ly]));
                split; [exact LX3|];
                apply (proj2 (Startup_kit.rw_cells_app psegsUS m3 _ [C4 (Z_to_bv 64 0)] [CB 116 ly]));
                split; [ match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 128) by (cbn; clear; lia) end; exact CW3
                       | match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 132) by (cbn; clear; lia) end; exact LY3 ]|].
        split; [| exact AF2].
        eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG57; [exact PR2| intros q X; left; exact X]| exact PR23].
    -  
      intros m3 CW3 MU3 WM3 MI3 PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      destruct (FRAME_ST m2 m3 MU3 WM3 LX2 LY2 SV2) as (LX3 & LY3 & SV3 & PR23).
      assert (MC3 : MemInvSUc librep hp F (sd_pc d x2) st m3 (set_pc c x2))
        by exact (minvc_local57 F _ st m2 m3 _ _ AOK MC2 CW3 MU3 WM3 MI3).
       
      assert (DH2 : d_h (sd_pc d x2) = d_h d) by (destruct d; reflexivity).
      assert (DB2 : d_blocks (sd_pc d x2) = d_blocks d) by (destruct d; reflexivity).
      destruct (LR_KINDS m2 (sd_pc d x2) (pws (set_pc c x2)) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EIN : In e (d_h (sd_pc d x2))).
      { rewrite DH2, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF2) as HL. rewrite DH2 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h (sd_pc d x2)) h_empty) = Some (ZO_gz g)) by (rewrite DH2, <- EE; exact HPG).
      pose proof (KG slot g SL HPG2) as HINV.
      change (pws (set_pc c x2)) with (pws c) in HINV. rewrite <- PVE in HINV.
      destruct HINV as (GRP & _ & _).
      pose proof (GzqRepCellsP.gzrep_bounds _ _ _ _ _ _ _ GRP) as (_ & PB & GRG).
      pose proof GRP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GMODE & _).
      destruct (gzrep_err57 psegsUS _ _ m2 _ pv g GRP ltac:(lia)) as (ma & GEC2 & _ & CMA2).
       
      destruct GRP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (k0 & Hk0 & HA0 & Hn0) & _).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)).
      { apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Hk0). }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PVA : pv + 248 <= ATOP) by lia.
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|]. rewrite <- HA0. Z.div_mod_to_equations. lia. }
      assert (MODE : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true).
      { unfold GzqLeaf.gz_mode_ok. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
       
      apply evt_done.
      cbv iota. rewrite HPG. cbv iota. apply implMD_ret_bind57. cbv beta iota.
      assert (EN : GzqS.gz_errnum g = GzStateS.gz_err g).
      { unfold GzqS.gz_errnum. change (GzqS.gz_valid g) with (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)). rewrite MODE. reflexivity. }
      rewrite EN.
      apply PA_fr_lib.implM_prefix'.
      assert (GEC3 : GzqLeaf.gzerror_cells psegsUS m3 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) (bv_unsigned (Z_to_bv 64 ma))).
      { destruct GEC2 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia]. }
       
      eapply (InspectUbsan.error _ pv (SPD + 128) (GzStateS.gz_mode g) (GzStateS.gz_err g)
                (bv_unsigned (Z_to_bv 64 ma)) m3 _ _).
      { exact MI3. }
      { right. split; [exact GEC3| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [clear - SPA AL AR; unfold SPD, SU_DS_FRAME in *; lia|].
        split; [clear - ATR AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        split; [clear - A16; unfold SPD, SU_DS_FRAME; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW3| right; clear - PVA SPA; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (SPD + 128) 0)) in NS by (clear - SPA AL; lia).
        cbn in NS. discriminate NS. }
      intros m4 e11 e12 e13 STO CE4 MU4 WM4 MI4.
      replace (SPD + 128 + 4) with (SPD + 132) in MU4 by (clear; lia).
      rewrite (ret_pc_even S57_RET_GZERR) by (unfold S57_RET_GZERR; cbn; lia).
      set (r := GzqLeaf.gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 pv (GzStateS.gz_mode g) (GzStateS.gz_err g)
                  (bv_unsigned (Z_to_bv 64 ma))) in *.
      pose proof GEC3 as (_ & _ & _ & ER3 & _). unfold GzStateS.gz_s32 in ER3.
      destruct (FRAME_ST m3 m4 MU4 WM4 LX3 LY3 SV3) as (LX4 & LY4 & SV4 & PR34).
      assert (MC4 : MemInvSUc librep hp F (sd_pc d x2) st m4 (set_pc c x2))
        by exact (minvc_local57 F _ st m3 m4 _ _ AOK MC3 CE4 MU4 WM4 MI4).
       
      eapply (ss57_s2 _ SPD (GzStateS.gz_err g)); [exact ER3| exact MI4| exact CE4|].
      apply evt_done.
      set (FRL := [CB 128 lx; C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 ly] ++ map C8 sv) in *.
      assert (CSF : Z.of_nat (cells_size FRL) = 352).
      { unfold FRL. pose proof (cells_size_map_C8L57 sv) as CSV. rewrite LSV in CSV.
        rewrite cells_size_app, Nat2Z.inj_add, CSV. reflexivity. }
      assert (FR4 : rw_cells psegsUS m4 SPD FRL).
      { unfold FRL. apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ _ _)). split.
        - apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ [CB 128 lx] _)). split; [exact LX4|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ [C4 _] [CB 116 ly])). split.
          + match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 128) by (cbn; clear; lia) end. exact CE4.
          + match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + 132) by (cbn; clear; lia) end. exact LY4.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (SPD + SU_DS_SAVES_OFF) by (cbn; unfold SU_DS_SAVES_OFF; clear; lia) end.
          exact SV4. }
      assert (OB4 : d_out_bytes (sd_pc d x2) + 239 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF2) as O2. destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
        clear - RM3 O2. lia. }
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD (sd_pc d x2) st m4 (set_pc c x2)
                  SU_A57_note.ZF_gz_error57 (SU_A57_note.ge57_line (GzStateS.gz_err g)) _
                  S57_FMT [] FRL);
          [ exact AOK
          | exact MC4
          | exact FR4
          | rewrite CSF; unfold SPD, SU_DS_FRAME; clear; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | clear - ALO ARS; unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; clear - ALO ARS ATR AB47 A16 AL AH SPA;
            unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | exact SU_A57_note.ge57_fmt_static
          | apply SU_A57_note.ge57_args_static; exact ER3
          | apply SU_A57_note.ge57_renders; exact ER3
          | apply SU_A57_note.ge57_fp_calls
          | apply SU_A57_note.ge57_line_len
          | apply SU_A57_note.ge57_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SPD, SU_V_OFF, SU_DS_FRAME; clear; lia
          | exact OB4
          | exact FRM ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR48 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
      set (l1 := SU_A57_note.ge57_line (GzStateS.gz_err g)) in *.
      set (d8 := PA_model.vnote_d true l1 (sd_pc d x2)) in *.
      rewrite (ret_pc_even S57_RET_NOTE) by (unfold S57_RET_NOTE; cbn; lia).
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ _ _) FRM8) as [LOC8 SV8].
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [CB 128 lx] _) LOC8) as [LX8 RE8].
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C4 _] _) RE8) as [CE8 LY8].
      cbn [cells_size csize] in CE8, LY8, SV8.
      replace (SPD + Z.of_nat 128) with (SPD + 128) in CE8 by (clear; lia).
       
      pose proof MC8 as (LA8 & LBL8 & V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & CB8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28
                         & IB38 & ERR8 & UP8 & UR8 & SYS8 & SB8 & MEMI8 & ST8 & AUX8 & G238).
      destruct (PA_model.vnote_d_same true l1 (sd_pc d x2)) as (_ & DH8 & _).
      destruct (LR_KINDS m8 d8 _ LA8 LBL8 LR8) as (_ & KG8 & _).
      assert (HPG8 : h_p (nthN slot (d_h d8) h_empty) = Some (ZO_gz g)) by (unfold d8; rewrite DH8; exact HPG2).
      pose proof (KG8 slot g SL HPG8) as (GRP8 & _ & _).
      assert (PW8 : nthN slot (pws (note_siteGSU.vnote_vmc_f_SU true l1 (set_pc c x2) (zlength l1)
                                     (note_siteGSU.vnote_emitted_SU (set_pc c x2) (zlength l1)))) 0 = pv)
        by (rewrite PVE; destruct c; reflexivity).
      rewrite PW8 in GRP8.
      destruct (gzrep_err57 psegsUS _ _ m8 _ pv g GRP8 ltac:(lia)) as (ma8 & _ & HM8 & CMA8).
      assert (CMA28 : rw_cells psegsUS m8 (pv + 128) [C8 (Z_to_bv 64 ma)]).
      { eapply (rw_cells_transport psegsUS); [| exact MU8| exact WM8|].
        - eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize]; lia].
          eapply (rw_cells_transport psegsUS); [exact CMA2| exact MU3| exact WM3| cbn [disjoint_from cells_size csize]; lia].
        - unfold note_siteGSU.noteW_GSU. cbn [disjoint_from cells_size csize].
          assert (IMG : AddrUS.img_lo <= AddrUS.d___stdout_FILE /\ AddrUS.d___stdout_FILE + 232 <= AddrUS.img_hi
                        /\ AddrUS.img_lo <= addr! (AddrUS.d_stdout__buf + 0x8)
                        /\ addr! (AddrUS.d_stdout__buf + 0x8) + 1024 <= AddrUS.img_hi) by (vm_compute; repeat split; discriminate).
          clear - KR1 KR2 KR4 KR5 HA0 Hn0 PVA ALO ARS IMG. try unfold SPD in *. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *.
          first [ lia | (match goal with |- ?G => idtac "G544_LEFT" G end; fail 1) ]. }
      pose proof (rw_cells_C8_eq57 _ _ _ _ CMA28 CMA8) as EMA.
      assert (BL8 : forall b k, LibBlkMap.bmap (d_blocks d8) LBL8 b = Some k -> In k (ac_lb F ++ LA8 ++ LBL8)).
      { intros b k Hk. apply in_or_app; right; apply in_or_app; right. exact (LibBlkMap.bmap_In _ _ _ _ Hk). }
      pose proof (GzqRepCellsP.gzrep_bounds _ _ _ _ _ _ _ GRP8) as (_ & _ & GRG8).
      destruct (msgstr57 st8 _ m8 _ g ma8 pv HM8 GRG8 HP8 BL8 MEMI8 ltac:(lia) MODE) as (bs & EBS & R0 & R1 & RB & SLK).
      rewrite <- EMA in R0, R1, SLK. fold r in R0, R1, SLK.
      rewrite EBS.
      assert (ZLB : 0 <= zlength bs) by (unfold zlength; lia).
      assert (RR : 0 <= r < 2^64)
        by first [ lia | (unfold r in *; lia) | (match goal with |- ?G => idtac "RR_LEFT" G end; fail 1) ].
       
      apply PA_fr_lib.implM_prefix'.
      eapply (ss57_s3 _ SPD (GzStateS.gz_err g) r m8); [exact RR| exact ER3| exact MEMI8| exact CE8| intros RZ; lia|].
      intros _.
      destruct SLK as (slack & BSL & SLB).
      eapply evt_mono.
      { apply (strlen_spec_r2_proof.strlen_spec_r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m8
                 (map (Z_to_bv 8) bs) slack);
          [ rewrite unsigned_small57 by lia; exact BSL
          | exact (nonul57 bs RB)
          | rewrite unsigned_small57 by lia; exact SLB
          | exact MEMI8 ]. }
      intros ms9 (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & m9 & -> & MU9 & WM9 & MI9 & BS9).
      rewrite (ret_pc_even S57_RET_STRLEN) by (unfold S57_RET_STRLEN; cbn; lia).
      apply PA_fr_lib.implM_prefix'. apply ss57_s4. apply evt_done.
       
      assert (TR9 : forall A cs, rw_cells psegsUS m8 A cs -> rw_cells psegsUS m9 A cs)
        by (intros A cs H; eapply (rw_cells_transport psegsUS); [exact H| exact MU9| exact WM9| cbn; exact I]).
      match type of MC8 with MemInvSUc _ _ _ _ _ _ ?cc => set (c8 := cc) in MC8 end.
      assert (MC9 : MemInvSUc librep hp F d8 st8 m9 c8).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d8 d8 st8 m8 m9 [] _ _);
          first [ exact AOK | exact MC8 | exact MU9 | exact WM9 | exact MI9 | exact REL8 | exact WF8 | reflexivity
                | apply Z.le_refl | apply N.le_refl | apply Nat.le_refl
                | (eapply (stk_transport_disjoint psegsUS); [exact ST8| exact MU9| exact WM9| cbn; exact I])
                | (unfold VAT in *; apply TR9; exact V8)
                | (unfold PA_fr_lib.wbelow; repeat constructor)
                | (match goal with |- ?G => idtac "MC9_LEFT" G end; fail 1) ]. }
      assert (FR9 : rw_cells psegsUS m9 SPD FRL) by (apply TR9; exact FRM8).
      assert (BSP : bytes_at psegsUS m9 r (map (Z_to_bv 8) bs)).
      { rewrite unsigned_small57 in BS9 by lia. apply bytes_at_app in BS9. exact (proj1 BS9). }
      assert (OB8 : d_out_bytes d8 + 239 < 2^63).
      { pose proof (PA_model.vnote_d_mf true l1 (sd_pc d x2)) as MV.
        pose proof (SU_A57_note.ge57_line_len (GzStateS.gz_err g)) as LL1. fold l1 in LL1.
        assert (PC2 : d_pc (sd_pc d x2) <= d_fe (sd_pc d x2)) by (pose proof (vw_cur _ WF2); lia).
        pose proof (mf_out_bytes _ _ _ (MV ltac:(lia) PC2)) as O8. pose proof (mf_out_bytes _ _ _ MF2) as O2.
        destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. fold d8 in O8. clear - RM3 O2 O8. lia. }
       
      eapply implMD_bind.
      { rewrite length_map.
        eapply (REPORT librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F SPD d8 st8 m9 _
                  _ bs S57_WHAT r (GzStateS.gz_err g) FRL);
          [ exact AOK
          | exact MC9
          | exact FR9
          | rewrite CSF; unfold SPD, SU_DS_FRAME; clear; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | clear - ALO ARS; unfold SPD, SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
          | exact SU_A57_note.ge57_what_static
          | cbn; lia
          | exact ER3
          | eapply Forall_impl; [| exact RB]; cbv beta; intros; lia
          | unfold u8ro, F_fmt_fp_lib.zb; exact BSP
          | lia
          | lia
          | exact OB8
          | exact FC8 ]. }
      cbv beta. intros [] d10 st10 ms10 PO10.
      destruct PO10 as (n0 & n1 & n2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & n3 & n4 & n5 & n6 & FR10 & fc10 & m10 & -> & FC10
                        & Ed10 & MC10 & FRM10 & PR910 & MU10 & WM10).
      cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
      rewrite (ret_pc_even S57_RET_REPORT) by (unfold S57_RET_REPORT; cbn; lia).
      apply implMD_ret.
      eapply (ss57_s5 _ SPD m10 FR10 fc10).
      apply evt_done.
       
      match goal with
      | |- context [firstn 239 (report_line ?w ?e ?p)] => set (l2 := firstn 239 (report_line w e p)) in *
      | _ : context [firstn 239 (report_line ?w ?e ?p)] |- _ => set (l2 := firstn 239 (report_line w e p)) in *
      end.
      assert (LL2 : zlength l2 <= 239) by (unfold l2, zlength; rewrite length_firstn; lia).
      pose proof (SU_A57_note.ge57_line_len (GzStateS.gz_err g)) as LL1. fold l1 in LL1.
      assert (PC2 : d_pc (sd_pc d x2) <= d_fe (sd_pc d x2)) by (pose proof (vw_cur _ WF2); lia).
      assert (MF28 : mf 1 (sd_pc d x2) d8) by (unfold d8; apply PA_model.vnote_d_mf; [exact (proj2 LL1)| exact PC2]).
      assert (PC8 : d_pc d8 <= d_fe d8) by (pose proof (mf_pc _ _ _ MF28); pose proof (mf_fe _ _ _ MF28); lia).
      assert (MF810 : mf 1 d8 (PA_model.vnote_d true l2 d8)) by (apply PA_model.vnote_d_mf; [exact LL2| exact PC8]).
      assert (MF010 : mf (0 + 1 + 1) d (PA_model.vnote_d true l2 d8)).
      { eapply mf_trans; [| exact MF810| lia| lia]. eapply mf_trans; [exact MF2| exact MF28| lia| lia]. }
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ _ _) FRM10) as [LOC10 SV10].
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [CB 128 lx] _) LOC10) as [LX10 RE10].
      cbn [cells_size csize] in RE10, SV10.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC10|].
      split; [cbv [DSL_OK]; lia|].
      split; [eexists; exact MC10|].
      split; [match type of SV10 with rw_cells _ _ ?A _ => replace A with (SPD + SU_DS_SAVES_OFF) in SV10
                by (unfold SU_DS_SAVES_OFF; clear; lia) end; exact SV10|].
      split; [apply locals_merge57; [exact Llx| exact Lly|];
              apply (proj2 (Startup_kit.rw_cells_app psegsUS m10 _ [CB 128 lx] _)); split; [exact LX10|];
              match type of RE10 with rw_cells _ _ ?A _ => replace A with (SPD + Z.of_nat (cells_size [CB 128 lx]))
                in RE10 by (cbn; clear; lia) end; exact RE10|].
      split; [| eapply mf_arm_frame; [exact MF010| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]].
      eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG57; [exact PR910| intros q X; left; exact X]].
      eapply PA_fr_lib.presSU_trans;
        [| eapply presSU_of_munchG57; [exact KB| exact GT| exact MU9| exact WM9| apply Forall_nil]].
      eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG57; [exact PR48| intros q X; left; exact X]].
      eapply PA_fr_lib.presSU_trans; [| exact PR34].
      eapply PA_fr_lib.presSU_trans; [| exact PR23].
      eapply presSU_monoG57; [exact PR2| intros q X; left; exact X].
  Qed.

  Theorem SU_A57_proof : SU_A57.SU_A57_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK57S BKK57S LR_BLKS LR_FRAME LR_HP_NZ LR_KINDS LR_VM NOTE REPORT Z57S.
    unfold SU_A57.SU_A57_stmt. eapply arm_stmtSUxB_of0; [exact su57_core | exact BK57S | exact BKK57S].
  Qed.
End SU57.
